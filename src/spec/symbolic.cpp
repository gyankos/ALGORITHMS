// formallogic -- parametric verification (spec/symbolic.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/symbolic.hpp"

#include <algorithm>
#include <limits>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <deque>
#include <functional>
#include <sstream>
#include <unordered_map>

#include "mdf/fixed.hpp"
#include "mdf/safe_math.hpp"

namespace spec::sym {

namespace {

using poly::Constraint;
using poly::Linear;
using poly::Q;
using Conj = std::vector<Constraint>;
using Dnf = std::vector<Conj>;  ///< a disjunction of conjunctions

Linear num(const Q& q) { return Linear{{}, q}; }
Linear add(Linear a, const Linear& b, const Q& k = Q(1)) {
    for (const auto& [x, c] : b.coef) {
        a.coef[x] = a.coef[x] + c * k;
        if (a.coef[x] == Q(0)) a.coef.erase(x);
    }
    a.constant = a.constant + b.constant * k;
    return a;
}
Linear scale(Linear a, const Q& k) {
    if (k == Q(0)) return num(Q(0));
    for (auto& [x, c] : a.coef) c = c * k;
    a.constant = a.constant * k;
    return a;
}
bool constant(const Linear& a) { return a.coef.empty(); }

/// e ≤ 0 (strict: e < 0); with integer variables and coefficients, e < 0 is e + 1 ≤ 0
Constraint le(const Linear& e, bool strict, const std::set<std::string>& reals) {
    if (strict) {
        bool integral = e.constant.is_integer();
        // (a fresh symbol, $h…, stands for any result -- a real one too)
        for (const auto& [x, c] : e.coef) integral = integral && c.is_integer() && !reals.contains(x) && x.rfind("$h", 0) != 0;
        if (integral) return Constraint{add(e, num(Q(1))), false};
    }
    return Constraint{e, strict};
}

Dnf both(const Dnf& a, const Dnf& b) {
    Dnf out;
    for (const auto& x : a)
        for (const auto& y : b) {
            Conj c = x;
            c.insert(c.end(), y.begin(), y.end());
            out.push_back(std::move(c));
        }
    return out;
}

bool feasible(const Conj& c);

/// the symbolic evaluation: values by cases (a case: its constraints, its value -- a linear
/// expression, or a structured value)
struct Case {
    Conj when;
    Linear value;
    SDataP data;
};

/// a structured value of the numeric tower, in the registry (its numbers exact, or fresh)
SDataP sdata_of(const mdf::Number& v) {
    const mdf::Data* d = v.data();
    if (!d) return nullptr;
    auto out = std::make_shared<SData>();
    out->tag = d->tag;
    for (const auto& f : d->fields) {
        SVal x;
        if (f.is_data()) x.data = sdata_of(f);
        else if (auto q = f.exact()) x.lin = num(*q);
        out->fields.push_back(x);
    }
    return out;
}

/// the parameters a structured value holds
void params_of(const SDataP& d, std::set<std::string>& out) {
    if (!d) return;
    for (const auto& f : d->fields) {
        for (const auto& [y, c] : f.lin.coef) out.insert(y);
        params_of(f.data, out);
    }
}

class Eval {
public:
    Eval(const std::map<amb::nat, Linear>& store, const std::set<std::string>& reals, int& fresh, std::set<std::string>& approx,
         const Conj* pc = nullptr, const std::map<amb::nat, SDataP>* data = nullptr)
        : store_(store), reals_(reals), fresh_(fresh), approx_(approx), pc_(pc), data_(data) {}

    std::vector<Case> expr(const mdf::Expr& e) {
        const auto& n = e.node();
        if (auto v = std::get_if<mdf::Expr::Var>(&n)) {
            if (data_)
                if (auto d = data_->find(v->id); d != data_->end()) return {Case{{}, {}, d->second}};
            auto it = store_.find(v->id);
            if (it == store_.end()) return {Case{{}, havoc("an undefined register")}};
            return {Case{{}, it->second}};
        }
        if (auto v = std::get_if<mdf::Expr::Nat>(&n)) return {Case{{}, num(Q(static_cast<long>(v->value)))}};
        if (auto v = std::get_if<mdf::Expr::Num>(&n)) {
            if (auto q = v->value.exact()) return {Case{{}, num(*q)}};
            return {Case{{}, havoc("a real number")}};
        }
        if (std::get_if<mdf::Expr::Const>(&n)) return {Case{{}, havoc("a constant (π, e)")}};
        if (auto v = std::get_if<mdf::Expr::Val>(&n)) {
            const auto a = expr(v->lhs), b = expr(v->rhs);
            std::vector<Case> out;
            for (const auto& x : a)
                for (const auto& y : b) {
                    Conj w = x.when;
                    w.insert(w.end(), y.when.begin(), y.when.end());
                    if (x.data || y.data) {
                        out.push_back({w, havoc("arithmetic on a structured value")});
                        continue;
                    }
                    switch (v->op) {
                        case mdf::Aop::sum: out.push_back({w, add(x.value, y.value)}); break;
                        case mdf::Aop::dif: out.push_back({w, add(x.value, y.value, Q(-1))}); break;
                        case mdf::Aop::tim:
                            if (constant(x.value)) out.push_back({w, scale(y.value, x.value.constant)});
                            else if (constant(y.value)) out.push_back({w, scale(x.value, y.value.constant)});
                            else out.push_back({w, havoc("a product of parameters", integral(x.value) && integral(y.value))});
                            break;
                    }
                }
            return out;
        }
        const auto& a = std::get<mdf::Expr::App>(n);
        if (a.ext && a.ext->builtin == mdf::Extern::Builtin::defined) return {Case{{}, havoc("whether a partial function is defined", true)}};
        if (a.ext && a.ext->builtin == mdf::Extern::Builtin::checked && a.args.size() == 1) return expr(a.args[0]);
        std::vector<std::vector<Case>> args;
        for (const auto& x : a.args) args.push_back(expr(x));
        if (a.ext && a.ext->builtin != mdf::Extern::Builtin::none) return builtin(*a.ext, args);
        for (const auto& cs : args)
            for (const auto& c : cs)
                if (c.data) return {Case{{}, havoc(a.ext ? a.ext->name + " of a structured value" : std::string("a function of a structured value"))}};
        if (!a.ext && (a.fn == mdf::Fn::int64 || a.fn == mdf::Fn::binary64) && args.size() == 1) {
            // the machine's conversion (spec/machine_ops.hpp): by cases, as at a store
            std::vector<Case> out;
            for (const auto& c : args[0])
                for (auto& x : machine(c.value, a.fn == mdf::Fn::int64 ? mdf::Machine::int64 : mdf::Machine::binary64, c.when)) out.push_back(std::move(x));
            return out;
        }
        // the cases of the arguments, combined
        std::vector<std::pair<Conj, std::vector<Linear>>> combos{{{}, {}}};
        for (const auto& cs : args) {
            std::vector<std::pair<Conj, std::vector<Linear>>> next;
            for (const auto& [w, vs] : combos)
                for (const auto& c : cs) {
                    Conj w2 = w;
                    w2.insert(w2.end(), c.when.begin(), c.when.end());
                    auto v2 = vs;
                    v2.push_back(c.value);
                    next.push_back({w2, v2});
                }
            combos = std::move(next);
        }
        std::vector<Case> out;
        for (const auto& [w, vs] : combos) {
            bool all_const = true;
            for (const auto& v : vs) all_const = all_const && constant(v);
            if (all_const) {
                // a function of numbers: computed
                std::vector<mdf::Number> xs;
                for (const auto& v : vs) xs.push_back(mdf::Number(v.constant));
                const mdf::Safe r = a.ext ? a.ext->apply(xs) : mdf::apply(a.fn, xs);
                if (auto q = r.value.exact()) out.push_back({w, num(*q)});
                else out.push_back({w, havoc("a real result")});
                continue;
            }
            {
                // a function of parameters with few values (a contract's range): by cases, exactly
                const bool linear_op = !a.ext && [&] {
                    const std::string f = mdf::fn_name(a.fn);
                    return f == "neg" || f == "add" || f == "sub" || f == "min" || f == "max" || f == "abs" ||
                           (f == "mul" && vs.size() == 2 && (constant(vs[0]) || constant(vs[1]))) ||
                           (f == "div" && vs.size() == 2 && constant(vs[1]));
                }();
                std::vector<std::vector<Q>> each;
                std::size_t n = linear_op ? 0 : 1;  // (a linear one is not enumerated: below)
                for (const auto& v : vs) {
                    if (linear_op) break;
                    if (constant(v)) {
                        each.push_back({v.constant});
                        continue;
                    }
                    auto xs = values(v, w);
                    if (!xs) { n = 0; break; }
                    each.push_back(*xs);
                    n *= xs->size();
                    if (n > 64) break;
                }
                if (!linear_op && n > 0 && n <= 64) {
                    std::vector<std::size_t> idx(each.size(), 0);
                    while (true) {
                        Conj w2 = w;
                        std::vector<mdf::Number> xs;
                        for (std::size_t k = 0; k < each.size(); ++k) {
                            const Q x = each[k][idx[k]];
                            xs.push_back(mdf::Number(x));
                            if (!constant(vs[k])) {
                                w2.push_back(Constraint{add(vs[k], num(x), Q(-1)), false});
                                w2.push_back(Constraint{scale(add(vs[k], num(x), Q(-1)), Q(-1)), false});
                            }
                        }
                        const mdf::Safe r = a.ext ? a.ext->apply(xs) : mdf::apply(a.fn, xs);
                        if (auto q = r.value.exact()) out.push_back({w2, num(*q)});
                        else out.push_back({w2, havoc("a real result")});
                        std::size_t k = 0;
                        while (k < idx.size() && ++idx[k] == each[k].size()) idx[k++] = 0;
                        if (k == idx.size()) break;
                    }
                    continue;
                }
            }
            if (a.ext) {
                out.push_back({w, havoc(a.ext->name + " of a parameter")});
                continue;
            }
            const std::string f = mdf::fn_name(a.fn);
            if (f == "neg" && vs.size() == 1) out.push_back({w, scale(vs[0], Q(-1))});
            else if (f == "add" && vs.size() == 2) out.push_back({w, add(vs[0], vs[1])});
            else if (f == "sub" && vs.size() == 2) out.push_back({w, add(vs[0], vs[1], Q(-1))});
            else if (f == "mul" && vs.size() == 2 && (constant(vs[0]) || constant(vs[1])))
                out.push_back({w, constant(vs[0]) ? scale(vs[1], vs[0].constant) : scale(vs[0], vs[1].constant)});
            else if (f == "div" && vs.size() == 2 && constant(vs[1]) && !(vs[1].constant == Q(0)))
                out.push_back({w, scale(vs[0], Q(1) / vs[1].constant)});
            else if ((f == "min" || f == "max") && vs.size() == 2) {
                // by cases: a ≤ b, or b < a
                const Linear d = add(vs[0], vs[1], Q(-1));
                Conj w1 = w, w2 = w;
                w1.push_back(le(d, false, reals_));
                w2.push_back(le(scale(d, Q(-1)), true, reals_));
                out.push_back({w1, f == "min" ? vs[0] : vs[1]});
                out.push_back({w2, f == "min" ? vs[1] : vs[0]});
            } else if (f == "abs" && vs.size() == 1) {
                Conj w1 = w, w2 = w;
                w1.push_back(le(scale(vs[0], Q(-1)), false, reals_));
                w2.push_back(le(vs[0], true, reals_));
                out.push_back({w1, vs[0]});
                out.push_back({w2, scale(vs[0], Q(-1))});
            } else {
                const bool integer_result = f == "quot" || f == "idiv" || f == "floor" || f == "ceil" || f == "round" || f == "trunc" || f == "sign";
                out.push_back({w, havoc(f + " of a parameter", integer_result)});
            }
        }
        return out;
    }

    /// b as a disjunction of conjunctions of constraints (and its negation, with positive = false)
    Dnf cond(const mdf::BExpr& b, bool positive = true) {
        const auto& n = b.node();
        if (std::get_if<mdf::BExpr::TT>(&n)) return positive ? Dnf{{}} : Dnf{};
        if (std::get_if<mdf::BExpr::FF>(&n)) return positive ? Dnf{} : Dnf{{}};
        if (auto v = std::get_if<mdf::BExpr::Not>(&n)) return cond(v->arg, !positive);
        if (auto v = std::get_if<mdf::BExpr::BVal>(&n)) {
            const bool conj = (v->op == mdf::Bop::aand) == positive;
            const Dnf l = cond(v->lhs, positive), r = cond(v->rhs, positive);
            if (conj) return both(l, r);
            Dnf out = l;
            out.insert(out.end(), r.begin(), r.end());
            return out;
        }
        const auto& c = std::get<mdf::BExpr::AVal>(n);
        Dnf out;
        for (const auto& x : expr(c.lhs))
            for (const auto& y : expr(c.rhs)) {
                const Linear d = add(x.value, y.value, Q(-1));  // lhs - rhs
                Conj w = x.when;
                w.insert(w.end(), y.when.begin(), y.when.end());
                mdf::Rop op = c.op;
                if (!positive) {
                    switch (op) {
                        case mdf::Rop::Ge: op = mdf::Rop::Lt; break;
                        case mdf::Rop::Le: op = mdf::Rop::Gt; break;
                        case mdf::Rop::Lt: op = mdf::Rop::Ge; break;
                        case mdf::Rop::Gt: op = mdf::Rop::Le; break;
                        case mdf::Rop::Eq: op = mdf::Rop::Ne; break;
                        case mdf::Rop::Ne: op = mdf::Rop::Eq; break;
                    }
                }
                auto with = [&](std::initializer_list<Constraint> cs) {
                    Conj z = w;
                    z.insert(z.end(), cs.begin(), cs.end());
                    out.push_back(std::move(z));
                };
                switch (op) {
                    case mdf::Rop::Le: with({le(d, false, reals_)}); break;
                    case mdf::Rop::Lt: with({le(d, true, reals_)}); break;
                    case mdf::Rop::Ge: with({le(scale(d, Q(-1)), false, reals_)}); break;
                    case mdf::Rop::Gt: with({le(scale(d, Q(-1)), true, reals_)}); break;
                    case mdf::Rop::Eq: with({le(d, false, reals_), le(scale(d, Q(-1)), false, reals_)}); break;
                    case mdf::Rop::Ne:
                        with({le(d, true, reals_)});
                        with({le(scale(d, Q(-1)), true, reals_)});
                        break;
                }
            }
        return out;
    }

private:
    const std::map<amb::nat, Linear>& store_;
    const std::map<amb::nat, SDataP>* data_ = nullptr;

    /// the operations on structured values, exactly: construct, project, test (by the cases of
    /// their arguments); on a value that is not structured (a havoc), a fresh symbol
    std::vector<Case> builtin(const mdf::Extern& x, const std::vector<std::vector<Case>>& args) {
        using B = mdf::Extern::Builtin;
        std::vector<std::pair<Conj, std::vector<SVal>>> combos{{{}, {}}};
        for (const auto& cs : args) {
            std::vector<std::pair<Conj, std::vector<SVal>>> next;
            for (const auto& [w, vs] : combos)
                for (const auto& c : cs) {
                    Conj w2 = w;
                    w2.insert(w2.end(), c.when.begin(), c.when.end());
                    auto v2 = vs;
                    v2.push_back(SVal{c.value, c.data});
                    next.push_back({w2, v2});
                }
            combos = std::move(next);
        }
        std::vector<Case> out;
        for (const auto& [w, vs] : combos) {
            switch (x.builtin) {
                case B::construct: out.push_back({w, {}, std::make_shared<const SData>(SData{x.tag, vs})}); break;
                case B::project: {
                    const SDataP& d = vs.empty() ? nullptr : vs[0].data;
                    if (!d || x.index >= d->fields.size()) out.push_back({w, havoc("a projection of an unknown value")});
                    else out.push_back({w, d->fields[x.index].lin, d->fields[x.index].data});
                    break;
                }
                case B::test: {
                    const SDataP& d = vs.empty() ? nullptr : vs[0].data;
                    if (!d) out.push_back({w, havoc("the tag of an unknown value")});
                    else out.push_back({w, num(Q(d->tag == x.tag ? 1 : 0))});
                    break;
                }
                default: out.push_back({w, havoc("unreachable")}); break;
            }
        }
        return out;
    }
    const std::set<std::string>& reals_;
    int& fresh_;
    std::set<std::string>& approx_;
    const Conj* pc_ = nullptr;

    /// the integers a linear expression takes under the path condition, if they are few (≤ 64)
    std::optional<std::vector<Q>> values(const Linear& v, const Conj& extra) const {
        if (!pc_) return std::nullopt;
        for (const auto& [x, c] : v.coef)
            if (reals_.contains(x) || !c.is_integer()) return std::nullopt;
        Conj base = *pc_;
        base.insert(base.end(), extra.begin(), extra.end());
        auto sat_le = [&](long k) {  // v ≤ k possible
            Conj c = base;
            c.push_back(Constraint{add(v, num(Q(-k))), false});
            return feasible(c);
        };
        auto sat_ge = [&](long k) {  // v ≥ k possible
            Conj c = base;
            c.push_back(Constraint{scale(add(v, num(Q(-k))), Q(-1)), false});
            return feasible(c);
        };
        const long big = 1L << 20;
        if (!sat_le(big) || sat_le(-big) || sat_ge(big)) return std::nullopt;  // empty, or unbounded (as far as we look)
        long lo = -big, hi = big;  // min: the least k with v ≤ k possible
        while (lo < hi) {
            const long m = lo + (hi - lo) / 2;
            if (sat_le(m)) hi = m;
            else lo = m + 1;
        }
        const long mn = lo;
        lo = -big, hi = big;  // max: the greatest k with v ≥ k possible
        while (lo < hi) {
            const long m = lo + (hi - lo + 1) / 2;
            if (sat_ge(m)) lo = m;
            else hi = m - 1;
        }
        const long mx = lo;
        if (mx - mn > 63) return std::nullopt;
        std::vector<Q> out;
        for (long k = mn; k <= mx; ++k) {
            Conj c = base;
            c.push_back(Constraint{add(v, num(Q(-k))), false});
            c.push_back(Constraint{scale(add(v, num(Q(-k))), Q(-1)), false});
            if (feasible(c)) out.push_back(Q(k));
        }
        return out;
    }

public:
    /// v takes integer values only (integer coefficients, of integer parameters)
    bool integral(const Linear& v) const {
        bool out = v.constant.is_integer();
        for (const auto& [x, c] : v.coef) out = out && c.is_integer() && !reals_.contains(x) && x.rfind("$h", 0) != 0;
        return out;
    }
    /// v converted to the numbers of a machine kind, by cases, as mdf::to_machine converts it: an
    /// integer within the range is kept, beyond it saturates (the step is inadmissible there); an
    /// integer within ±2^53 is a binary64 exactly; anything else is approximated
    std::vector<Case> machine(const Linear& v, mdf::Machine m, const Conj& w) {
        if (m == mdf::Machine::exact) return {Case{w, v}};
        if (constant(v)) {
            const mdf::Safe r = mdf::to_machine(mdf::Number(v.constant), m);
            if (auto q = r.value.exact()) return {Case{w, num(*q)}};
            return {Case{w, havoc("a real result")}};
        }
        const bool int64 = m == mdf::Machine::int64;
        if (!integral(v)) return {Case{w, havoc(int64 ? "a truncation of a non-integer to INTEGER" : "a rounding to binary64", int64)}};
        const Q hi = int64 ? Q(mdf::BigInt(std::numeric_limits<long long>::max())) : Q(mdf::BigInt(1LL << 53));
        const Q lo = int64 ? Q(mdf::BigInt(std::numeric_limits<long long>::min())) : -hi;
        std::vector<Case> out;
        Conj in = w, above = w, below = w;
        in.push_back(Constraint{add(v, num(hi), Q(-1)), false});           // v ≤ hi
        in.push_back(Constraint{add(num(lo), v, Q(-1)), false});           // lo ≤ v
        above.push_back(Constraint{add(add(num(hi), num(Q(1))), v, Q(-1)), false});  // v ≥ hi + 1
        below.push_back(Constraint{add(v, num(lo - Q(1)), Q(-1)), false});           // v ≤ lo - 1
        out.push_back({in, v});
        if (int64) {
            out.push_back({above, num(hi)});
            out.push_back({below, num(lo)});
        } else {
            out.push_back({above, havoc("a rounding to binary64")});
            out.push_back({below, havoc("a rounding to binary64")});
        }
        return out;
    }

private:
    /// a fresh symbol: any value ($h…), or any integer ($k…: the result of quot, floor, …)
    Linear havoc(const std::string& why, bool integral = false) {
        approx_.insert(why);
        const std::string h = (integral ? "$k" : "$h") + std::to_string(++fresh_);
        return Linear{{{h, Q(1)}}, Q(0)};
    }
};

/// whether a conjunction has a solution: its constant constraints decided at once, the rest by
/// Fourier-Motzkin (memoised)
bool feasible(const Conj& c) {
    thread_local std::unordered_map<std::string, bool> memo;
    Conj rest;
    std::set<std::string> keys;
    for (const auto& x : c) {
        if (x.e.coef.empty()) {
            const Q k = x.e.constant;
            if (x.strict ? !(k < Q(0)) : Q(0) < k) return false;
            continue;
        }
        if (keys.insert(x.to_string()).second) rest.push_back(x);
    }
    if (rest.empty()) return true;
    std::string key;
    for (const auto& k : keys) key += k + "&";
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    static long calls = 0;
    static double secs = 0;
    const auto t0 = std::chrono::steady_clock::now();
    const bool r = !poly::Polyhedron(rest).empty();
    secs += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (++calls % 20000 == 0 && std::getenv("ORCH_TIMING")) std::cerr << "FM: " << calls << " calls, " << secs << " s, " << rest.size() << " constraints\n";
    if (memo.size() > 2000000) memo.clear();
    memo.emplace(key, r);
    return r;
}

std::string key_of(const State& s) {
    std::ostringstream o;
    o << s.ctrl << "|";
    for (const auto& [r, v] : s.store) o << r << "=" << v.to_string() << ";";
    for (const auto& [r, d] : s.data) o << r << "=" << SVal{{}, d}.to_string() << ";";
    std::set<std::string> cs;
    for (const auto& c : s.pc) cs.insert(c.to_string());
    o << "|";
    for (const auto& c : cs) o << c << "&";
    o << s.aborted;
    return o.str();
}

/// The path condition, canonical: on one parameter, its tightest lower and upper bounds only; the
/// others without duplicates (so states equal up to redundant constraints are one)
void tidy(State& s) {
    struct Bound {
        Q value;
        bool strict = false;
        bool set = false;
    };
    std::map<std::string, std::pair<Bound, Bound>> bounds;  // x ↦ (lower, upper)
    std::set<std::string> seen;
    Conj multi;
    for (auto& c : s.pc) {
        if (c.e.coef.size() != 1) {
            if (c.e.coef.empty()) continue;  // (a constant constraint: true here, the state is feasible)
            if (seen.insert(c.to_string()).second) multi.push_back(std::move(c));
            continue;
        }
        const auto& [x, a] = *c.e.coef.begin();
        const Q v = (Q(0) - c.e.constant) / a;  // a·x + k ≤ 0: x ≤ -k/a (a > 0), x ≥ -k/a (a < 0)
        auto& [lo, hi] = bounds[x];
        if (Q(0) < a) {
            if (!hi.set || v < hi.value || (v == hi.value && c.strict)) hi = {v, c.strict, true};
        } else {
            if (!lo.set || lo.value < v || (v == lo.value && c.strict)) lo = {v, c.strict, true};
        }
    }
    Conj out;
    for (const auto& [x, b] : bounds) {
        const auto& [lo, hi] = b;
        if (lo.set) out.push_back(Constraint{Linear{{{x, Q(-1)}}, lo.value}, lo.strict});
        if (hi.set) out.push_back(Constraint{Linear{{{x, Q(1)}}, Q(0) - hi.value}, hi.strict});
    }
    out.insert(out.end(), multi.begin(), multi.end());
    s.pc = std::move(out);
}

/// Live variables, on the process terms: the backward, may instance of the monotone framework
/// (mdf::fixed, the Matita dataflow library's) on the flow graph of the compiled processes.  A label
/// per sub-process (a prefix, a choice, a composition, an ambient, a constant), the flow from a
/// process to its continuations (a prefix to its body, a choice or composition to its kids, a
/// constant to its definition); kill = the registers a prefix writes (an assignment, an input, a
/// reception's parameters), gen = those it reads (its arguments, its effect's expression and test);
/// E = the processes with no continuation (nil), ι = ∅.  Its least solution (worklist) gives, at the
/// entry of each label, the registers some process may read before overwriting them: a register live
/// in no element of a state's level holds a value nobody sees.
class Liveness {
public:
    Liveness(const amb::Defs& defs, const amb::Term& init) {
        using Fw = mdf::fixed::Framework<amb::nat>;
        // the labels: every sub-process of the definitions and of the initial term (by its text)
        std::vector<amb::P> nodes;
        std::vector<amb::P> todo;
        for (const auto& [k, p] : defs) todo.push_back(p);
        for (const auto& p : init.level) todo.push_back(p);
        auto label = [&](const amb::P& p) {
            auto [it, fresh] = label_.emplace(p->key(), nodes.size());
            if (fresh) {
                nodes.push_back(p);
                todo.push_back(p);
            }
            return it->second;
        };
        for (std::size_t i = 0; i < todo.size(); ++i) label(todo[i]);
        std::vector<std::vector<amb::nat>> next;  // the program flow
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            const amb::P p = nodes[i];
            std::vector<amb::nat> n;
            using K = amb::Proc::Kind;
            if (p->kind() == K::constant) {
                if (auto it = defs.find(p->name()); it != defs.end()) n.push_back(label(it->second));
            } else {
                for (const auto& k : p->kids()) n.push_back(label(k));
            }
            next.resize(nodes.size());
            next[i] = std::move(n);
        }
        next.resize(nodes.size());
        Fw fw;
        fw.direction = mdf::fixed::Direction::backward;
        fw.join = mdf::fixed::Join::may;
        fw.pred.assign(nodes.size(), {});
        fw.kill.assign(nodes.size(), {});
        fw.gen.assign(nodes.size(), {});
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            // backward: the analysis flow runs from a process's continuations to it
            fw.pred[i] = next[i];
            if (next[i].empty()) fw.extremal.insert(i);
            const amb::P& p = nodes[i];
            if (p->kind() != amb::Proc::Kind::prefix) continue;
            const amb::Action& a = p->action();
            for (amb::nat x : a.params) fw.kill[i].insert(x);
            if (a.effect && (a.effect->kind == amb::Effect::Kind::assign || a.effect->kind == amb::Effect::Kind::input))
                fw.kill[i].insert(a.effect->reg);
            for (const auto& e : a.args)
                for (amb::nat x : amb::reads(e)) fw.gen[i].insert(x);
            if (a.effect) {
                if (a.effect->value)
                    for (amb::nat x : amb::reads(*a.effect->value)) fw.gen[i].insert(x);
                if (a.effect->cond)
                    for (amb::nat x : amb::reads(*a.effect->cond)) fw.gen[i].insert(x);
            }
        }
        // (a register both read and written by one prefix: read first -- gen wins, as (x \ kill) ∪ gen)
        const auto r = mdf::fixed::solve_worklist(fw);
        live_.reserve(nodes.size());
        for (const auto& e : r.solution) live_.push_back(e.entry);
    }
    /// the registers live in a state: at the entry of its level's elements
    std::set<amb::nat> of(const amb::Term& t) const {
        std::set<amb::nat> r;
        for (const auto& p : t.level) add(p, r);
        return r;
    }

private:
    std::unordered_map<std::string, std::size_t> label_;
    std::vector<std::set<amb::nat>> live_;

    // (an element built during the run -- an ambient around a new level -- has no label: its kids do)
    void add(const amb::P& p, std::set<amb::nat>& r) const {
        if (auto it = label_.find(p->key()); it != label_.end()) {
            r.insert(live_[it->second].begin(), live_[it->second].end());
            return;
        }
        for (const auto& k : p->kids()) add(k, r);
    }
};

}  // namespace

std::optional<bool> holds(const State& s, const mdf::BExpr& b) {
    int fresh = 1000000;
    std::set<std::string> approx;
    const std::set<std::string> reals;
    Eval ev(s.store, reals, fresh, approx, &s.pc, &s.data);
    const Dnf neg = ev.cond(b, false);
    if (!approx.empty()) return std::nullopt;
    // b holds for every instance iff pc ∧ ¬b has none
    for (const auto& c : neg) {
        Conj all = s.pc;
        all.insert(all.end(), c.begin(), c.end());
        if (feasible(all)) return false;
    }
    return true;
}

std::string witness(const State& s) {
    auto p = poly::Polyhedron(s.pc).point();
    if (!p) return "";
    std::string out;
    for (const auto& [x, v] : *p)
        if (x.rfind("$h", 0) != 0 && x.rfind("$k", 0) != 0) out += (out.empty() ? "" : ", ") + x.substr(1) + " = " + v.to_string();
    return out;
}

std::string SVal::to_string() const {
    if (!data) return lin.to_string();
    std::string s;
    for (const auto& f : data->fields) s += (s.empty() ? "" : ", ") + f.to_string();
    if (data->tag.empty()) return "(" + s + ")";
    return data->fields.empty() ? data->tag : data->tag + "(" + s + ")";
}

std::string witness(const Lts& l, const std::vector<std::size_t>& steps) {
    State s;
    s.pc = l.initial_pc;
    for (std::size_t e : steps) {
        s.pc.insert(s.pc.end(), l.edges[e].pre.begin(), l.edges[e].pre.end());
        s.pc.insert(s.pc.end(), l.states[l.edges[e].dst].pc.begin(), l.states[l.edges[e].dst].pc.end());
    }
    return witness(s);
}

Lts explore(const amb::P& system, const amb::Defs& defs, const amb::RegisterTable& regs, const amb::Options& opt,
            const std::vector<mdf::BExpr>& atoms, std::size_t max_states, const std::set<amb::nat>& reals,
            const std::vector<poly::Constraint>& assume, double seconds) {
    Lts out;
    const auto started = std::chrono::steady_clock::now();
    // out of time: the states left unexpanded (an expansion may be cut short too: not complete)
    long polls = 0;
    bool timed_out = false;
    auto late = [&] {
        if (timed_out) return true;
        if (seconds <= 0 || (++polls & 15) != 0) return false;
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count() <= seconds) return false;
        timed_out = true;
        out.complete = false;
        return true;
    };
    // the control points, interned: a state holds its term's number (and the term, shared)
    std::unordered_map<std::string, std::pair<std::size_t, std::shared_ptr<const amb::Term>>> control;
    auto intern = [&](amb::Term t, std::size_t& id) -> std::shared_ptr<const amb::Term> {
        auto it = control.find(t.key);
        if (it == control.end()) {
            const std::string k = t.key;
            it = control.emplace(k, std::make_pair(control.size(), std::make_shared<const amb::Term>(std::move(t)))).first;
        }
        id = it->second.first;
        return it->second.second;
    };
    // the fold: a register no future step reads (nor a property) leaves the registry, and the
    // constraints on the parameters no register holds any more are projected away
    std::optional<Liveness> live;  // (on the initial term too: set below)
    std::set<amb::nat> observed;
    for (const auto& b : atoms)
        for (amb::nat x : amb::reads(b)) observed.insert(x);
    auto fold = [&](State& p) {
        std::set<amb::nat> keep = live->of(*p.term);
        keep.insert(observed.begin(), observed.end());
        for (auto it = p.store.begin(); it != p.store.end();) it = keep.contains(it->first) ? std::next(it) : p.store.erase(it);
        for (auto it = p.data.begin(); it != p.data.end();) it = keep.contains(it->first) ? std::next(it) : p.data.erase(it);
        std::set<std::string> held;
        for (const auto& [x, v] : p.store)
            for (const auto& [y, c] : v.coef) held.insert(y);
        for (const auto& [x, d] : p.data) params_of(d, held);
        std::set<std::string> gone;
        for (const auto& c : p.pc)
            for (const auto& [y, k] : c.e.coef)
                if (!held.contains(y)) gone.insert(y);
        if (!gone.empty()) p.pc = poly::Polyhedron(p.pc).forget(gone).constraints();
    };
    std::set<std::string> real_names;
    for (amb::nat r : reals) real_names.insert("$" + regs[r].name);
    int fresh = 0;
    const amb::Naming names = regs.naming();
    std::unordered_map<std::string, std::size_t> index;
    std::deque<std::size_t> todo;
    // a state, split on the atoms the path condition does not decide; each one added (or found)
    std::vector<std::vector<poly::Constraint>> pres;  // of the states just added by add_split, in order
    auto add_split = [&](State s, std::vector<std::size_t>& got) {
        std::vector<State> parts{std::move(s)};
        for (const auto& b : atoms) {
            std::vector<State> next;
            for (auto& p : parts) {
                if (p.aborted) {
                    next.push_back(std::move(p));
                    continue;
                }
                // (an atom on a register with no value here: nothing to split on -- a fresh symbol)
                bool defined = true;
                for (amb::nat x : amb::reads(b)) defined = defined && (p.store.contains(x) || p.data.contains(x));
                if (!defined) {
                    next.push_back(std::move(p));
                    continue;
                }
                Eval ev(p.store, real_names, fresh, out.approximations, &p.pc, &p.data);
                std::size_t before = next.size();
                for (bool pos : {true, false})
                    for (const auto& c : ev.cond(b, pos)) {
                        State q = p;
                        q.pc.insert(q.pc.end(), c.begin(), c.end());
                        if (feasible(q.pc)) next.push_back(std::move(q));
                    }
                // (decided: kept as it was; an atom that is not linear is not split on)
                if (next.size() - before <= 1) {
                    next.resize(before);
                    next.push_back(std::move(p));
                }
            }
            parts = std::move(next);
        }
        for (auto& p : parts) {
            tidy(p);
            std::vector<poly::Constraint> pre = p.pc;
            if (!p.aborted) fold(p);
            tidy(p);
            {  // only what the fold forgot
                std::set<std::string> now;
                for (const auto& c : p.pc) now.insert(c.to_string());
                std::erase_if(pre, [&](const poly::Constraint& c) { return now.contains(c.to_string()); });
            }
            std::string key = key_of(p);
            auto it = index.find(key);
            if (it != index.end()) {
                got.push_back(it->second);
                pres.push_back(std::move(pre));
                continue;
            }
            if (out.states.size() >= max_states) {
                out.complete = false;
                continue;
            }
            const std::size_t id = out.states.size();
            index.emplace(std::move(key), id);
            out.states.push_back(std::move(p));
            todo.push_back(id);
            got.push_back(id);
            pres.push_back(std::move(pre));
        }
    };
    State init;
    init.term = intern(amb::normalize(system, defs), init.ctrl);
    live.emplace(defs, *init.term);
    // (the clients' contracts: each with its parameter, when the client reads it -- a constraint on
    // a parameter not read yet would be forgotten by the fold)
    for (const auto& [x, v] : regs.initial_store())
        if (auto q = v.exact()) init.store[x] = num(*q);
        else if (v.is_data()) init.data[x] = sdata_of(v);
    std::vector<std::size_t> first;
    pres.clear();
    add_split(init, first);
    if (!pres.empty()) out.initial_pc = pres.front();
    out.initial = first.empty() ? 0 : first.front();
    while (!todo.empty()) {
        const std::size_t q = todo.front();
        if (late()) break;
        todo.pop_front();
        if (out.states[q].aborted) continue;
        const State cur = out.states[q];
        if (std::getenv("ORCH_TERMS") && q % 3000 == 1000) std::cerr << "TERM " << amb::show(*cur.term) << "\n";
        if (std::getenv("ORCH_TIMING") && q % 2000 == 0)
            std::cerr << "sym: state " << q << " of " << out.states.size() << ", store " << cur.store.size() << ", pc "
                      << cur.pc.size() << "\n";
        // the steps, as the concrete semantics takes them (the reduction: ample sets, decided on the
        // steps the path condition allows -- a step is local whatever the data)
        auto steps = amb::reductions(*cur.term, defs, opt);
        // (a process's local steps first: once one is enabled, its process alone moves -- an ample set)
        std::stable_partition(steps.begin(), steps.end(), [](const auto& x) { return x.first.rule == "Com" && x.first.local; });
        bool local_taken = false;
        std::string local_who;
        for (const auto& [step, term] : steps) {
            if (local_taken && !(step.rule == "Com" && step.local && step.who == local_who)) continue;
            struct Slow {
                std::chrono::steady_clock::time_point t;
                std::string text;
                ~Slow() {
                    const double d = std::chrono::duration<double>(std::chrono::steady_clock::now() - t).count();
                    if (d > 0.5 && std::getenv("ORCH_TIMING")) std::cerr << "sym: slow step (" << d << " s): " << text.substr(0, 400) << "\n";
                }
            } slow{std::chrono::steady_clock::now(), step.text + " (" + std::to_string(step.effects.size()) + " effects)"};
            // the effects, in order: by cases
            struct Branch {
                State s;
                std::string label;
            };
            std::size_t ctrl = 0;
            auto shared = intern(std::move(term), ctrl);
            std::vector<Branch> bs{{State{shared, cur.store, cur.data, cur.pc, false, ctrl},
                                    amb::step_action(amb::Step{step.rule, step.where, step.text, {}, step.seq, {}}, names)}};
            if (late()) break;
            for (const amb::Effect& e : step.effects) {
                std::vector<Branch> next;
                for (auto& b : bs) {
                    if (late()) break;
                    if (b.s.aborted) {
                        next.push_back(std::move(b));
                        continue;
                    }
                    Eval ev(b.s.store, real_names, fresh, out.approximations, &b.s.pc, &b.s.data);
                    switch (e.kind) {
                        case amb::Effect::Kind::guard: {
                            const std::string shown = " [" + amb::show(*e.cond, names) + "]";
                            for (const auto& c : ev.cond(*e.cond)) {
                                Branch n = b;
                                n.s.pc.insert(n.s.pc.end(), c.begin(), c.end());
                                if (feasible(n.s.pc)) {
                                    n.label += shown;
                                    next.push_back(std::move(n));
                                }
                            }
                            break;
                        }
                        case amb::Effect::Kind::assign: {
                            // stored as the register's kind holds it, as the concrete runs store it
                            std::vector<Case> cases;
                            for (auto& c : ev.expr(*e.value)) {
                                if (c.data) cases.push_back(std::move(c));
                                else
                                    for (auto& x : ev.machine(c.value, regs[e.reg].machine, c.when)) cases.push_back(std::move(x));
                            }
                            for (auto& c : cases) {
                                Branch n = b;
                                n.s.pc.insert(n.s.pc.end(), c.when.begin(), c.when.end());
                                if (!c.when.empty() && !feasible(n.s.pc)) continue;
                                if (c.data) {
                                    n.s.data[e.reg] = c.data;
                                    n.s.store.erase(e.reg);
                                } else {
                                    n.s.store[e.reg] = c.value;
                                    n.s.data.erase(e.reg);
                                }
                                n.label += " {" + names(e.reg) + ":=" + SVal{c.value, c.data}.to_string() + "}";
                                next.push_back(std::move(n));
                            }
                            break;
                        }
                        case amb::Effect::Kind::input: {
                            // a client's argument: a parameter, any value (its contract, the guard after)
                            Branch n = b;
                            const std::string param = "$" + regs[e.reg].name;
                            n.s.store[e.reg] = Linear{{{param, Q(1)}}, Q(0)};
                            // its contract comes with it (the instances: the data in the contracts)
                            for (const auto& c : assume)
                                if (c.e.coef.size() == 1 && c.e.coef.begin()->first == param) n.s.pc.push_back(c);
                            n.label += " {read " + names(e.reg) + "=$" + regs[e.reg].name + "}";
                            next.push_back(std::move(n));
                            break;
                        }
                        case amb::Effect::Kind::event:
                            if (e.event.rfind("abort", 0) == 0) {
                                // data outside a client's contract is not an instance: no run; any other
                                // abort is an error of the orchestration for these instances
                                if (e.event.find("outside its input contract") != std::string::npos) break;
                                Branch n = b;
                                n.s.aborted = true;
                                n.s.term = intern(amb::aborted_term(e.event), n.s.ctrl);
                                n.label += " @" + e.event;
                                next.push_back(std::move(n));
                            } else {
                                Branch n = b;
                                n.label += " @" + e.event;
                                next.push_back(std::move(n));
                            }
                            break;
                    }
                }
                bs = std::move(next);
            }
            if (bs.empty()) continue;  // not enabled for any instance
            if (!local_taken && step.rule == "Com" && step.local && !opt.private_registers.empty()) {
                local_taken = true;  // an ample set: this process's local steps only
                local_who = step.who;
            }
            for (auto& b : bs) {
                std::vector<std::size_t> got;
                const std::string label = b.label;
                pres.clear();
                add_split(std::move(b.s), got);
                for (std::size_t k = 0; k < got.size(); ++k) out.edges.push_back({q, got[k], label, std::move(pres[k])});
            }
        }
    }
    if (std::getenv("ORCH_TIMING")) {
        std::set<std::string> terms, stores;
        for (const auto& s : out.states) {
            terms.insert(s.term->key);
            std::ostringstream o;
            o << s.ctrl << "|";
            for (const auto& [r, v] : s.store) o << r << "=" << v.to_string() << ";";
            stores.insert(o.str());
        }
        std::cerr << "sym: " << out.states.size() << " states, " << terms.size() << " control points, " << stores.size()
                  << " (control, registry) pairs\n";
    }
    return out;
}

}  // namespace spec::sym
