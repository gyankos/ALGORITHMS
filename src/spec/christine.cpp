// formallogic -- Christine in the orchestration language (spec/christine.hpp): extraction,
// the reference semantics, the block machine (COtt), the cost certificate, the While code.
// GNU GPL v3 or later (see COPYING).
#include "spec/christine.hpp"

#include <unistd.h>

#include <algorithm>
#include <unordered_set>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <functional>
#include <cmath>
#include <mutex>
#include <regex>
#include <sstream>
#include <stdexcept>

#include "mdf/data.hpp"
#include "spec/generate.hpp"

namespace spec::chr {

namespace cost = amb::cost;
using christine::IndP;
using christine::Node;
using christine::T;
using NK = Node::K;

std::size_t Ind::Ctor::kept() const { return static_cast<std::size_t>(std::count_if(args.begin(), args.end(), [](char c) { return c != 'e'; })); }

// ================================================================ values

namespace {
BigInt two() { return BigInt(2); }
std::size_t bitlen(const BigInt& x) {  // the least n with 2^n > x (0 for x <= 0)
    if (x <= BigInt(0)) return 0;
    // 10^(d-1) <= x: start from a power of two at most that (a few doublings, not one per bit)
    std::size_t n = static_cast<std::size_t>(static_cast<double>(x.digits() - 1) * 3.321928094887362);
    n = n > 2 ? n - 2 : 0;
    BigInt p = BigInt::pow(two(), n);
    while (p <= x) {
        p = p * two();
        ++n;
    }
    return n;
}
BigInt power_above(const BigInt& x) {  // the least power of two > x (1 for x = 0)
    return x <= BigInt(0) ? BigInt(1) : BigInt::pow(two(), bitlen(x));
}
}  // namespace

BigInt pair(const BigInt& x, const BigInt& y) {
    // [K zeros][1][L: K bits][x: L bits][y], L = bitlen x, K = bitlen L
    const BigInt pL = power_above(x);  // 2^L
    const BigInt L(static_cast<long long>(bitlen(x)));
    const BigInt pK = power_above(L);  // 2^K
    return pK + two() * pK * (L + pK * (x + pL * y));
}

std::pair<BigInt, BigInt> unpair(const BigInt& v) {
    if (v <= BigInt(0)) throw std::invalid_argument("unpair: not a code (" + v.to_string() + ")");
    BigInt pK(1);
    while (BigInt::divmod_euclid(BigInt::divmod_euclid(v, pK).first, two()).second.is_zero()) pK = pK * two();
    auto [w, r0] = BigInt::divmod_euclid(v, two() * pK);
    (void)r0;
    auto [w2, L] = BigInt::divmod_euclid(w, pK);
    const BigInt pL = BigInt::pow(two(), static_cast<std::uint64_t>(*L.to_ll()));
    auto [y, x] = BigInt::divmod_euclid(w2, pL);
    return {x, y};
}

namespace {

BigInt encode(const Ind& ind, int ctor, const std::vector<BigInt>& args) {
    switch (ind.enc) {
        case Ind::Enc::peano: return ctor == 0 ? BigInt(0) : args.at(0) + BigInt(1);
        case Ind::Enc::enumeration: return BigInt(ctor);
        case Ind::Enc::proposition: return BigInt(1);
        case Ind::Enc::general: {
            // ⟨c, ⟨a1, ⟨…, ak⟩⟩⟩: the last argument (the tail of a list) unpaired, so a list's code
            // grows by its elements only
            BigInt v(0);
            for (std::size_t i = args.size(); i-- > 0;) v = i + 1 == args.size() ? args[i] : pair(args[i], v);
            return pair(BigInt(ctor), v);
        }
    }
    return BigInt(0);
}

std::pair<int, std::vector<BigInt>> decode(const Ind& ind, const BigInt& v) {
    switch (ind.enc) {
        case Ind::Enc::peano:
            if (v.is_zero()) return {0, {}};
            return {1, {v - BigInt(1)}};
        case Ind::Enc::enumeration: {
            const auto c = v.to_ll();
            if (!c || *c < 0 || static_cast<std::size_t>(*c) >= ind.ctors.size())
                throw std::invalid_argument(v.to_string() + " is no constructor of " + ind.name);
            return {static_cast<int>(*c), {}};
        }
        case Ind::Enc::proposition: throw std::invalid_argument("a proof of " + ind.name + " is not inspected");
        case Ind::Enc::general: {
            auto [c, rest] = unpair(v);
            const auto ci = c.to_ll();
            if (!ci || *ci < 0 || static_cast<std::size_t>(*ci) >= ind.ctors.size())
                throw std::invalid_argument(v.to_string() + " is no value of " + ind.name);
            std::vector<BigInt> args;
            const std::size_t k = ind.ctors[static_cast<std::size_t>(*ci)].kept();
            for (std::size_t i = 0; i < k; ++i) {
                if (i + 1 == k) {
                    args.push_back(rest);
                    break;
                }
                auto [a, r] = unpair(rest);
                args.push_back(a);
                rest = r;
            }
            return {static_cast<int>(*ci), args};
        }
    }
    return {0, {}};
}

}  // namespace

std::string show_value(const Program& p, int ind, const BigInt& v) {
    if (ind < 0) return v.to_string();
    const Ind& I = p.inds[static_cast<std::size_t>(ind)];
    if (I.enc == Ind::Enc::peano) return v.to_string();
    auto [c, args] = decode(I, v);
    std::string s = I.ctors[static_cast<std::size_t>(c)].name;
    for (const auto& a : args) s += " " + a.to_string();
    return args.empty() ? s : "(" + s + ")";
}

// ================================================================ extraction

namespace {

std::string short_name(const std::string& n) { return n.substr(n.rfind('.') == std::string::npos ? 0 : n.rfind('.') + 1); }

}  // namespace

BigInt code_of(const Program& p, const mdf::Number& v) {
    const mdf::Data* d = v.data();
    if (!d) {
        // a number: a natural (floor(max(0, x)))
        if (v.sign() <= 0) return BigInt(0);
        if (auto q = v.exact()) return q->floor();
        return BigInt::parse(std::to_string(static_cast<long long>(std::floor(v.to_double()))));
    }
    const auto dot = d->tag.rfind('.');
    const std::string type = dot == std::string::npos ? std::string() : d->tag.substr(0, dot), ctor = d->tag.substr(dot == std::string::npos ? 0 : dot + 1);
    for (const auto& I : p.inds) {
        if (short_name(I.name) != type && I.name != type) continue;
        for (std::size_t c = 0; c < I.ctors.size(); ++c) {
            if (I.ctors[c].name != ctor && short_name(I.ctors[c].name) != ctor) continue;
            std::vector<BigInt> args;
            for (const auto& f : d->fields) args.push_back(code_of(p, f));
            return encode(I, static_cast<int>(c), args);
        }
    }
    throw std::invalid_argument(d->tag + ": not a constructor of the Christine program's types");
}

mdf::Number value_of(const Program& p, int ind, const BigInt& code) {
    if (ind < 0 || static_cast<std::size_t>(ind) >= p.inds.size()) return mdf::Number(code);
    const Ind& I = p.inds[static_cast<std::size_t>(ind)];
    if (I.enc != Ind::Enc::general) return mdf::Number(code);
    const auto [c, args] = decode(I, code);
    const auto& C = I.ctors[static_cast<std::size_t>(c)];
    std::vector<mdf::Number> fields;
    std::size_t k = 0;
    for (std::size_t i = 0; i < C.args.size() && k < args.size(); ++i) {
        if (C.args[i] == 'e') continue;
        const int f = C.args[i] == 'r' ? ind : (i < C.fields.size() ? C.fields[i] : -1);
        fields.push_back(value_of(p, f, args[k++]));
    }
    return mdf::make_data(short_name(I.name) + "." + short_name(C.name), fields);
}

namespace {

bool is_prop_name(const std::string& n) {
    static const std::set<std::string> props = {"eq", "Eq", "le", "lt", "ge", "gt", "and", "or", "ex", "Exists", "True", "False",
                                                "not", "iff", "Prop", "Path"};
    return props.contains(short_name(n));
}

T head_of(T t) {
    while (christine::is(t, NK::App)) t = t->a;
    return t;
}

struct LVal;
using LP = std::shared_ptr<const LVal>;
using Scope = std::map<std::string, LP>;

struct LVal {
    enum class K { value, erased, closure, ctor, fix, ih };
    K k = K::erased;
    IExpr e;                 ///< value
    T term;                  ///< closure: the λ; fix: the fixpoint
    Scope sc;                ///< closure
    IndP ind;                ///< ctor
    int index = 0;           ///< ctor (from 1)
    std::string key;         ///< fix: the definition's name
    std::vector<LP> given;   ///< ctor, fix: the arguments so far
};

LP value(IExpr e) {
    auto v = std::make_shared<LVal>();
    v->k = LVal::K::value;
    v->e = std::move(e);
    return v;
}
LP erased() {
    static const LP e = std::make_shared<LVal>();
    return e;
}
IExpr var_e(const std::string& n) {
    IExpr e;
    e.k = IExpr::K::var;
    e.name = n;
    return e;
}
IExpr num_e(const BigInt& v) {
    IExpr e;
    e.k = IExpr::K::num;
    e.value = v;
    return e;
}
IExpr unit_e() {
    IExpr e;
    e.k = IExpr::K::unit;
    return e;
}

class Lowering {
public:
    Lowering(const christine::Env& env, Program& p) : env_(env), p_(p) {}

    Program run(const std::string& name, std::size_t arity) {
        p_.entry_name = name;
        Fun main;
        main.name = name;
        p_.funs.push_back(main);
        const auto [full, ty] = global_type(name);
        if (!ty) throw std::invalid_argument("unknown Christine name " + name);
        // its parameters: values (from the call), erased (types, proofs); no functions from While
        std::vector<char> kinds;
        T t = *ty;
        while (true) {
            T r = christine::is(t, NK::Pi) ? t : christine::reduce(env_, t);
            if (!christine::is(r, NK::Pi)) break;
            kinds.push_back(classify(r->a));
            if (kinds.back() == 'v') p_.param_inds.push_back(concrete_ind(r->a));
            t = r->b;
        }
        const std::size_t values = static_cast<std::size_t>(std::count(kinds.begin(), kinds.end(), 'v'));
        if (std::count(kinds.begin(), kinds.end(), 'f'))
            throw std::invalid_argument(name + " takes a function: it cannot be called from While (call it from Christine)");
        if (values != arity)
            throw std::invalid_argument(name + " takes " + std::to_string(values) + " argument(s) (" + std::to_string(arity) + " given)");
        std::vector<std::string> params;
        for (std::size_t i = 0; i < values; ++i) params.push_back("a" + std::to_string(i));
        if (!is_proposition(t)) p_.result_ind = concrete_ind(t);
        if (is_proposition(t)) {
            // a theorem: its statement holds for every argument; the proof is erased
            p_.proposition = true;
            p_.funs[0].params = params;
            p_.funs[0].body = unit_e();
            p_.notes.push_back(name + " is a proposition: its proof is erased, the call returns 1");
            return p_;
        }
        LP f = resolve(name, {});
        std::size_t vi = 0;
        for (char k : kinds) f = apply(f, k == 'v' ? value(var_e(params[vi++])) : erased());
        p_.funs[0].params = params;
        p_.funs[0].body = finalize(f);
        for (std::size_t i = 0; i < p_.funs.size(); ++i) p_.funs[i].recursive = calls(p_.funs[i].body, static_cast<int>(i));
        return p_;
    }

private:
    const christine::Env& env_;
    Program& p_;
    std::map<std::string, int> inds_, memo_;
    int fresh_ = 0;

    std::string fresh(const std::string& base) {
        std::string b;
        for (char c : base) b += (std::isalnum(static_cast<unsigned char>(c)) || c == '_') ? c : '_';
        if (b.empty() || std::isdigit(static_cast<unsigned char>(b[0]))) b = "v" + b;
        return b + "_" + std::to_string(++fresh_);
    }

    static bool calls(const IExpr& e, int f) {
        if (e.k == IExpr::K::call && e.fun == f) return true;
        for (const auto& a : e.args)
            if (calls(a, f)) return true;
        for (const auto& b : e.branches)
            if (calls(b.body, f)) return true;
        return false;
    }

    // ---------------------------------------------------------------- names, types

    std::optional<std::string> qualified(const std::string& n, const christine::PMap<T>& m) const {
        if (m.get(n)) return n;
        if (const auto* mod = env_.name_to_mod.get(n); mod && *mod != "local" && m.get(*mod + "." + n)) return *mod + "." + n;
        for (const auto& [k, v] : m.map())
            if (k.size() > n.size() && k.compare(k.size() - n.size() - 1, std::string::npos, "." + n) == 0) return k;
        return std::nullopt;
    }

    std::pair<std::string, std::optional<T>> global_type(const std::string& n) const {
        if (auto q = qualified(n, env_.global_ctx)) return {*q, *env_.global_ctx.get(*q)};
        if (const auto* c = env_.ctx.find(n)) return {n, c->type};
        return {n, std::nullopt};
    }

    /// 'e' a type or a proof (erased), 'f' a function, 'v' a value
    char classify(const T& type) const {
        if (!type) return 'v';
        if (christine::is(type, NK::Universe)) return 'e';
        if (christine::is(type, NK::Pi)) return 'f';
        const T h = head_of(type);
        if (christine::is(h, NK::Var)) {
            if (h->name == "Any") return 'v';
            if (h->name == "Set" || h->name == "Type" || h->name == "Prop") return 'e';
            if (is_prop_name(h->name)) return 'e';
            // a definition of a proposition (lt n m := le (Succ n) m), or a type synonym
            if (auto q = qualified(h->name, env_.defs)) {
                const T r = christine::reduce(env_, type);
                if (r && r != type && !christine::deep_equal(r, type)) return classify(r);
            }
            return 'v';
        }
        if (christine::is(h, NK::Inductive)) return is_prop_name(h->ind->name) ? 'e' : 'v';
        if (christine::is(h, NK::Lam)) {
            const T r = christine::reduce(env_, type);
            if (r && !christine::deep_equal(r, type)) return classify(r);
        }
        return 'v';
    }

    bool is_proposition(const T& concl) const { return classify(concl) == 'e' && !christine::is(concl, NK::Universe); }

    std::set<std::string> visiting_;
    /// the inductive of a type, when it is a concrete one (not a parameter, not a proposition)
    int concrete_ind(const T& type) {
        const T h = head_of(type);
        IndP ind;
        if (christine::is(h, NK::Inductive)) ind = h->ind;
        else if (christine::is(h, NK::Var)) {
            if (const IndP* x = env_.env.get(h->name)) ind = *x;
            else
                for (const auto& [n, i] : env_.env.map())
                    if (christine::names_match(n, h->name)) {
                        ind = i;
                        break;
                    }
        }
        if (!ind || is_prop_name(ind->name) || visiting_.contains(ind->name)) return -1;
        return ind_index(ind);
    }

    int ind_index(IndP ind) {
        if (ind->constrs_nil || ind->constrs.empty()) {
            if (const IndP* x = env_.env.get(ind->name)) ind = *x;
            else
                for (const auto& [n, i] : env_.env.map())
                    if (christine::names_match(n, ind->name)) {
                        ind = i;
                        break;
                    }
        }
        if (auto it = inds_.find(ind->name); it != inds_.end()) return it->second;
        visiting_.insert(ind->name);
        Ind I;
        I.name = ind->name;
        I.params = ind->params.size();
        for (const auto& c : ind->constrs) {
            Ind::Ctor C;
            C.name = c.name;
            T t = c.type;
            for (std::size_t i = 0; i < I.params && christine::is(t, NK::Pi); ++i) t = t->b;
            for (; christine::is(t, NK::Pi); t = t->b) {
                const T h = head_of(t->a);
                const bool rec = (christine::is(h, NK::Var) && christine::names_match(h->name, ind->name)) ||
                                 (christine::is(h, NK::Inductive) && christine::names_match(h->ind->name, ind->name));
                if (rec) {
                    C.args.push_back('r');
                    C.fields.push_back(-1);
                } else {
                    const char k = classify(t->a);
                    if (k == 'f')
                        throw std::invalid_argument("the constructor " + c.name + " of " + ind->name +
                                                    " holds a function (a W-type): its values are not first-order data");
                    C.args.push_back(k == 'e' ? 'e' : 'v');
                    C.fields.push_back(k == 'v' ? concrete_ind(t->a) : -1);
                }
            }
            I.ctors.push_back(C);
        }
        if (is_prop_name(ind->name)) I.enc = Ind::Enc::proposition;
        else if (I.ctors.size() == 2 && I.ctors[0].kept() == 0 && I.ctors[1].kept() == 1 &&
                 std::count(I.ctors[1].args.begin(), I.ctors[1].args.end(), 'r') == 1)
            I.enc = Ind::Enc::peano;
        else if (std::all_of(I.ctors.begin(), I.ctors.end(), [](const Ind::Ctor& c) { return c.kept() == 0; }))
            I.enc = Ind::Enc::enumeration;
        else I.enc = Ind::Enc::general;
        visiting_.erase(ind->name);
        if (auto it = inds_.find(ind->name); it != inds_.end()) return it->second;  // (reached again, below)
        p_.inds.push_back(I);
        inds_[ind->name] = static_cast<int>(p_.inds.size()) - 1;
        return inds_[ind->name];
    }

    // ---------------------------------------------------------------- terms

    LP resolve(const std::string& name, const Scope&) {
        if (name == "Any" || name == "U-1" || name.rfind("missing_branch", 0) == 0) {
            if (name.rfind("missing_branch", 0) == 0) return value(num_e(BigInt(0)));  // (unreachable)
            return erased();
        }
        if (auto q = qualified(name, env_.defs)) {
            const T d = *env_.defs.get(*q);
            if (christine::is(d, NK::Fixpoint)) {
                auto f = std::make_shared<LVal>();
                f->k = LVal::K::fix;
                f->term = d;
                f->key = *q;
                return f;
            }
            // a constructor: λ a0 … -> C a0 …
            T b = d;
            std::size_t lams = 0;
            while (christine::is(b, NK::Lam)) {
                b = b->b;
                ++lams;
            }
            if (christine::is(b, NK::Constr) && b->args.size() == lams) {
                auto c = std::make_shared<LVal>();
                c->k = LVal::K::ctor;
                c->ind = b->ind;
                c->index = b->index;
                return c;
            }
            if (christine::is(d, NK::Inductive) || christine::is(d, NK::Universe) || christine::is(d, NK::Pi)) return erased();
            // a proof (a theorem used in a definition): erased
            if (auto [full, ty] = global_type(*q); ty) {
                T c = *ty;
                while (christine::is(c, NK::Pi)) c = c->b;
                if (is_proposition(c)) return erased();
            }
            // a definition taking values: compiled once and called, like a fixpoint that does not
            // recur (inlined at every use, its body was repeated -- exponentially in the depth of the
            // calls: Data.Float's operations)
            if (christine::is(d, NK::Lam))
                if (auto [full, ty] = global_type(*q); ty) {
                    std::size_t pis = 0, values = 0;
                    for (T t = *ty; christine::is(t, NK::Pi); t = t->b) {
                        ++pis;
                        if (classify(t->a) == 'v') ++values;
                    }
                    if (pis == lams && values > 0) {
                        auto node = std::make_shared<christine::Node>();
                        node->k = NK::Fixpoint;
                        node->name = *q;
                        node->a = *ty;
                        node->b = d;
                        auto f = std::make_shared<LVal>();
                        f->k = LVal::K::fix;
                        f->term = node;
                        f->key = *q;
                        return f;
                    }
                }
            return lower(d, {});  // a definition: inlined
        }
        if (env_.env.get(name) || qualified_ind(name)) return erased();  // a type
        if (auto [full, ty] = global_type(name); ty) {
            T c = *ty;
            while (christine::is(c, NK::Pi)) c = c->b;
            if (is_proposition(c) || christine::is(*ty, NK::Universe)) return erased();
            throw std::invalid_argument(name + " is declared without a definition: it has no computational content");
        }
        throw std::invalid_argument("unknown Christine name " + name);
    }
    bool qualified_ind(const std::string& n) const {
        for (const auto& [k, v] : env_.env.map())
            if (christine::names_match(k, n)) return true;
        return false;
    }

    LP lower(const T& t, const Scope& sc) {
        if (!t) return erased();
        switch (t->k) {
            case NK::Var: {
                if (auto it = sc.find(t->name); it != sc.end()) return it->second;
                return resolve(t->name, sc);
            }
            case NK::Universe:
            case NK::Pi:
            case NK::Inductive: return erased();
            case NK::Lam: {
                auto c = std::make_shared<LVal>();
                c->k = LVal::K::closure;
                c->term = t;
                c->sc = sc;
                return c;
            }
            case NK::App: {
                auto [h, args] = christine::collect_app_args(t);
                LP f = lower(h, sc);
                for (const auto& a : args) {
                    if (f->k == LVal::K::value && christine::is(h, NK::Ind)) break;  // (an eliminator drops its arguments)
                    f = apply(f, lower(a, sc));
                }
                return f;
            }
            case NK::Let: {
                Scope s = sc;
                for (const auto& [n, d] : t->decls) s[n] = lower(d, s);
                return lower(t->b, s);
            }
            case NK::Number: return value(num_e(BigInt(t->value)));
            case NK::Constr: {
                auto c = std::make_shared<LVal>();
                c->k = LVal::K::ctor;
                c->ind = t->ind;
                c->index = t->index;
                for (const auto& a : t->args) c->given.push_back(lower(a, sc));
                return complete(c);
            }
            case NK::Fixpoint: {
                auto f = std::make_shared<LVal>();
                f->k = LVal::K::fix;
                f->term = t;
                f->key = "fix:" + christine::to_string(t);
                if (auto q = qualified(t->name, env_.defs); q && christine::deep_equal(*env_.defs.get(*q), t)) f->key = *q;
                for (const auto& a : t->args) f->given.push_back(lower(a, sc));
                return complete(f);
            }
            case NK::Ind: return lower_match(t, sc);
            default: throw std::invalid_argument("cannot compile " + christine::to_string(t));
        }
    }

    std::size_t fix_arity(const T& fix) const {
        std::size_t n = 0;
        for (T t = fix->a; christine::is(t, NK::Pi); t = t->b) ++n;
        if (n == 0)
            for (T b = fix->b; christine::is(b, NK::Lam); b = b->b) ++n;
        return n;
    }
    std::size_t ctor_arity(const IndP& ind, int index) {
        const Ind& I = p_.inds[static_cast<std::size_t>(ind_index(ind))];
        return I.params + I.ctors[static_cast<std::size_t>(index - 1)].args.size();
    }

    LP complete(const std::shared_ptr<LVal>& v) {
        if (v->k == LVal::K::ctor && v->given.size() == ctor_arity(v->ind, v->index)) return value(make_ctor(*v));
        if (v->k == LVal::K::fix && v->given.size() == fix_arity(v->term)) return value(make_call(*v));
        return v;
    }

    LP apply(const LP& f, const LP& a) {
        switch (f->k) {
            case LVal::K::erased: return erased();
            case LVal::K::value: throw std::invalid_argument("a value applied to an argument (a higher-order value)");
            case LVal::K::ih: throw std::invalid_argument("an induction hypothesis used as a function");
            case LVal::K::closure: {
                Scope s = f->sc;
                if (classify(f->term->a) == 'e') {
                    s[f->term->name] = erased();
                    return lower(f->term->b, s);
                }
                // a computed argument is bound once (let x = a in body), not copied into every use:
                // values are immutable, so each use may share it -- copying it made each inlined
                // definition repeat its arguments' computations, exponentially in the nesting
                if (a->k == LVal::K::value && a->e.k != IExpr::K::var && a->e.k != IExpr::K::num && a->e.k != IExpr::K::unit) {
                    const std::string x = fresh(f->term->name);
                    s[f->term->name] = value(var_e(x));
                    const LP r = lower(f->term->b, s);
                    if (r->k == LVal::K::value) {
                        IExpr l;
                        l.k = IExpr::K::let;
                        l.name = x;
                        l.args = {a->e, r->e};
                        return value(std::move(l));
                    }
                    // (a function or a partial application: the argument substituted, as before)
                    s[f->term->name] = a;
                    return lower(f->term->b, s);
                }
                s[f->term->name] = a;
                return lower(f->term->b, s);
            }
            case LVal::K::ctor:
            case LVal::K::fix: {
                auto g = std::make_shared<LVal>(*f);
                g->given.push_back(a);
                return complete(g);
            }
        }
        return erased();
    }

    IExpr finalize(const LP& v) {
        switch (v->k) {
            case LVal::K::value: return v->e;
            case LVal::K::erased: return unit_e();
            case LVal::K::ctor: {
                // its parameters left out (nil for nil A)
                const Ind& I = p_.inds[static_cast<std::size_t>(ind_index(v->ind))];
                const auto& C = I.ctors[static_cast<std::size_t>(v->index - 1)];
                if (v->given.size() == C.args.size()) {
                    LVal w = *v;
                    std::vector<LP> g(I.params, erased());
                    g.insert(g.end(), v->given.begin(), v->given.end());
                    w.given = g;
                    return make_ctor(w);
                }
                throw std::invalid_argument("the constructor " + C.name + " applied partially");
            }
            case LVal::K::fix: throw std::invalid_argument("the recursive function " + v->key + " applied partially");
            case LVal::K::closure: throw std::invalid_argument("a function where a value is expected");
            case LVal::K::ih: throw std::invalid_argument("an induction hypothesis used as a value (a proof term)");
        }
        return unit_e();
    }

    IExpr make_ctor(const LVal& c) {
        const int ii = ind_index(c.ind);
        const Ind& I = p_.inds[static_cast<std::size_t>(ii)];
        if (I.enc == Ind::Enc::proposition) return unit_e();
        const auto& C = I.ctors[static_cast<std::size_t>(c.index - 1)];
        IExpr e;
        e.k = IExpr::K::ctor;
        e.ind = ii;
        e.ctor = c.index - 1;
        for (std::size_t i = 0; i < C.args.size(); ++i)
            if (C.args[i] != 'e') e.args.push_back(finalize(c.given[I.params + i]));
        return e;
    }

    /// A key for a function argument, for specialisation; it must not capture local values
    std::string fn_key(const LP& v) {
        switch (v->k) {
            case LVal::K::fix: {
                std::string k = "fix:" + v->key;
                for (const auto& g : v->given) k += "," + (g->k == LVal::K::value ? throw std::invalid_argument("a recursive function partially applied to values, as an argument") : fn_key(g));
                return k;
            }
            case LVal::K::ctor: return "ctor:" + v->ind->name + "#" + std::to_string(v->index) + "/" + std::to_string(v->given.size());
            case LVal::K::erased: return "_";
            case LVal::K::closure: {
                std::string k = "λ:" + christine::to_string(v->term);
                for (const auto& [n, b] : v->sc) {
                    if (!mentions(v->term, n)) continue;
                    if (b->k == LVal::K::value || b->k == LVal::K::ih)
                        throw std::invalid_argument("a function argument capturing the local value " + n +
                                                    " (pass it as an argument instead)");
                    k += "," + n + "=" + fn_key(b);
                }
                return k;
            }
            default: throw std::invalid_argument("a value where a function is expected");
        }
    }
    static bool mentions(const T& t, const std::string& n) {
        if (!t) return false;
        if (christine::is(t, NK::Var)) return t->name == n;
        if ((christine::is(t, NK::Lam) || christine::is(t, NK::Pi)) && t->name == n) return mentions(t->a, n);
        if (mentions(t->a, n) || mentions(t->b, n)) return true;
        for (const auto& a : t->args)
            if (mentions(a, n)) return true;
        for (const auto& [x, d] : t->decls)
            if (mentions(d, n)) return true;
        return false;
    }

    IExpr make_call(const LVal& f) {
        // the parameters: value, function, erased
        std::vector<std::pair<std::string, char>> ps;
        {
            T t = f.term->a;
            T b = f.term->b;
            std::size_t n = fix_arity(f.term);
            for (std::size_t i = 0; i < n; ++i) {
                std::string name = christine::is(b, NK::Lam) ? b->name : "p" + std::to_string(i);
                char k = 'v';
                if (christine::is(t, NK::Pi)) {
                    k = classify(t->a);
                    t = t->b;
                } else if (christine::is(b, NK::Lam)) {
                    k = classify(b->a);
                }
                if (christine::is(b, NK::Lam)) b = b->b;
                ps.emplace_back(name, k);
            }
        }
        std::string key = f.key + "(";
        std::vector<IExpr> args;
        for (std::size_t i = 0; i < ps.size(); ++i) {
            const LP& a = f.given[i];
            if (ps[i].second == 'e') continue;
            if (ps[i].second == 'f' || (a->k != LVal::K::value && a->k != LVal::K::erased && a->k != LVal::K::ctor)) {
                key += ps[i].first + "=" + fn_key(a) + ";";
                continue;
            }
            args.push_back(finalize(a));
        }
        key += ")";
        int idx;
        if (auto it = memo_.find(key); it != memo_.end()) idx = it->second;
        else {
            idx = static_cast<int>(p_.funs.size());
            memo_[key] = idx;
            Fun fn;
            fn.name = short_name(f.key.rfind("fix:", 0) == 0 ? f.term->name : f.key);
            // specialised for its function arguments: name[f := …]
            std::string spec;
            for (std::size_t i = 0; i < ps.size(); ++i)
                if (ps[i].second == 'f' || (f.given[i]->k != LVal::K::value && f.given[i]->k != LVal::K::erased && f.given[i]->k != LVal::K::ctor))
                    spec += (spec.empty() ? "" : ", ") + ps[i].first + " := " + describe(f.given[i]);
            if (!spec.empty()) fn.name += "[" + spec + "]";
            p_.funs.push_back(fn);
            Scope s;
            // the fixpoint's own name: itself (its recursive calls)
            auto self = std::make_shared<LVal>();
            self->k = LVal::K::fix;
            self->term = f.term;
            self->key = f.key;
            s[f.term->name] = self;
            std::vector<std::string> params;
            T b = f.term->b;
            std::size_t i = 0;
            for (; i < ps.size() && christine::is(b, NK::Lam); ++i, b = b->b) {
                const LP& a = f.given[i];
                if (ps[i].second == 'e') s[b->name] = erased();
                else if (ps[i].second == 'f' || (a->k != LVal::K::value && a->k != LVal::K::erased && a->k != LVal::K::ctor)) s[b->name] = a;
                else {
                    const std::string v = fresh(b->name);
                    params.push_back(v);
                    s[b->name] = value(var_e(v));
                }
            }
            if (i < ps.size()) throw std::invalid_argument(f.key + ": its body takes fewer arguments than its type");
            p_.funs[static_cast<std::size_t>(idx)].params = params;
            IExpr body = finalize(lower(b, s));
            p_.funs[static_cast<std::size_t>(idx)].body = std::move(body);
        }
        IExpr e;
        e.k = IExpr::K::call;
        e.fun = idx;
        e.args = std::move(args);
        return e;
    }
    std::string describe(const LP& v) const {
        switch (v->k) {
            case LVal::K::fix: return short_name(v->key.rfind("fix:", 0) == 0 ? v->term->name : v->key);
            case LVal::K::ctor: return v->ind->name + "#" + std::to_string(v->index);
            case LVal::K::closure: return christine::to_string(v->term);
            default: return "_";
        }
    }

    LP lower_match(const T& t, const Scope& sc) {
        const int ii = ind_index(t->ind);
        const Ind I = p_.inds[static_cast<std::size_t>(ii)];
        if (I.enc == Ind::Enc::proposition) throw std::invalid_argument("a match on a proof of " + I.name + " (proofs are erased)");
        IExpr scrut = finalize(lower(t->b, sc));
        std::string sv;
        IExpr out;
        if (scrut.k == IExpr::K::var) sv = scrut.name;
        else sv = fresh("s");
        IExpr m;
        m.k = IExpr::K::match;
        m.ind = ii;
        m.args.push_back(var_e(sv));
        for (std::size_t c = 0; c < I.ctors.size(); ++c) {
            Branch br;
            br.ctor = static_cast<int>(c);
            LP f = c < t->args.size() ? lower(t->args[c], sc) : value(num_e(BigInt(0)));
            for (char k : I.ctors[c].args) {
                if (k == 'e') {
                    f = apply(f, erased());
                    continue;
                }
                const std::string v = fresh("x");
                br.vars.push_back(v);
                f = apply(f, value(var_e(v)));
                if (k == 'r' && f->k == LVal::K::closure) {
                    auto ih = std::make_shared<LVal>();
                    ih->k = LVal::K::ih;
                    f = apply(f, ih);
                }
            }
            br.body = finalize(f);
            m.branches.push_back(std::move(br));
        }
        if (scrut.k == IExpr::K::var) return value(m);
        IExpr l;
        l.k = IExpr::K::let;
        l.name = sv;
        l.args = {scrut, m};
        return value(l);
    }
};

std::string expr_text(const Program& p, const IExpr& e, int ind) {
    const std::string pad(static_cast<std::size_t>(ind), ' ');
    switch (e.k) {
        case IExpr::K::var: return e.name;
        case IExpr::K::num: return e.value.to_string();
        case IExpr::K::unit: return "()";
        case IExpr::K::ctor: {
            std::string s = p.inds[static_cast<std::size_t>(e.ind)].ctors[static_cast<std::size_t>(e.ctor)].name;
            for (const auto& a : e.args) s += " " + (a.k == IExpr::K::var || a.k == IExpr::K::num ? expr_text(p, a, ind) : "(" + expr_text(p, a, ind) + ")");
            return s;
        }
        case IExpr::K::call: {
            std::string s = p.funs[static_cast<std::size_t>(e.fun)].name + "(";
            for (std::size_t i = 0; i < e.args.size(); ++i) s += (i ? ", " : "") + expr_text(p, e.args[i], ind);
            return s + ")";
        }
        case IExpr::K::let: return "let " + e.name + " = " + expr_text(p, e.args[0], ind) + " in\n" + pad + expr_text(p, e.args[1], ind);
        case IExpr::K::match: {
            std::string s = "match " + expr_text(p, e.args[0], ind) + " with";
            const Ind& I = p.inds[static_cast<std::size_t>(e.ind)];
            for (const auto& b : e.branches) {
                s += "\n" + pad + "| " + I.ctors[static_cast<std::size_t>(b.ctor)].name;
                for (const auto& v : b.vars) s += " " + v;
                s += " => " + expr_text(p, b.body, ind + 4);
            }
            return s + "\n" + pad + "end";
        }
    }
    return "";
}

}  // namespace

std::string Program::to_string() const {
    std::string out;
    for (std::size_t i = 0; i < funs.size(); ++i) {
        const auto& f = funs[i];
        out += std::string(i == 0 ? "entry " : (f.recursive ? "fixpoint " : "function ")) + f.name + "(";
        for (std::size_t j = 0; j < f.params.size(); ++j) out += (j ? ", " : "") + f.params[j];
        out += ") =\n  " + expr_text(*this, f.body, 2) + "\n";
    }
    for (const auto& n : notes) out += "-- " + n + "\n";
    return out;
}


namespace {

/// a function of the program, as an identifier
std::string fun_ident(const Program& p, std::size_t i, const std::string& base) {
    std::string b;
    for (char c : base) b += (std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '.') ? c : '_';
    if (i == 0) return b;
    std::string own;
    for (char c : short_name(p.funs[i].name.substr(0, p.funs[i].name.find('['))))
        own += (std::isalnum(static_cast<unsigned char>(c)) || c == '_') ? c : '_';
    return b + "_" + own + std::to_string(i);
}

struct Printer {
    const Program& p;
    std::string base;
    bool cpp = false;
    std::ostringstream o;
    int fresh = 0;
    std::set<std::string> declared;  // (C++: the variables declared in the function)

    std::string tag(int ind, int ctor) const {
        const Ind& I = p.inds[static_cast<std::size_t>(ind)];
        return short_name(I.name) + "." + short_name(I.ctors[static_cast<std::size_t>(ctor)].name);
    }
    std::string var(const std::string& v) const { return cpp ? "v_" + v : v; }
    std::string num(const BigInt& v) const { return cpp ? "orch::num(\"" + v.to_string() + "\")" : v.to_string(); }
    void line(int d, const std::string& s) { o << std::string(2 * static_cast<std::size_t>(d), ' ') << s << "\n"; }
    void set(int d, const std::string& into, const std::string& v) {
        if (into.empty()) line(d, "return " + v + ";");
        else line(d, var(into) + " = " + v + ";");
    }

    std::string expr(const IExpr& e, int d) {
        switch (e.k) {
            case IExpr::K::var: return var(e.name);
            case IExpr::K::num: return num(e.value);
            case IExpr::K::unit: return cpp ? "Number(0)" : "0";
            case IExpr::K::ctor: {
                const Ind& I = p.inds[static_cast<std::size_t>(e.ind)];
                std::vector<std::string> as;
                for (const auto& a : e.args) as.push_back(expr(a, d));
                switch (I.enc) {
                    case Ind::Enc::peano:
                        if (as.empty()) return cpp ? "Number(0)" : "0";
                        return cpp ? "orch::ap(ctx, mdf::Fn::add, {" + as[0] + ", Number(1)}, \"\")" : "(" + as[0] + " + 1)";
                    case Ind::Enc::enumeration: return cpp ? "Number(" + std::to_string(e.ctor) + ")" : std::to_string(e.ctor);
                    case Ind::Enc::proposition: return cpp ? "Number(1)" : "1";
                    case Ind::Enc::general: {
                        std::string a;
                        for (const auto& x : as) a += (a.empty() ? "" : ", ") + x;
                        if (cpp) return "orch::make(\"" + tag(e.ind, e.ctor) + "\", {" + a + "})";
                        return as.empty() ? tag(e.ind, e.ctor) : tag(e.ind, e.ctor) + "(" + a + ")";
                    }
                }
                return "0";
            }
            case IExpr::K::call: {
                std::string a;
                for (const auto& x : e.args) a += (a.empty() ? "" : ", ") + expr(x, d);
                if (cpp) return base + "_f" + std::to_string(e.fun) + "(ctx" + (a.empty() ? "" : ", " + a) + ")";
                const std::string f = fun_ident(p, static_cast<std::size_t>(e.fun), base);
                return f + "(" + a + ")";
            }
            default: {
                // a match or a let inside an expression: computed first, into a fresh variable
                const std::string t = "t" + std::to_string(++fresh);
                if (cpp) line(d, "Number " + var(t) + " = Number(0);");
                stmts(e, d, t);
                return var(t);
            }
        }
    }

    void stmts(const IExpr& e, int d, const std::string& into) {
        if (e.k == IExpr::K::let) {
            const std::string v = expr(e.args[0], d);
            if (cpp) line(d, "Number " + var(e.name) + " = " + v + ";");
            else line(d, e.name + " := " + v + ";");
            stmts(e.args[1], d, into);
            return;
        }
        if (e.k != IExpr::K::match) {
            set(d, into, expr(e, d));
            return;
        }
        const Ind& I = p.inds[static_cast<std::size_t>(e.ind)];
        const std::string x = expr(e.args[0], d);
        if (cpp) line(d, "ctx.steps += 1;");
        for (std::size_t b = 0; b < e.branches.size(); ++b) {
            const Branch& br = e.branches[b];
            const auto& C = I.ctors[static_cast<std::size_t>(br.ctor)];
            std::string test;
            std::vector<std::string> binds;  // var := the i-th field
            switch (I.enc) {
                case Ind::Enc::peano:
                    test = br.vars.empty() ? (cpp ? "orch::cmp(" + x + ", Number(0), \"<=\")" : x + " == 0")
                                           : (cpp ? "orch::cmp(" + x + ", Number(0), \">\")" : x + " > 0");
                    if (!br.vars.empty()) binds.push_back(cpp ? "Number " + var(br.vars[0]) + " = orch::ap(ctx, mdf::Fn::sub, {" + x + ", Number(1)}, \"\");"
                                                              : br.vars[0] + " := " + x + " - 1;");
                    break;
                case Ind::Enc::enumeration:
                case Ind::Enc::proposition:
                    test = cpp ? "orch::cmp(" + x + ", Number(" + std::to_string(br.ctor) + "), \"==\")" : x + " == " + std::to_string(br.ctor);
                    break;
                case Ind::Enc::general:
                    test = cpp ? "orch::is(" + x + ", \"" + tag(e.ind, br.ctor) + "\")" : "";
                    for (std::size_t i = 0; i < br.vars.size(); ++i)
                        if (cpp) binds.push_back("Number " + var(br.vars[i]) + " = orch::proj(ctx, " + x + ", " + std::to_string(i) + ", \"\");");
                    break;
            }
            if (!cpp && I.enc == Ind::Enc::general) {
                if (b == 0) line(d, "match " + x + " {");
                std::string vs;
                for (const auto& v : br.vars) vs += (vs.empty() ? "" : ", ") + v;
                line(d + 1, tag(e.ind, br.ctor) + (vs.empty() ? "" : "(" + vs + ")") + " => {");
                stmts(br.body, d + 2, into);
                line(d + 1, "}");
                if (b + 1 == e.branches.size()) line(d, "}");
                continue;
            }
            (void)C;
            line(d, std::string(b == 0 ? "if" : "} else if") + " (" + test + ") {");
            for (const auto& x2 : binds) line(d + 1, x2);
            stmts(br.body, d + 1, into);
            if (b + 1 == e.branches.size()) line(d, "}");
        }
    }
};

}  // namespace

std::string structured_while(const Program& p, const std::string& name) {
    Printer pr{p, name};
    for (std::size_t i = 0; i < p.funs.size(); ++i) {
        const Fun& f = p.funs[i];
        std::string ps;
        for (const auto& x : f.params) ps += (ps.empty() ? "" : ", ") + x;
        pr.o << "private function " << fun_ident(p, i, name) << "(" << ps << ")" << (f.recursive ? "   // recursive" : "") << "\n{\n";
        if (p.proposition && i == 0) pr.o << "  return 1;   // a proposition: its proof is erased\n";
        else pr.stmts(f.body, 1, "");
        pr.o << "}\n";
    }
    return pr.o.str();
}

std::string structured_cpp(const Program& p, const std::string& entry) {
    Printer pr{p, entry, true};
    // the functions, declared first (they may call each other)
    for (std::size_t i = 0; i < p.funs.size(); ++i) {
        std::string ps;
        for (std::size_t k = 0; k < p.funs[i].params.size(); ++k) ps += ", Number";
        pr.o << "Number " << entry << "_f" << i << "(Ctx&" << ps << ");\n";
    }
    for (std::size_t i = 0; i < p.funs.size(); ++i) {
        const Fun& f = p.funs[i];
        std::string ps;
        for (const auto& x : f.params) ps += ", Number v_" + x;
        pr.o << "Number " << entry << "_f" << i << "(Ctx& ctx" << ps << ") {   // " << f.name << "\n  ctx.steps += 1;\n";
        Printer body{p, entry, true};
        if (p.proposition && i == 0) body.o << "  return Number(1);\n";
        else body.stmts(f.body, 1, "");
        pr.o << body.o.str() << "  return Number(0);\n}\n";
    }
    // the entry: a natural number floor(max(0, x)), a structured value as it is
    pr.o << "Number " << entry << "(Ctx& ctx, std::vector<Number> args) {\n";
    pr.o << "  for (auto& a : args) if (!a.data()) a = orch::ap(ctx, mdf::Fn::floor, {orch::ap(ctx, mdf::Fn::max, {a, Number(0)}, \"\")}, \"\");\n";
    pr.o << "  while (args.size() < " << p.funs[0].params.size() << ") args.push_back(Number(0));\n";
    std::string as;
    for (std::size_t k = 0; k < p.funs[0].params.size(); ++k) as += ", args[" + std::to_string(k) + "]";
    pr.o << "  return " << entry << "_f0(ctx" << as << ");\n}\n";
    return pr.o.str();
}

Program extract(const christine::Env& env, const std::string& name, std::size_t arity) {
    Program p;
    Lowering l(env, p);
    return l.run(name, arity);
}

// ================================================================ the reference semantics

namespace {
struct Evaluator {
    const Program& p;
    std::size_t calls = 0, depth = 0;
    BigInt eval(const IExpr& e, std::map<std::string, BigInt>& env) {
        switch (e.k) {
            case IExpr::K::var: return env.at(e.name);
            case IExpr::K::num: return e.value;
            case IExpr::K::unit: return BigInt(1);
            case IExpr::K::ctor: {
                std::vector<BigInt> vs;
                for (const auto& a : e.args) vs.push_back(eval(a, env));
                return encode(p.inds[static_cast<std::size_t>(e.ind)], e.ctor, vs);
            }
            case IExpr::K::call: {
                std::vector<BigInt> vs;
                for (const auto& a : e.args) vs.push_back(eval(a, env));
                return call(e.fun, vs);
            }
            case IExpr::K::let: {
                const BigInt v = eval(e.args[0], env);
                auto saved = env.find(e.name) == env.end() ? std::nullopt : std::optional<BigInt>(env[e.name]);
                env[e.name] = v;
                BigInt r = eval(e.args[1], env);
                if (saved) env[e.name] = *saved;
                return r;
            }
            case IExpr::K::match: {
                auto [c, vs] = decode(p.inds[static_cast<std::size_t>(e.ind)], eval(e.args[0], env));
                const Branch& b = e.branches[static_cast<std::size_t>(c)];
                for (std::size_t i = 0; i < b.vars.size(); ++i) env[b.vars[i]] = vs[i];
                return eval(b.body, env);
            }
        }
        return BigInt(0);
    }
    BigInt call(int f, const std::vector<BigInt>& args) {
        ++calls;
        if (++depth > 100000) throw std::runtime_error("too deep a recursion");
        const Fun& fn = p.funs[static_cast<std::size_t>(f)];
        std::map<std::string, BigInt> env;
        for (std::size_t i = 0; i < fn.params.size(); ++i) env[fn.params[i]] = args.at(i);
        BigInt r = eval(fn.body, env);
        --depth;
        return r;
    }
};
}  // namespace

BigInt evaluate(const Program& p, const std::vector<BigInt>& args, std::size_t* calls) {
    Evaluator ev{p};
    BigInt r = ev.call(0, args);
    if (calls) *calls = ev.calls;
    return r;
}

// ================================================================ the block machine

namespace {

class Builder {
public:
    Builder(const Program& p, Machine& m) : p_(p), m_(m) {}

    void run() {
        m_.entry.assign(p_.funs.size(), 0);
        m_.regs.assign(p_.funs.size(), {});
        m_.params.assign(p_.funs.size(), {});
        m_.block_count.assign(p_.funs.size(), 0);
        for (std::size_t f = 0; f < p_.funs.size(); ++f) {
            fun_ = static_cast<int>(f);
            temps_ = 0;
            for (const auto& x : p_.funs[f].params) m_.params[f].push_back(reg(x));
            for (const auto& r : m_.params[f]) note(r);
            cur_ = open();
            m_.entry[f] = cur_;
            const std::string rv = reg("result");
            note(rv);
            emit(p_.funs[f].body, rv);
            Block& b = blk(cur_);
            b.term = Block::Term::ret;
            b.value = rv;
        }
        m_.registers.insert({"pc", "sp", "rv", "tp", "tq", "tx"});
        for (const auto& b : m_.blocks) ++m_.block_count[static_cast<std::size_t>(b.fun)];
        // the registers a call saves: those read after it, in its function (from its continuation on)
        for (auto& b : m_.blocks) {
            if (b.term != Block::Term::call) continue;
            std::set<int> seen;
            std::vector<int> todo{b.next};
            std::set<std::string> read;
            while (!todo.empty()) {
                const int id = todo.back();
                todo.pop_back();
                if (id <= 0 || !seen.insert(id).second) continue;
                const Block& k = m_.blocks[static_cast<std::size_t>(id - 1)];
                for (const auto& i : k.code) {
                    if (!i.a.empty()) read.insert(i.a);
                    if (!i.b.empty()) read.insert(i.b);
                }
                if (!k.test.empty()) read.insert(k.test);
                for (const auto& a : k.args) read.insert(a);
                if (!k.value.empty()) read.insert(k.value);
                if (k.term == Block::Term::jump || k.term == Block::Term::branch || k.term == Block::Term::call) todo.push_back(k.next);
                if (k.term == Block::Term::branch) todo.push_back(k.other);
            }
            for (const auto& r : m_.regs[static_cast<std::size_t>(b.fun)])
                if (read.contains(r)) b.saved.push_back(r);
        }
    }

private:
    const Program& p_;
    Machine& m_;
    int fun_ = 0, cur_ = 0, temps_ = 0;

    std::string reg(const std::string& x) const { return "f" + std::to_string(fun_) + "." + x; }
    std::string temp() {
        const std::string r = reg("t" + std::to_string(++temps_));
        note(r);
        return r;
    }
    void note(const std::string& r) {
        auto& v = m_.regs[static_cast<std::size_t>(fun_)];
        auto& seen = noted_[fun_];  // (a set beside the list: the large modules have many temporaries)
        if (seen.insert(r).second) v.push_back(r);
        m_.registers.insert(r);
    }
    std::map<int, std::unordered_set<std::string>> noted_;
    int open() {
        Block b;
        b.id = static_cast<int>(m_.blocks.size()) + 1;
        b.fun = fun_;
        m_.blocks.push_back(b);
        return b.id;
    }
    Block& blk(int id) { return m_.blocks[static_cast<std::size_t>(id - 1)]; }
    void add(Instr i) { blk(cur_).code.push_back(std::move(i)); }
    void set_num(const std::string& d, const BigInt& v) {
        Instr i;
        i.k = Instr::K::set_num;
        i.dst = d;
        i.num = v;
        add(i);
    }
    void copy(const std::string& d, const std::string& a) {
        Instr i;
        i.k = Instr::K::copy;
        i.dst = d;
        i.a = a;
        add(i);
    }

    void emit(const IExpr& e, const std::string& dst) {
        switch (e.k) {
            case IExpr::K::var: {
                const std::string r = reg(e.name);
                note(r);
                copy(dst, r);
                return;
            }
            case IExpr::K::num: set_num(dst, e.value); return;
            case IExpr::K::unit: set_num(dst, BigInt(1)); return;
            case IExpr::K::let: {
                const std::string r = reg(e.name);
                note(r);
                emit(e.args[0], r);
                emit(e.args[1], dst);
                return;
            }
            case IExpr::K::ctor: {
                std::vector<std::string> as;
                for (const auto& a : e.args) {
                    const std::string t = temp();
                    emit(a, t);
                    as.push_back(t);
                }
                const Ind& I = p_.inds[static_cast<std::size_t>(e.ind)];
                switch (I.enc) {
                    case Ind::Enc::peano:
                        if (e.ctor == 0) set_num(dst, BigInt(0));
                        else {
                            Instr i;
                            i.k = Instr::K::inc;
                            i.dst = dst;
                            i.a = as[0];
                            add(i);
                        }
                        return;
                    case Ind::Enc::enumeration: set_num(dst, BigInt(e.ctor)); return;
                    case Ind::Enc::proposition: set_num(dst, BigInt(1)); return;
                    case Ind::Enc::general: {
                        const std::string acc = temp();
                        set_num(acc, BigInt(0));
                        for (std::size_t i = as.size(); i-- > 0;) {
                            if (i + 1 == as.size()) {
                                copy(acc, as[i]);
                                continue;
                            }
                            Instr x;
                            x.k = Instr::K::pair;
                            x.dst = acc;
                            x.a = as[i];
                            x.b = acc;
                            add(x);
                        }
                        const std::string c = temp();
                        set_num(c, BigInt(e.ctor));
                        Instr x;
                        x.k = Instr::K::pair;
                        x.dst = dst;
                        x.a = c;
                        x.b = acc;
                        add(x);
                        return;
                    }
                }
                return;
            }
            case IExpr::K::call: {
                std::vector<std::string> as;
                for (const auto& a : e.args) {
                    const std::string t = temp();
                    emit(a, t);
                    as.push_back(t);
                }
                const int cont = open();
                Block& b = blk(cur_);
                b.term = Block::Term::call;
                b.callee = e.fun;
                b.args = as;
                b.next = cont;
                cur_ = cont;
                // the continuation (the caller's registers restored by the return): the result
                copy(dst, "rv");
                return;
            }
            case IExpr::K::match: {
                const IExpr& s = e.args[0];
                std::string sr = reg(s.name);
                note(sr);
                const Ind& I = p_.inds[static_cast<std::size_t>(e.ind)];
                const int join = open();
                std::string ctor_reg = sr, rest;
                if (I.enc == Ind::Enc::general) {
                    ctor_reg = temp();
                    rest = temp();
                    Instr u;
                    u.k = Instr::K::unpair;
                    u.dst = ctor_reg;
                    u.dst2 = rest;
                    u.a = sr;
                    add(u);
                }
                // a chain of tests on the constructor
                for (std::size_t c = 0; c < e.branches.size(); ++c) {
                    const Branch& br = e.branches[c];
                    const int body = open();
                    const bool last = c + 1 == e.branches.size();
                    const int next = last ? 0 : open();
                    Block& b = blk(cur_);
                    if (last) {
                        b.term = Block::Term::jump;
                        b.next = body;
                    } else {
                        b.term = Block::Term::branch;
                        b.test = ctor_reg;
                        b.with = BigInt(static_cast<long long>(c));
                        b.next = body;
                        b.other = next;
                    }
                    cur_ = body;
                    if (I.enc == Ind::Enc::peano && c == 1) {
                        const std::string k = reg(br.vars[0]);
                        note(k);
                        Instr d;
                        d.k = Instr::K::dec;
                        d.dst = k;
                        d.a = sr;
                        add(d);
                    } else if (I.enc == Ind::Enc::general) {
                        const std::string r = temp();
                        copy(r, rest);
                        for (std::size_t vi = 0; vi < br.vars.size(); ++vi) {
                            const std::string x = reg(br.vars[vi]);
                            note(x);
                            if (vi + 1 == br.vars.size()) {
                                copy(x, r);
                                break;
                            }
                            Instr u;
                            u.k = Instr::K::unpair;
                            u.dst = x;
                            u.dst2 = r;
                            u.a = r;
                            add(u);
                        }
                    }
                    emit(br.body, dst);
                    Block& end = blk(cur_);
                    end.term = Block::Term::jump;
                    end.next = join;
                    cur_ = next;
                }
                cur_ = join;
                return;
            }
        }
    }
};

}  // namespace

Machine compile(const Program& p) {
    Machine m;
    Builder b(p, m);
    b.run();
    return m;
}

// ---------------------------------------------------------------- its semantics

BlockMachine::BlockMachine(const Machine& m) : m_(m) {
    add_rule([](const std::shared_ptr<Config>& c) { return (bool)c; },
             [this](language_semantics<Config, std::string, Config>*, const std::shared_ptr<Config>& c) {
                 std::vector<std::pair<std::string, std::shared_ptr<Config>>> out;
                 if (auto n = step(*c)) out.emplace_back("b" + c->regs.at("pc").to_string(), std::make_shared<Config>(*n));
                 return out;
             });
}

std::shared_ptr<Config> BlockMachine::start(const std::vector<BigInt>& args) const {
    auto c = std::make_shared<Config>();
    for (const auto& r : m_.registers) c->regs[r] = BigInt(0);
    for (std::size_t i = 0; i < m_.params[0].size(); ++i) c->regs[m_.params[0][i]] = args.at(i);
    c->regs["pc"] = BigInt(m_.entry[0]);
    return c;
}

std::optional<Config> BlockMachine::step(const Config& c0) const {
    const auto pc = c0.regs.at("pc").to_ll();
    if (!pc || *pc == 0) return std::nullopt;
    Config c = c0;
    auto& R = c.regs;
    const Block& b = m_.blocks.at(static_cast<std::size_t>(*pc - 1));
    for (const auto& i : b.code) switch (i.k) {
            case Instr::K::set_num: R[i.dst] = i.num; break;
            case Instr::K::copy: R[i.dst] = R.at(i.a); break;
            case Instr::K::inc: R[i.dst] = R.at(i.a) + BigInt(1); break;
            case Instr::K::dec: R[i.dst] = R.at(i.a) - BigInt(1); break;
            case Instr::K::pair: R[i.dst] = pair(R.at(i.a), R.at(i.b)); break;
            case Instr::K::unpair: {
                auto [x, y] = unpair(R.at(i.a));
                R[i.dst] = x;
                R[i.dst2] = y;
                break;
            }
        }
    switch (b.term) {
        case Block::Term::jump: R["pc"] = BigInt(b.next); break;
        case Block::Term::halt: R["pc"] = BigInt(0); break;
        case Block::Term::branch: R["pc"] = BigInt(R.at(b.test) == b.with ? b.next : b.other); break;
        case Block::Term::call: {
            // push the caller's registers, then the continuation; the arguments into the callee's parameters
            std::vector<BigInt> vals;
            for (const auto& a : b.args) vals.push_back(R.at(a));
            for (const auto& r : b.saved) R["sp"] = pair(R.at(r), R.at("sp"));
            R["sp"] = pair(BigInt(b.next), R.at("sp"));
            const auto& ps = m_.params[static_cast<std::size_t>(b.callee)];
            for (std::size_t k = 0; k < ps.size(); ++k) R[ps[k]] = vals[k];
            R["pc"] = BigInt(m_.entry[static_cast<std::size_t>(b.callee)]);
            break;
        }
        case Block::Term::ret: {
            R["rv"] = R.at(b.value);
            if (R.at("sp").is_zero()) R["pc"] = BigInt(0);
            else {
                auto [cont, sp] = unpair(R.at("sp"));
                R["sp"] = sp;
                // the caller's registers its call saved, in reverse
                const auto c_id = cont.to_ll().value();
                const Block* call = nullptr;
                for (const auto& k : m_.blocks)
                    if (k.term == Block::Term::call && k.next == c_id) call = &k;
                const std::vector<std::string> none;
                const auto& regs = call ? call->saved : none;
                for (std::size_t j = regs.size(); j-- > 0;) {
                    auto [v, s2] = unpair(R.at("sp"));
                    R[regs[j]] = v;
                    R["sp"] = s2;
                }
                R["pc"] = cont;
            }
            break;
        }
    }
    return c;
}

std::tuple<BigInt, std::size_t, std::size_t> BlockMachine::run_measured(const std::vector<BigInt>& args, std::size_t max_steps) const {
    Config c = *start(args);
    std::size_t n = 0, bits = 0;
    while (auto next = step(c)) {
        c = std::move(*next);
        for (const auto& [r, v] : c.regs)
            if (r != "sp") bits = std::max(bits, bitlen(v));  // (the stack is never the first of a pair)
        if (++n > max_steps) throw std::runtime_error("the machine exceeded " + std::to_string(max_steps) + " steps");
    }
    return {c.regs.at("rv"), n, bits};
}

std::pair<BigInt, std::size_t> BlockMachine::run(const std::vector<BigInt>& args, std::size_t max_steps) const {
    Config c = *start(args);
    std::size_t n = 0;
    while (auto next = step(c)) {
        c = std::move(*next);
        if (++n > max_steps) throw std::runtime_error("the machine exceeded " + std::to_string(max_steps) + " steps");
    }
    return {c.regs.at("rv"), n};
}

// ================================================================ the cost certificate

namespace {

using cost::Cost;

struct M {
    Cost v, b;  ///< value (for a non-Peano code: a bound on the numbers it holds), bit length
    /// size: the constructors of a structure along its recursive positions (the activations of a
    /// structural recursion over it), at least those of the structures it holds; 0 for a number
    Cost s = cost::num(0);
    /// height: the longest path of constructors along the recursive positions (the levels of a
    /// structural recursion over it); 0 for a number
    Cost h = cost::num(0);
};
M mmax(const M& x, const M& y) { return {cost::max(x.v, y.v), cost::max(x.b, y.b), cost::max(x.s, y.s), cost::max(x.h, y.h)}; }
M msubst(const M& m, const std::map<std::string, Cost>& by) {
    return {cost::subst(m.v, by), cost::subst(m.b, by), cost::subst(m.s, by), cost::subst(m.h, by)};
}

/// c ≤ Σ k_x·x + rest, x ∈ xs, the k_x constants and rest free of xs (nullopt: not linear so)
std::optional<std::pair<std::map<std::string, double>, Cost>> linear(const Cost& c, const std::set<std::string>& xs) {
    bool any = false;
    for (const auto& v : cost::vars(c)) any = any || xs.contains(v);
    if (!any) return std::make_pair(std::map<std::string, double>{}, c);
    switch (c->kind) {
        case cost::Node::Kind::var: return std::make_pair(std::map<std::string, double>{{c->name, 1.0}}, cost::num(0));
        case cost::Node::Kind::add:
        case cost::Node::Kind::max: {
            auto a = linear(c->kids[0], xs), b = linear(c->kids[1], xs);
            if (!a || !b) return std::nullopt;
            auto k = a->first;
            for (const auto& [x, v] : b->first) k[x] = c->kind == cost::Node::Kind::add ? k[x] + v : std::max(k[x], v);
            // max(Σ a·x + r, Σ b·x + q) ≤ Σ max(a, b)·x + max(r, q) (all non-negative)
            return std::make_pair(k, c->kind == cost::Node::Kind::add ? cost::add(a->second, b->second) : cost::max(a->second, b->second));
        }
        case cost::Node::Kind::pos: {
            auto a = linear(c->kids[0], xs);
            if (!a) return std::nullopt;
            return std::make_pair(a->first, cost::pos(a->second));
        }
        case cost::Node::Kind::mul: {
            if (c->kids[0]->kind != cost::Node::Kind::num) return std::nullopt;
            auto a = linear(c->kids[1], xs);
            if (!a) return std::nullopt;
            for (auto& [x, v] : a->first) v *= c->kids[0]->value;
            return std::make_pair(a->first, cost::mul(c->kids[0], a->second));
        }
        default: return std::nullopt;
    }
}

/// k + max(a, b) as max(k + a, k + b): each alternative's own recursive calls apart
Cost distribute(const Cost& c) {
    if (c->kind == cost::Node::Kind::add) {
        const Cost a = distribute(c->kids[0]), b = distribute(c->kids[1]);
        if (b->kind == cost::Node::Kind::max) return cost::max(distribute(cost::add(a, b->kids[0])), distribute(cost::add(a, b->kids[1])));
        if (a->kind == cost::Node::Kind::max) return cost::max(distribute(cost::add(a->kids[0], b)), distribute(cost::add(a->kids[1], b)));
        return cost::add(a, b);
    }
    if (c->kind == cost::Node::Kind::max) return cost::max(distribute(c->kids[0]), distribute(c->kids[1]));
    if (c->kind == cost::Node::Kind::pos) return cost::pos(distribute(c->kids[0]));
    return c;
}
Cost bits_of(const BigInt& v) { return cost::num(static_cast<double>(bitlen(v))); }

/// The coefficient of the variables `xs` in c, if c is additive in them (they occur under
/// sums, maxima and max(0, ·) only); -1 otherwise
int coefficient(const Cost& c, const std::set<std::string>& xs) {
    const auto vs = cost::vars(c);
    bool any = false;
    for (const auto& x : xs) any = any || vs.contains(x);
    if (!any) return 0;
    switch (c->kind) {
        case cost::Node::Kind::var: return xs.contains(c->name) ? 1 : 0;
        case cost::Node::Kind::add: {
            const int a = coefficient(c->kids[0], xs), b = coefficient(c->kids[1], xs);
            return a < 0 || b < 0 ? -1 : a + b;
        }
        case cost::Node::Kind::max: {
            const int a = coefficient(c->kids[0], xs), b = coefficient(c->kids[1], xs);
            return a < 0 || b < 0 ? -1 : std::max(a, b);
        }
        case cost::Node::Kind::pos: return coefficient(c->kids[0], xs);
        default: return -1;
    }
}

std::map<std::string, Cost> zero(const std::set<std::string>& xs) {
    std::map<std::string, Cost> z;
    for (const auto& x : xs) z[x] = cost::num(0);
    return z;
}

/// c ≤ max(x + g, k), g and k free of x (nullopt for g: x does not occur; for k: no such term);
/// nullopt if c is not of that form (x with a coefficient other than 1)
struct Affine {
    std::optional<Cost> g, k;
};
std::optional<Affine> affine(const Cost& c, const std::string& x) {
    if (!cost::vars(c).contains(x)) return Affine{std::nullopt, c};
    auto mx = [](const std::optional<Cost>& a, const std::optional<Cost>& b) -> std::optional<Cost> {
        if (!a) return b;
        if (!b) return a;
        return cost::max(*a, *b);
    };
    switch (c->kind) {
        case cost::Node::Kind::var: return Affine{cost::num(0), std::nullopt};
        case cost::Node::Kind::add: {
            const bool in0 = cost::vars(c->kids[0]).contains(x), in1 = cost::vars(c->kids[1]).contains(x);
            if (in0 && in1) return std::nullopt;
            const Cost other = in0 ? c->kids[1] : c->kids[0];
            auto a = affine(in0 ? c->kids[0] : c->kids[1], x);
            if (!a) return std::nullopt;
            Affine r;
            if (a->g) r.g = cost::add(*a->g, other);
            if (a->k) r.k = cost::add(*a->k, other);
            return r;
        }
        case cost::Node::Kind::max: {
            auto a = affine(c->kids[0], x), b = affine(c->kids[1], x);
            if (!a || !b) return std::nullopt;
            return Affine{mx(a->g, b->g), mx(a->k, b->k)};
        }
        case cost::Node::Kind::pos: {
            auto a = affine(c->kids[0], x);
            if (!a) return std::nullopt;
            return Affine{a->g, mx(a->k, cost::num(0))};
        }
        default: return std::nullopt;
    }
}

struct Summary {
    Cost blocks;  ///< in the parameters' placeholders π<i>v, π<i>b, π<i>s
    M result;
    Cost bits;    ///< of every value handled
    bool done = false;
};

class Analysis {
public:
    Analysis(const Program& p, const Machine& m) : p_(p), m_(m), sums_(p.funs.size()) {}
    std::vector<std::string> notes;
    bool tight = true;  ///< every bound found is Θ of the worst case for the measures (not just O)

    const Summary& summary(int f) {
        Summary& s = sums_[static_cast<std::size_t>(f)];
        if (s.done) return s;
        s.done = true;  // (no mutual recursion: a fixpoint calls only itself and earlier ones)
        s = compute(f);
        s.done = true;
        return s;
    }

private:
    const Program& p_;
    const Machine& m_;
    std::vector<Summary> sums_;

    static Cost pv(std::size_t i) { return cost::var("π" + std::to_string(i) + "v"); }
    static Cost pb(std::size_t i) { return cost::var("π" + std::to_string(i) + "b"); }
    static Cost ps(std::size_t i) { return cost::var("π" + std::to_string(i) + "s"); }
    static Cost ph(std::size_t i) { return cost::var("π" + std::to_string(i) + "h"); }

    struct Site {
        std::vector<const IExpr*> args;
        std::vector<M> measures;
        std::string ih;
    };
    struct Ctx {
        int self = -1;
        std::map<std::string, M> env;
        std::map<std::string, std::string> parent;  ///< a pattern variable ↦ the variable it was taken from
        std::map<std::string, int> matched;         ///< a variable ↦ the inductive it is matched as
        std::vector<Site> sites;
        Cost bits = cost::num(0);
        int ih = 0;
    };

    /// The parameters that are numbers (Peano, enumerations): matched so, under a successor, or passed
    /// on to such a parameter; their size and height are 0
    std::vector<bool> numeric(int f) {
        auto it = numeric_.find(f);
        if (it != numeric_.end()) return it->second;
        const Fun& fn = p_.funs[static_cast<std::size_t>(f)];
        std::vector<bool> out(fn.params.size(), false);
        numeric_[f] = out;  // (a recursive call: not known yet)
        std::function<void(const IExpr&)> scan = [&](const IExpr& e) {
            auto mark = [&](const IExpr& a) {
                if (a.k != IExpr::K::var) return;
                for (std::size_t i = 0; i < fn.params.size(); ++i)
                    if (fn.params[i] == a.name) out[i] = true;
            };
            if (e.k == IExpr::K::match) {
                const auto enc = p_.inds[static_cast<std::size_t>(e.ind)].enc;
                if (enc == Ind::Enc::peano || enc == Ind::Enc::enumeration) mark(e.args[0]);
                for (const auto& br : e.branches) scan(br.body);
            }
            if (e.k == IExpr::K::ctor && p_.inds[static_cast<std::size_t>(e.ind)].enc == Ind::Enc::peano)
                for (const auto& a : e.args) mark(a);
            if (e.k == IExpr::K::call && e.fun != f) {
                const auto g = numeric(e.fun);
                for (std::size_t j = 0; j < e.args.size() && j < g.size(); ++j)
                    if (g[j]) mark(e.args[j]);
            }
            for (const auto& a : e.args) scan(a);
        };
        scan(fn.body);
        numeric_[f] = out;
        return out;
    }
    std::map<int, std::vector<bool>> numeric_;

public:
    std::vector<bool> entry_numeric() { return numeric(0); }

private:
    /// The most recursive calls one activation makes (along one path of its matches)
    int calls_per_activation(const IExpr& e, int self) const {
        switch (e.k) {
            case IExpr::K::match: {
                int m = 0;
                for (const auto& br : e.branches) m = std::max(m, calls_per_activation(br.body, self));
                return m;
            }
            default: {
                int n = e.k == IExpr::K::call && e.fun == self ? 1 : 0;
                for (const auto& a : e.args) n += calls_per_activation(a, self);
                return n;
            }
        }
    }

    std::pair<M, Cost> go(const IExpr& e, Ctx& c) {
        auto note_bits = [&](const M& m) { c.bits = cost::max(c.bits, m.b); };
        switch (e.k) {
            case IExpr::K::var: return {c.env.at(e.name), cost::num(0)};
            case IExpr::K::num: return {{cost::num(e.value.to_double()), bits_of(e.value), cost::num(0)}, cost::num(0)};
            case IExpr::K::unit: return {{cost::num(1), cost::num(1), cost::num(0)}, cost::num(0)};
            case IExpr::K::let: {
                auto [m, k] = go(e.args[0], c);
                c.env[e.name] = m;
                auto [r, k2] = go(e.args[1], c);
                return {r, cost::add(k, k2)};
            }
            case IExpr::K::ctor: {
                Cost k = cost::num(0);
                std::vector<M> as;
                for (const auto& a : e.args) {
                    auto [m, kk] = go(a, c);
                    as.push_back(m);
                    k = cost::add(k, kk);
                }
                const Ind& I = p_.inds[static_cast<std::size_t>(e.ind)];
                M r;
                switch (I.enc) {
                    case Ind::Enc::peano:
                        r = e.ctor == 0 ? M{cost::num(0), cost::num(0), cost::num(0)}
                                        : M{cost::add(as[0].v, cost::num(1)), cost::add(as[0].b, cost::num(1)), cost::num(0)};
                        break;
                    case Ind::Enc::enumeration: r = {cost::num(e.ctor), bits_of(BigInt(e.ctor)), cost::num(0)}; break;
                    case Ind::Enc::proposition: r = {cost::num(1), cost::num(1), cost::num(0)}; break;
                    case Ind::Enc::general: {
                        // bitlen ⟨x, y⟩ ≤ bitlen x + 2·bitlen(bitlen x) + 1 + bitlen y
                        auto pair_bits = [](const Cost& bx, const Cost& by) {
                            return cost::add(cost::add(cost::add(bx, cost::mul(cost::num(2), cost::log2(bx))), cost::num(1)), by);
                        };
                        Cost bits = cost::num(0), v = cost::num(0);
                        for (std::size_t i = as.size(); i-- > 0;) {
                            bits = i + 1 == as.size() ? as[i].b : pair_bits(as[i].b, bits);
                            v = cost::max(v, as[i].v);
                        }
                        bits = pair_bits(bits_of(BigInt(e.ctor)), bits);
                        // the size: this constructor, those along the recursive positions, at least
                        // those of the structures held
                        const auto& C = I.ctors[static_cast<std::size_t>(e.ctor)];
                        std::vector<char> kinds;
                        for (char ch : C.args)
                            if (ch != 'e') kinds.push_back(ch);
                        Cost along = cost::num(1), held = cost::num(0), deeper = cost::num(0), held_h = cost::num(0);
                        for (std::size_t i = 0; i < as.size(); ++i) {
                            if (i < kinds.size() && kinds[i] == 'r') {
                                along = cost::add(along, as[i].s);
                                deeper = cost::max(deeper, as[i].h);
                            } else {
                                held = cost::max(held, as[i].s);
                                held_h = cost::max(held_h, as[i].h);
                            }
                        }
                        r = {v, bits, cost::max(along, held), cost::max(cost::add(cost::num(1), deeper), held_h)};
                        break;
                    }
                }
                note_bits(r);
                return {r, k};
            }
            case IExpr::K::call: {
                Cost k = cost::num(0);
                std::vector<M> as;
                for (const auto& a : e.args) {
                    auto [m, kk] = go(a, c);
                    as.push_back(m);
                    k = cost::add(k, kk);
                }
                if (e.fun == c.self) {
                    Site s;
                    for (const auto& a : e.args) s.args.push_back(&a);
                    s.measures = as;
                    s.ih = "@ih" + std::to_string(++c.ih);
                    c.sites.push_back(s);
                    return {{cost::var(s.ih + "v"), cost::var(s.ih + "b"), cost::var(s.ih + "s"), cost::var(s.ih + "h")}, k};
                }
                const Summary& g = summary(e.fun);
                std::map<std::string, Cost> by;
                for (std::size_t i = 0; i < as.size(); ++i) {
                    by["π" + std::to_string(i) + "v"] = as[i].v;
                    by["π" + std::to_string(i) + "b"] = as[i].b;
                    by["π" + std::to_string(i) + "s"] = as[i].s;
                    by["π" + std::to_string(i) + "h"] = as[i].h;
                }
                const M r = msubst(g.result, by);
                c.bits = cost::max(c.bits, cost::subst(g.bits, by));
                note_bits(r);
                return {r, cost::add(k, cost::subst(g.blocks, by))};
            }
            case IExpr::K::match: {
                const std::string& sv = e.args[0].name;
                const M ms = c.env.at(sv);
                c.matched[sv] = e.ind;
                std::optional<M> r;
                Cost k = cost::num(0);
                for (const auto& br : e.branches) {
                    for (const auto& v : br.vars) {
                        c.env[v] = ms;  // a part of the scrutinee: no larger
                        c.parent[v] = sv;
                    }
                    auto [m, kk] = go(br.body, c);
                    r = r ? mmax(*r, m) : m;
                    k = cost::max(k, kk);
                }
                return {r ? *r : M{cost::num(0), cost::num(0), cost::num(0)}, k};
            }
        }
        return {{cost::num(0), cost::num(0), cost::num(0)}, cost::num(0)};
    }

    bool below(const Ctx& c, std::string v, const std::string& root) const {
        // v is a proper part of root (taken from it by matches)
        while (true) {
            auto it = c.parent.find(v);
            if (it == c.parent.end()) return false;
            if (it->second == root) return true;
            v = it->second;
        }
    }

    /// c with its terms α·log₂(e), e mentioning one of xs, removed; α (their coefficients) added up
    static Cost strip_logs(const Cost& c, const std::set<std::string>& xs, Cost& alpha, const Cost& k = cost::num(1)) {
        if (c->kind == cost::Node::Kind::log2) {
            const auto vs = cost::vars(c);
            for (const auto& x : xs)
                if (vs.contains(x)) {
                    alpha = cost::add(alpha, k);
                    return cost::num(0);
                }
            return c;
        }
        if (c->kind == cost::Node::Kind::add) return cost::add(strip_logs(c->kids[0], xs, alpha, k), strip_logs(c->kids[1], xs, alpha, k));
        if (c->kind == cost::Node::Kind::max) return cost::max(strip_logs(c->kids[0], xs, alpha, k), strip_logs(c->kids[1], xs, alpha, k));
        if (c->kind == cost::Node::Kind::pos) return cost::pos(strip_logs(c->kids[0], xs, alpha, k));
        if (c->kind == cost::Node::Kind::mul && c->kids[0]->kind == cost::Node::Kind::num)
            return cost::mul(c->kids[0], strip_logs(c->kids[1], xs, alpha, cost::mul(k, c->kids[0])));
        return c;
    }
    /// The Master theorem's first case: x ≤ A + B·log₂(x + 1)  ⇒  x ≤ 2A + 4B·log₂(4B + 2) + 2
    /// (the bit lengths only: they bound the values the machine handles, not its steps)
    static Cost master(const Cost& A, const Cost& B) {
        return cost::add(cost::add(cost::mul(cost::num(2), A), cost::mul(cost::mul(cost::num(4), B), cost::log2(cost::add(cost::mul(cost::num(4), B), cost::num(2))))),
                         cost::num(2));
    }

    /// (base, step, the most induction hypotheses in one alternative), or nullopt if not additive
    std::optional<std::tuple<Cost, Cost, int>> split(const Cost& c0, const std::set<std::string>& ihs) {
        const Cost c = distribute(c0);
        const auto vs = cost::vars(c);
        int n = 0;
        for (const auto& x : ihs)
            if (vs.contains(x)) ++n;
        if (n == 0) return std::make_tuple(c, cost::num(0), 0);
        if (c->kind == cost::Node::Kind::max) {
            auto a = split(c->kids[0], ihs), b = split(c->kids[1], ihs);
            if (!a || !b) return std::nullopt;
            return std::make_tuple(cost::max(std::get<0>(*a), std::get<0>(*b)), cost::max(std::get<1>(*a), std::get<1>(*b)),
                                   std::max(std::get<2>(*a), std::get<2>(*b)));
        }
        for (const auto& x : ihs)
            if (vs.contains(x) && coefficient(c, {x}) != 1) return std::nullopt;
        return std::make_tuple(cost::num(0), cost::subst(c, zero(ihs)), n);
    }

    Summary compute(int f) {
        const Fun& fn = p_.funs[static_cast<std::size_t>(f)];
        Ctx c;
        c.self = fn.recursive ? f : -1;
        for (std::size_t i = 0; i < fn.params.size(); ++i) {
            const bool num = numeric(f)[i];
            c.env[fn.params[i]] = {pv(i), pb(i), num ? cost::num(0) : ps(i), num ? cost::num(0) : ph(i)};
            c.bits = cost::max(c.bits, pb(i));
        }
        auto [R, body] = go(fn.body, c);
        const Cost B = cost::num(static_cast<double>(m_.block_count[static_cast<std::size_t>(f)]));
        Summary s;
        if (!fn.recursive) {
            s.blocks = cost::add(B, body);
            s.result = R;
            s.bits = cost::max(c.bits, R.b);
            return s;
        }
        auto unbounded = [&](const std::string& why) {
            notes.push_back(fn.name + ": " + why + " -- no certified bound");
            s.blocks = cost::infinite();
            s.result = {cost::infinite(), cost::infinite(), cost::infinite(), cost::infinite()};
            s.bits = cost::infinite();
            return s;
        };
        // the decreasing parameter: every recursive call is on a proper part of it
        std::optional<std::size_t> dec;
        for (std::size_t i = 0; i < fn.params.size() && !dec; ++i) {
            bool all = true;
            for (const auto& site : c.sites)
                all = all && site.args[i]->k == IExpr::K::var && below(c, site.args[i]->name, fn.params[i]);
            if (all) dec = i;
        }
        if (!dec) return unbounded("no argument decreases structurally in every recursive call");
        const auto mi = c.matched.find(fn.params[*dec]);
        const bool peano = mi != c.matched.end() && p_.inds[static_cast<std::size_t>(mi->second)].enc == Ind::Enc::peano;
        // the recursive calls of one activation on disjoint parts (divide and conquer), or not:
        // several on the same part (subtract and conquer, a ≥ 2 calls: exponential)
        bool overlap = false;
        for (std::size_t a = 0; a < c.sites.size(); ++a)
            for (std::size_t b = a + 1; b < c.sites.size(); ++b) {
                const std::string& x = c.sites[a].args[*dec]->name;
                const std::string& y = c.sites[b].args[*dec]->name;
                if (x == y || below(c, x, y) || below(c, y, x)) overlap = true;
            }
        const int a = calls_per_activation(fn.body, f);
        if (overlap && (!peano || a < 2))
            return unbounded("two recursive calls on overlapping parts of " + fn.params[*dec] + " of a structure");
        const bool exponential = overlap;
        // the depth of the recursion: the size of the decreasing argument, + 1
        const Cost depth = cost::add(peano ? pv(*dec) : ps(*dec), cost::num(1));
        // the activations: the depth (a structural recursion visits each part once); with a calls
        // on the same part, Σ_{i ≤ n} a^i ≤ a/(a-1)·a^n (the Master theorem, subtract and conquer)
        const double la = std::log2(static_cast<double>(std::max(a, 2)));
        const Cost an = cost::exp2(cost::mul(cost::num(la), peano ? pv(*dec) : ps(*dec)));
        const Cost N = exponential ? cost::mul(cost::num(static_cast<double>(a) / (a - 1)), an) : depth;
        std::set<std::string> ihs;
        for (const auto& site : c.sites)
            for (const char* m : {"v", "b", "s", "h"}) ihs.insert(site.ih + m);
        // the other arguments along the recursion: x_{k+1} ≤ max(x_k + g, k) ⇒ x ≤ max(x0, k) + depth·g
        std::map<std::string, Cost> Y;
        std::set<std::string> fixed;
        std::vector<std::pair<std::string, Affine>> growing;
        for (std::size_t j = 0; j < fn.params.size(); ++j) {
            for (const char* m : {"v", "b", "s", "h"}) {
                const std::string x = "π" + std::to_string(j) + m;
                if (j == *dec) {
                    fixed.insert(x);
                    continue;
                }
                Affine all;
                bool grows = false;
                for (const auto& site : c.sites) {
                    const M& ms = site.measures[j];
                    const Cost comp0 = *m == 'v' ? ms.v : *m == 'b' ? ms.b : *m == 's' ? ms.s : ms.h;
                    Cost alpha = cost::num(0);
                    const Cost comp = *m == 'b' ? strip_logs(comp0, {x}, alpha) : comp0;
                    if (coefficient(alpha, ihs) != 0) return unbounded("an argument depends on a recursive call's result");
                    for (const auto& v : cost::vars(comp))
                        if (ihs.contains(v)) return unbounded("an argument depends on a recursive call's result");
                    auto af = affine(comp, x);
                    if (!af) return unbounded("the argument " + fn.params[j] + " grows more than additively");
                    if (cost::show(alpha) != "0") af->g = af->g ? cost::add(*af->g, cost::mul(alpha, cost::log2(cost::var(x)))) : alpha;
                    // x itself again (g = 0, no k): it does not change
                    if (!(af->g && cost::show(*af->g) == "0" && !af->k)) grows = true;
                    auto mx = [](const std::optional<Cost>& p, const std::optional<Cost>& q) -> std::optional<Cost> {
                        if (!p) return q;
                        if (!q) return p;
                        return cost::max(*p, *q);
                    };
                    all.g = mx(all.g, af->g);
                    all.k = mx(all.k, af->k);
                }
                if (!grows) fixed.insert(x);
                else growing.emplace_back(x, all);
            }
        }
        if (exponential && !growing.empty()) return unbounded("an exponential recursion with a growing argument");
        for (const auto& [x, af] : growing) {
            for (const auto* part : {&af.g, &af.k})
                if (*part)
                    for (const auto& v : cost::vars(**part))
                        if (!fixed.contains(v) && v != x) return unbounded("the growth of an argument depends on another growing argument");
            const Cost start = af.k ? cost::max(cost::var(x), *af.k) : cost::var(x);
            Cost g = af.g ? *af.g : cost::num(0);
            if (cost::vars(g).contains(x)) {
                // α·log₂(x) per level (bit lengths): the Master theorem's first case
                Cost alpha = cost::num(0);
                g = strip_logs(g, {x}, alpha);
                Y[x] = master(cost::add(cost::add(start, cost::mul(depth, g)), cost::mul(depth, alpha)), cost::mul(alpha, depth));
            } else {
                Y[x] = cost::add(start, cost::mul(depth, g));
            }
        }
        // the result: a base case, plus a step per level (per activation, with several calls); with
        // a calls on the same part, x_n ≤ a·x_{n-1} + step: x ≤ a^n·(base + step)
        auto solve = [&](const Cost& r0, const std::set<std::string>& own, bool logs) -> std::optional<Cost> {
            Cost alpha = cost::num(0);
            const Cost r = logs ? strip_logs(r0, own, alpha) : r0;
            auto sp = split(r, own);
            if (!sp) return std::nullopt;
            auto [base, step, n] = *sp;
            for (const auto& v : cost::vars(step))
                if (ihs.contains(v)) return std::nullopt;
            for (const auto& v : cost::vars(alpha))
                if (ihs.contains(v)) return std::nullopt;
            if (exponential && n <= 1 && cost::show(alpha) == "0") return cost::add(base, cost::mul(depth, step));  // (one call's result per alternative: linear)
            if (exponential) {
                if (n == 0) return base;
                if (cost::show(alpha) == "0") return cost::mul(an, cost::add(base, step));
                // (bit lengths only, which need no tightness) bitlen x ≤ x: each call's result counts
                // 1 + α times, x_n ≤ a(1+α)·x_{n-1} + step + aα
                if (alpha->kind != cost::Node::Kind::num) return std::nullopt;
                const double base2 = a * (1 + alpha->value);
                const Cost grow = cost::exp2(cost::mul(cost::num(std::log2(base2)), peano ? pv(*dec) : ps(*dec)));
                return cost::mul(grow, cost::add(cost::add(base, step), cost::num(a * alpha->value)));
            }
            if (alpha->kind == cost::Node::Kind::num && alpha->value == 0)
                return n <= 1 ? cost::add(base, cost::mul(depth, step)) : cost::mul(depth, cost::add(base, step));
            // the bit lengths: the Master theorem's first case (Akra-Bazzi, the parts disjoint): linear
            // in the activations.  Unrolled, S ≤ N·K + α·N·log₂(S + 1), K = base + step + α;
            // then S ≤ 2·N·K + 4·α·N·log₂(4·α·N + 2) + 2 (tests/test_christine_spec.cpp checks it)
            const Cost K = cost::add(cost::add(base, step), alpha);
            return master(cost::mul(depth, K), cost::mul(alpha, depth));
        };
        std::set<std::string> ihv, ihb, ihs_, ihh;
        for (const auto& site : c.sites) {
            ihv.insert(site.ih + "v");
            ihb.insert(site.ih + "b");
            ihs_.insert(site.ih + "s");
            ihh.insert(site.ih + "h");
        }
        // the value first; a size may depend on a recursive result's value, the bits on both
        auto Sv = solve(R.v, ihv, false);
        std::optional<Cost> Ss, Sh, Sb;
        if (Sv) {
            std::map<std::string, Cost> by_v;
            for (const auto& x : ihv) by_v[x] = *Sv;
            Ss = solve(cost::subst(R.s, by_v), ihs_, false);
            if (Ss) {
                for (const auto& x : ihs_) by_v[x] = *Ss;
                Sh = solve(cost::subst(R.h, by_v), ihh, false);
                if (Sh) {
                    for (const auto& x : ihh) by_v[x] = *Sh;
                    Sb = solve(cost::subst(R.b, by_v), ihb, true);
                }
            }
        }
        if (!Sv || !Ss || !Sh || !Sb) return unbounded("its result grows more than additively along the recursion");
        M S{cost::subst(*Sv, Y), cost::subst(*Sb, Y), cost::subst(*Ss, Y), cost::subst(*Sh, Y)};
        std::map<std::string, Cost> by = Y;
        for (const auto& site : c.sites) {
            by[site.ih + "v"] = S.v;
            by[site.ih + "b"] = S.b;
            by[site.ih + "s"] = S.s;
            by[site.ih + "h"] = S.h;
        }
        s.result = S;
        // the blocks: each activation's own, at most those of the largest (the top one): the sum
        // over the levels has the order of depth × the largest for a polynomial cost (Θ); with an
        // exponential recursion, Σ a^(n-i)·F(i) is Θ(a^n) when F does not grow with n
        const Cost per = cost::add(B, cost::subst(body, by));
        if (exponential) {
            const auto vs = cost::vars(per);
            if (vs.contains("π" + std::to_string(*dec) + "v")) {
                tight = false;
                notes.push_back(fn.name + ": exponential, its own cost growing with " + fn.params[*dec] + ": an upper bound (not Θ)");
            }
        }
        s.blocks = cost::mul(N, per);
        if (!exponential && !peano && c.sites.size() >= 2) {
            // divide and conquer over a structure (Akra-Bazzi): an activation's cost linear in its calls'
            // results, each result affine in its part's size: Σ over the activations of a part's size is
            // Σ over the levels (at most height + 1) of at most the size, so ≤ (size + 1)·(height + 1)
            // -- size·log size for balanced parts, size² for a comb: Θ either way
            std::set<std::string> ihall;
            for (const auto& site : c.sites)
                for (const char* m : {"v", "b", "s", "h"}) ihall.insert(site.ih + m);
            auto lin = linear(body, ihall);
            const std::string sx = "π" + std::to_string(*dec) + "s", hx = "π" + std::to_string(*dec) + "h";
            if (lin) {
                Cost own = cost::add(B, cost::subst(lin->second, Y));
                Cost levels = cost::num(0);
                bool ok = true;
                for (const auto& [y, k] : lin->first) {
                    // the measure y of a call's result, at a part: affine in the part's size and height
                    const char m = y.back();
                    const Cost Sy = m == 'v' ? S.v : m == 'b' ? S.b : m == 's' ? S.s : S.h;
                    auto ly = linear(Sy, {sx, hx});
                    if (!ly) {
                        ok = false;
                        break;
                    }
                    for (const auto& v : cost::vars(ly->second))
                        if (v == sx || v == hx) ok = false;
                    // Σ_parts (α + β·size + γ·height) ≤ N·α + (β + γ)·(size + 1)·(height + 1)
                    const double bg = (ly->first.count(sx) ? ly->first.at(sx) : 0) + (ly->first.count(hx) ? ly->first.at(hx) : 0);
                    own = cost::add(own, cost::mul(cost::num(k), ly->second));
                    levels = cost::add(levels, cost::num(k * bg));
                }
                if (ok) {
                    const Cost area = cost::mul(cost::add(ps(*dec), cost::num(1)), cost::add(ph(*dec), cost::num(1)));
                    s.blocks = cost::add(cost::mul(N, own), cost::mul(levels, area));
                }
            }
        }
        s.bits = cost::max(cost::subst(c.bits, by), S.b);
        return s;
    }
};

}  // namespace

Certificate certify(const Program& p, const Machine& m) {
    Certificate c;
    if (p.proposition) {
        c.blocks = cost::num(static_cast<double>(m.block_count[0]));
        c.tight = true;
        c.bits = cost::num(1);
        c.result = cost::num(1);
        return c;
    }
    Analysis a(p, m);
    const Summary& s = a.summary(0);
    const std::vector<bool> numbers = a.entry_numeric();
    std::map<std::string, Cost> by;
    for (std::size_t i = 0; i < p.funs[0].params.size(); ++i) {
        by["π" + std::to_string(i) + "v"] = cost::var("@" + std::to_string(i));
        by["π" + std::to_string(i) + "b"] = cost::log2(cost::var("@" + std::to_string(i)));
        // (the arguments are numbers, or structures coded as numbers: no more constructors than bits)
        const bool num = numbers[i];
        by["π" + std::to_string(i) + "s"] = num ? cost::num(0) : cost::log2(cost::var("@" + std::to_string(i)));
        by["π" + std::to_string(i) + "h"] = num ? cost::num(0) : cost::log2(cost::var("@" + std::to_string(i)));
    }
    c.blocks = cost::subst(s.blocks, by);
    // the program counters pushed on the stack are values too
    c.bits = cost::max(cost::subst(s.bits, by), cost::num(static_cast<double>(bitlen(BigInt(static_cast<long long>(m.blocks.size()))))));
    c.result = cost::subst(s.result.v, by);
    c.notes = a.notes;
    c.tight = a.tight && cost::finite(c.blocks);
    return c;
}

std::optional<Certificate> certify_by_enumeration(const Program& p, const Machine& m, const std::vector<std::pair<long long, long long>>& box,
                                                  std::size_t limit) {
    std::size_t points = 1;
    for (const auto& [lo, hi] : box) {
        if (hi < lo) return std::nullopt;
        points *= static_cast<std::size_t>(hi - lo + 1);
        if (points > limit) return std::nullopt;
    }
    BlockMachine bm(m);
    std::size_t worst = 0, bits = 0;
    BigInt result(0);
    std::vector<long long> at;
    for (const auto& [lo, hi] : box) at.push_back(lo);
    while (true) {
        // each argument as the boundary maps it (a natural; a bin, a z: mdf::christine_value)
        std::vector<BigInt> args;
        for (std::size_t i = 0; i < at.size(); ++i) {
            const int ind = i < p.param_inds.size() ? p.param_inds[i] : -1;
            const std::string type = ind >= 0 ? short_name(p.inds[static_cast<std::size_t>(ind)].name) : std::string();
            args.push_back(code_of(p, mdf::christine_value(mdf::Number(at[i]), type)));
        }
        auto [v, n, b] = bm.run_measured(args);
        worst = std::max(worst, n);
        bits = std::max(bits, b);
        if (v > result) result = v;
        std::size_t i = 0;
        for (; i < at.size(); ++i) {
            if (at[i] < box[i].second) {
                ++at[i];
                break;
            }
            at[i] = box[i].first;
        }
        if (i == at.size()) break;
    }
    Certificate c;
    c.blocks = cost::num(static_cast<double>(worst));
    c.bits = cost::num(static_cast<double>(bits));
    c.result = cost::num(result.to_double());
    c.notes.push_back("certified by running the machine (COtt) on each of the " + std::to_string(points) + " inputs of the contract: at most " +
                      std::to_string(worst) + " blocks");
    c.tight = true;  // (exact: the worst case itself)
    return c;
}

// ================================================================ While

namespace {

Expr num_x(long long v) {
    Expr e;
    e.kind = Expr::Kind::number;
    e.value = mdf::Rational(BigInt(v));
    return e;
}
Expr num_x(const BigInt& v) {
    Expr e;
    e.kind = Expr::Kind::number;
    e.value = mdf::Rational(v);
    return e;
}
Target tgt(const std::string& n) {
    Target t;
    t.name = n;
    t.path = {n};
    return t;
}
Expr rd(const std::string& n) {
    Expr e;
    e.kind = Expr::Kind::target;
    e.target = tgt(n);
    return e;
}
Expr bin(char op, Expr a, Expr b) {
    Expr e;
    e.kind = Expr::Kind::binary;
    e.op = op;
    e.kids = {std::move(a), std::move(b)};
    return e;
}
Expr fn(const std::string& f, Expr a, Expr b) {
    Expr e;
    e.kind = Expr::Kind::apply;
    e.target = tgt(f);
    e.kids = {std::move(a), std::move(b)};
    return e;
}
Cond cmp(const std::string& op, Expr a, Expr b) {
    Cond c;
    c.kind = Cond::Kind::compare;
    c.op = op;
    c.sides = {std::move(a), std::move(b)};
    return c;
}
Cond conj(Cond a, Cond b) {
    Cond c;
    c.kind = Cond::Kind::conjunction;
    c.kids = {std::move(a), std::move(b)};
    return c;
}
Statement assign(const std::string& x, Expr v) {
    Statement s;
    s.kind = Statement::Kind::assign;
    s.target = tgt(x);
    s.value = std::move(v);
    return s;
}
Statement ite(Cond c, std::vector<Statement> t, std::vector<Statement> f) {
    Statement s;
    s.kind = Statement::Kind::ite;
    s.cond = std::move(c);
    s.body = std::move(t);
    s.otherwise = std::move(f);
    return s;
}
Statement loop(Cond c, std::vector<Statement> body, const Cost& bound, std::vector<Expr> args, const std::string& why) {
    Statement s;
    s.kind = Statement::Kind::loop;
    s.cond = std::move(c);
    s.body = std::move(body);
    s.bound = bound;
    s.bound_args = std::move(args);
    s.bound_reason = why;
    return s;
}

struct Writer {
    const Machine& m;
    const std::string prefix;
    Cost inner;                    ///< the bound of the pairing's loops
    std::vector<Expr> bound_args;
    std::set<std::string> locals;

    std::string r(const std::string& reg) {
        std::string s = prefix;
        for (char c : reg) s += (std::isalnum(static_cast<unsigned char>(c)) || c == '_') ? c : '_';
        locals.insert(s);
        return s;
    }

    /// dst := ⟨a, b⟩ (b read before dst is written): [K zeros][1][L: K bits][a: L bits][b]
    void pair(std::vector<Statement>& out, const std::string& dst, const Expr& a, const Expr& b) {
        const std::string p = r("tp"), L = r("tl"), q = r("tq"), K = r("tk");
        const char* why = "the bit length of a value (Christine: certified)";
        out.push_back(assign(p, num_x(1)));
        out.push_back(assign(L, num_x(0)));
        out.push_back(loop(cmp("<=", rd(p), a), {assign(p, bin('*', rd(p), num_x(2))), assign(L, bin('+', rd(L), num_x(1)))}, inner, bound_args, why));
        out.push_back(assign(q, num_x(1)));
        out.push_back(assign(K, num_x(0)));
        out.push_back(loop(cmp("<=", rd(q), rd(L)), {assign(q, bin('*', rd(q), num_x(2))), assign(K, bin('+', rd(K), num_x(1)))}, inner, bound_args, why));
        out.push_back(assign(dst, bin('+', rd(q), bin('*', bin('*', num_x(2), rd(q)), bin('+', rd(L), bin('*', rd(q), bin('+', a, bin('*', rd(p), b))))))));
    }
    /// (d1, d2) := the components of v (v read before d1, d2 are written)
    void unpair(std::vector<Statement>& out, const std::string& d1, const std::string& d2, const std::string& v) {
        const std::string q = r("tq"), w = r("tw"), L = r("tl"), p = r("tp"), i = r("ti");
        const char* why = "the bit length of a value (Christine: certified)";
        out.push_back(assign(q, num_x(1)));
        out.push_back(loop(conj(cmp(">", rd(v), num_x(0)), cmp("==", fn("mod", fn("idiv", rd(v), rd(q)), num_x(2)), num_x(0))),
                           {assign(q, bin('*', rd(q), num_x(2)))}, inner, bound_args, why));
        out.push_back(assign(w, fn("idiv", rd(v), bin('*', num_x(2), rd(q)))));
        out.push_back(assign(L, fn("mod", rd(w), rd(q))));
        out.push_back(assign(w, fn("idiv", rd(w), rd(q))));
        out.push_back(assign(p, num_x(1)));
        out.push_back(assign(i, num_x(0)));
        out.push_back(loop(cmp("<", rd(i), rd(L)), {assign(p, bin('*', rd(p), num_x(2))), assign(i, bin('+', rd(i), num_x(1)))}, inner, bound_args, why));
        out.push_back(assign(d1, fn("mod", rd(w), rd(p))));
        out.push_back(assign(d2, fn("idiv", rd(w), rd(p))));
    }

    std::vector<Statement> block(const Block& b) {
        std::vector<Statement> out;
        for (const auto& i : b.code) switch (i.k) {
                case Instr::K::set_num: out.push_back(assign(r(i.dst), num_x(i.num))); break;
                case Instr::K::copy: out.push_back(assign(r(i.dst), rd(r(i.a)))); break;
                case Instr::K::inc: out.push_back(assign(r(i.dst), bin('+', rd(r(i.a)), num_x(1)))); break;
                case Instr::K::dec: out.push_back(assign(r(i.dst), bin('-', rd(r(i.a)), num_x(1)))); break;
                case Instr::K::pair: pair(out, r(i.dst), rd(r(i.a)), rd(r(i.b))); break;
                case Instr::K::unpair: {
                    // (into temporaries when the code is read: dst2 may be the code itself)
                    const std::string x = r("tx");
                    unpair(out, x, r(i.dst2), r(i.a));
                    out.push_back(assign(r(i.dst), rd(x)));
                    break;
                }
            }
        const std::string pc = r("pc"), sp = r("sp");
        switch (b.term) {
            case Block::Term::jump: out.push_back(assign(pc, num_x(b.next))); break;
            case Block::Term::halt: out.push_back(assign(pc, num_x(0))); break;
            case Block::Term::branch:
                out.push_back(ite(cmp("==", rd(r(b.test)), num_x(b.with)), {assign(pc, num_x(b.next))}, {assign(pc, num_x(b.other))}));
                break;
            case Block::Term::call: {
                std::vector<std::string> vals;
                for (const auto& a : b.args) vals.push_back(r(a));
                for (const auto& reg : b.saved) pair(out, sp, rd(r(reg)), rd(sp));
                pair(out, sp, num_x(b.next), rd(sp));
                const auto& ps = m.params[static_cast<std::size_t>(b.callee)];
                for (std::size_t k = 0; k < ps.size(); ++k) out.push_back(assign(r(ps[k]), rd(vals[k])));
                out.push_back(assign(pc, num_x(m.entry[static_cast<std::size_t>(b.callee)])));
                break;
            }
            case Block::Term::ret: {
                out.push_back(assign(r("rv"), rd(r(b.value))));
                // back to the caller: its continuation, then its registers (by the continuation's function)
                std::vector<Statement> back;
                unpair(back, pc, sp, sp);
                // the registers to restore depend on the continuation: one branch per call site
                std::vector<Statement> restore;
                for (auto it = m.blocks.rbegin(); it != m.blocks.rend(); ++it) {
                    if (it->term != Block::Term::call || it->saved.empty()) continue;
                    std::vector<Statement> rs;
                    for (std::size_t j = it->saved.size(); j-- > 0;) {
                        const std::string x = r("tx");
                        unpair(rs, x, sp, sp);
                        rs.push_back(assign(r(it->saved[j]), rd(x)));
                    }
                    restore = {ite(cmp("==", rd(pc), num_x(it->next)), rs, restore)};
                }
                back.insert(back.end(), restore.begin(), restore.end());
                out.push_back(ite(cmp("==", rd(sp), num_x(0)), {assign(pc, num_x(0))}, back));
                break;
            }
        }
        return out;
    }

    /// if (pc <= mid) … else …: a binary dispatch on the block number
    std::vector<Statement> dispatch(int lo, int hi) {
        if (lo == hi) return block(m.blocks[static_cast<std::size_t>(lo - 1)]);
        const int mid = (lo + hi) / 2;
        return {ite(cmp("<=", rd(r("pc")), num_x(mid)), dispatch(lo, mid), dispatch(mid + 1, hi))};
    }
};

}  // namespace

Compiled to_while(const Program& p, const Machine& m, const Certificate& cert, const std::string& prefix,
                  const std::vector<Expr>& args, const Target& result) {
    Compiled out;
    // the bounds, in the call's arguments as written (the caller's expressions: the code never
    // writes the caller's variables), each taken as ⌊max(0, x)⌋ ≤ max(0, x)
    std::map<std::string, Cost> pos_args;
    for (std::size_t i = 0; i < args.size(); ++i) pos_args["@" + std::to_string(i)] = cost::pos(cost::var("@" + std::to_string(i)));
    const Cost blocks = cost::subst(cert.blocks, pos_args);
    Writer w{m, prefix, cost::subst(cost::add(cert.bits, cost::num(1)), pos_args), {}, {}};
    // the arguments, kept for the bounds (never written by the machine)
    for (std::size_t i = 0; i < args.size(); ++i) {
        // a natural number: ⌊max(0, x)⌋
        const std::string a = w.r("a" + std::to_string(i));
        Expr clamp;
        clamp.kind = Expr::Kind::apply;
        clamp.target = tgt("floor");
        clamp.kids = {fn("max", args[i], num_x(0))};
        out.code.push_back(assign(a, clamp));
        w.bound_args.push_back(args[i]);
    }
    if (p.proposition) {
        Statement s;
        s.kind = Statement::Kind::assign;
        s.target = result;
        s.value = num_x(1);
        out.code.push_back(s);
    } else {
        for (const auto& reg : m.registers) out.code.push_back(assign(w.r(reg), num_x(0)));
        for (std::size_t i = 0; i < m.params[0].size(); ++i) out.code.push_back(assign(w.r(m.params[0][i]), rd(w.r("a" + std::to_string(i)))));
        out.code.push_back(assign(w.r("pc"), num_x(m.entry[0])));
        out.code.push_back(loop(cmp("!=", rd(w.r("pc")), num_x(0)), w.dispatch(1, static_cast<int>(m.blocks.size())), blocks,
                                w.bound_args, "the blocks the Christine function runs (certified by its structural recursion)"));
        Statement s;
        s.kind = Statement::Kind::assign;
        s.target = result;
        s.value = rd(w.r("rv"));
        out.code.push_back(s);
    }
    out.locals.assign(w.locals.begin(), w.locals.end());
    // the private function, for the IDE
    FunctionDecl f;
    f.name = p.entry_name;
    for (std::size_t i = 0; i < args.size(); ++i) f.params.push_back(Parameter{prefix + "a" + std::to_string(i), onto::NativeType::INTEGER, std::nullopt});
    f.result_type = onto::NativeType::INTEGER;
    f.body = std::vector<Statement>(out.code.begin() + static_cast<long>(args.size()), out.code.end());
    if (!f.body.empty() && f.body.back().kind == Statement::Kind::assign && f.body.back().target && f.body.back().target->name == result.name) {
        Statement r;
        r.kind = Statement::Kind::ret;
        r.value = f.body.back().value;
        f.body.back() = r;
    }
    out.text = "private " + spec::gen::print(f, 0);
    out.decl = std::make_shared<const FunctionDecl>(f);
    return out;
}

}  // namespace spec::chr

// ================================================================ in a specification

namespace spec::chr {

namespace {

bool language_function(const std::string& n) {
    if (n == "old" || n == "new") return true;
    for (const mdf::Fn f : mdf::all_fns())
        if (n == mdf::fn_name(f)) return true;
    return false;
}

bool has_call(const Expr& e) {
    if (e.kind == Expr::Kind::apply && !e.ext && !language_function(e.target.name)) return true;
    for (const auto& k : e.kids)
        if (has_call(k)) return true;
    return false;
}
bool has_call(const Cond& c) {
    for (const auto& e : c.sides)
        if (has_call(e)) return true;
    for (const auto& k : c.kids)
        if (has_call(k)) return true;
    return false;
}
bool has_call(const std::vector<Statement>& b) {
    for (const auto& s : b) {
        if (has_call(s.value) || has_call(s.cond) || has_call(s.body) || has_call(s.otherwise)) return true;
        if (s.invocation) {
            for (const auto& a : s.invocation->args)
                if (has_call(a)) return true;
            for (const auto& [n, a] : s.invocation->named)
                if (has_call(a)) return true;
        }
    }
    return false;
}

struct Modules {
    std::vector<christine::Compiled> compiled;  ///< in order (the prelude alone if none)
    std::vector<std::string> types;
};

class Lower {
public:
    Lower(Specification& s) : s_(s) {}

    std::vector<PrivateFunction> run() {
        compile_modules();
        expose_types();
        resolve_data(s_);
        for (auto& svc : s_.services) {
            svc_ = &svc;
            for (auto& f : svc.functions) {
                where_ = svc.name + "." + f.name;
                fn_ = &f;
                f.body = statements(f.body);
            }
            for (const auto& l : new_locals_[svc.name]) {
                svc.locals.emplace_back(l, onto::NativeType::INTEGER);
                svc.exact_locals.insert(l);
            }
        }
        s_.christine.clear();
        std::vector<PrivateFunction> out;
        for (auto& [k, pf] : functions_) out.push_back(pf);
        return out;
    }

private:
    Specification& s_;
    Service* svc_ = nullptr;
    const FunctionDecl* fn_ = nullptr;
    std::string where_;
    Modules mods_;
    std::map<std::string, std::set<std::string>> new_locals_;
    std::map<std::pair<std::string, std::string>, PrivateFunction> functions_;  ///< (service, name)
    int calls_ = 0;
    std::vector<std::string>* record_ = nullptr;  ///< the results of the calls compiled (a loop's condition)
    std::vector<std::string>* reuse_ = nullptr;   ///< the results to compile the calls into, in order
    std::size_t reuse_i_ = 0;

    [[noreturn]] void error(std::size_t at, const std::string& what) const {
        int line = 1, col = 1;
        if (s_.source) {
            const auto pos = s_.source->at(at);
            throw ParseError(pos.line, pos.column, what, at, pos.file);
        }
        throw ParseError(line, col, what, at);
    }

    /// The inductive types of the modules (the prelude's included) that are data -- not numbers
    /// (Peano), not enumerations, not propositions --, as data types of the services' While:
    /// Type.Ctor(fields), passed to and returned by the Christine functions (their codes there)
    void expose_types() {
        std::set<std::string> have;
        for (const auto& t : s_.types) have.insert(t.name);
        for (const auto& c : mods_.compiled)
            for (const auto& [full, ind] : c.env.env.map()) {
                if (!ind || ind->constrs.empty() || is_prop_name(ind->name)) continue;
                const std::string name = short_name(full);
                if (have.contains(name)) continue;
                TypeDecl t;
                t.name = name;
                t.christine = full;
                std::size_t nonempty = 0, recursive = 0;
                for (const auto& ctor : ind->constrs) {
                    TypeDecl::Ctor k;
                    k.name = short_name(ctor.name);
                    T ty = ctor.type;
                    for (std::size_t i = 0; i < ind->params.size() && christine::is(ty, NK::Pi); ++i) ty = ty->b;
                    std::vector<std::pair<std::string, std::string>> named;  // (a record: its arguments' names and types)
                    std::size_t arg = 0;
                    for (; christine::is(ty, NK::Pi); ty = ty->b, ++arg) {
                        if (!christine::is(ty->a, NK::Universe))
                            named.emplace_back(arg < ctor.arg_names.size() ? ctor.arg_names[arg] : std::string(), christine::pretty(ty->a));
                        const T h = head_of(ty->a);
                        const bool rec = (christine::is(h, NK::Var) && christine::names_match(h->name, ind->name)) ||
                                         (christine::is(h, NK::Inductive) && christine::names_match(h->ind->name, ind->name));
                        if (rec) ++recursive;
                        // (a type or a proof: not a field)
                        if (christine::is(ty->a, NK::Universe)) continue;
                        k.payload.push_back(christine::pretty(ty->a));
                    }
                    if (!k.payload.empty()) ++nonempty;
                    // one constructor, every argument named: a record (a concept of the module's ontology)
                    if (ind->constrs.size() == 1 && !named.empty() && ind->params.empty() &&
                        std::all_of(named.begin(), named.end(), [](const auto& f) { return !f.first.empty() && f.first[0] != '_'; })) {
                        Record r;
                        r.module = full.rfind('.') == std::string::npos ? c.module : full.substr(0, full.rfind('.'));
                        r.ctor = k.name;
                        r.fields = named;
                        records_[name] = r;
                    }
                    t.ctors.push_back(k);
                }
                const bool peano = t.ctors.size() == 2 && nonempty == 1 && recursive == 1 &&
                                   (t.ctors[0].payload.size() + t.ctors[1].payload.size()) == 1;
                if (nonempty == 0 || peano) continue;  // (an enumeration, a Peano number: numbers)
                have.insert(name);
                s_.types.push_back(std::move(t));
            }
        records_ontologies();
    }

    /// A record of a module (one constructor, its arguments named): a concept of an ontology named
    /// after the module, its fields the arguments -- nat INTEGER, bool BOOLEAN, a record CONCEPT,
    /// list LIST, anything else an opaque STRING.  An ontology of that name written in the
    /// specification is kept as written.
    struct Record {
        std::string module, ctor;
        std::vector<std::pair<std::string, std::string>> fields;  ///< (name, Christine type)
    };
    std::map<std::string, Record> records_;  ///< type name ↦ record
    void records_ontologies() {
        std::map<std::string, std::string> concepts;  // module ↦ its concepts (barbara syntax)
        std::function<std::string(const std::string&)> field_type = [&](const std::string& t) -> std::string {
            if (t == "nat" || t == "Coq.nat") return "INTEGER";
            if (t == "bool" || t == "Coq.bool") return "BOOLEAN";
            if (records_.contains(short_name(t))) return "CONCEPT \"" + short_name(t) + "\"";
            if (t.rfind("list ", 0) == 0 || t.rfind("Coq.list ", 0) == 0) {
                const std::string inner = field_type(t.substr(t.find(' ') + 1));
                return inner.rfind("LIST", 0) == 0 ? "STRING" : "LIST " + inner;
            }
            return "STRING";
        };
        for (const auto& [name, r] : records_) {
            if (r.module.empty() || r.module == "Coq") continue;
            std::string c = "  concept \"" + name + "\" {";
            for (const auto& [f, t] : r.fields) c += " \"" + f + "\": " + field_type(t);
            concepts[r.module] += c + " }\n";
        }
        for (const auto& [m, c] : concepts) {
            if (std::any_of(s_.ontologies.begin(), s_.ontologies.end(), [&](const OntologyDecl& o) { return o.name == m; })) continue;
            OntologyDecl o;
            o.name = m;
            o.text = "\"" + m + "\" {\n" + c + "}";
            o.written = o.text;
            o.from_christine = true;
            s_.ontologies.push_back(o);
        }
    }
    /// the concept of a record variable of the service (a record of a Christine module), if any
    const Record* record_of(const std::string& var, std::string* concept_name = nullptr) const {
        if (!svc_) return nullptr;
        for (const auto& [n, c] : svc_->records)
            if (n == var)
                if (auto it = records_.find(c); it != records_.end()) {
                    if (concept_name) *concept_name = c;
                    return &it->second;
                }
        return nullptr;
    }
    /// a record variable passed to a Christine function: the value Type.ctor(r.f1, …, r.fn)
    Expr record_value(const Expr& e, int line) const {
        std::string c;
        if (e.kind != Expr::Kind::target || e.target.path.size() > 1) return e;
        const Record* r = record_of(e.target.name, &c);
        if (!r) return e;
        Expr v;
        v.kind = Expr::Kind::apply;
        v.ext = mdf::data::construct(c + "." + r->ctor, r->fields.size());
        v.target.name = v.ext->name;
        v.target.path = {v.ext->name};
        v.line = line;
        for (const auto& [f, t] : r->fields) {
            if (records_.contains(short_name(t)))
                error(0, where_ + ", line " + std::to_string(line) + ": the field " + f + " of " + e.target.name +
                             " is a record (" + short_name(t) + "): a nested record is not passed to Christine from a service");
            Expr x;
            x.kind = Expr::Kind::target;
            x.target.name = e.target.name;
            x.target.field = f;
            x.target.path = {e.target.name, f};
            x.line = line;
            v.kids.push_back(x);
        }
        return v;
    }

    void compile_modules() {
        // each module may import those before it (by its name): they are written where the loader looks
        const auto dir = std::filesystem::temp_directory_path() / ("formallogic-christine-" + std::to_string(::getpid()));
        christine::Paths paths = christine::Paths::standard();
        if (!s_.christine.empty()) {
            std::filesystem::create_directories(dir);
            paths.dirs.insert(paths.dirs.begin(), dir.string());
        }
        std::string base;
        if (s_.source && !s_.source->root.file.empty()) base = std::filesystem::path(s_.source->root.file).parent_path().string();
        auto compile_one = [&](const std::string& text, std::size_t at) {
            std::string printed;
            christine::Compiled c;
            std::string crash;
            christine::with_big_stack([&] {
                try {
                    c = christine::compile_module(text, printed, paths);
                } catch (const std::exception& e) {
                    crash = e.what();
                }
            });
            if (!crash.empty()) error(at, "the Christine module crashed the checker: " + crash);
            if (!c.ok) {
                // at the declaration named in the error ({:tactic_error, "t", …}), if any
                std::size_t where = at;
                const auto q1 = c.error.find('"');
                if (q1 != std::string::npos) {
                    const auto q2 = c.error.find('"', q1 + 1);
                    std::string name = c.error.substr(q1 + 1, q2 - q1 - 1);
                    name = name.substr(name.rfind('.') == std::string::npos ? 0 : name.rfind('.') + 1);
                    const std::regex decl("\\b(Definition|Fixpoint|Theorem|Lemma|Corollary|Fact|Remark|Inductive|Axiom)\\s+" + name + "\\b");
                    std::smatch mt;
                    if (!name.empty() && std::regex_search(text, mt, decl)) where = at + static_cast<std::size_t>(mt.position(0));
                }
                error(where, "the Christine module does not check (nothing is run): " + c.error);
            }
            if (!c.module.empty()) {
                std::string file = c.module;
                std::replace(file.begin(), file.end(), '.', '/');
                const auto path = dir / (file + ".christine");
                std::filesystem::create_directories(path.parent_path());
                std::ofstream(path) << text;
            }
            mods_.compiled.push_back(std::move(c));
        };
        for (auto& m : s_.christine) {
            if (!m.file.empty()) {
                std::filesystem::path p = m.file;
                if (p.is_relative() && !base.empty()) p = std::filesystem::path(base) / p;
                std::ifstream in(p);
                if (!in) error(m.begin, "cannot read the Christine module " + m.file);
                std::stringstream ss;
                ss << in.rdbuf();
                m.text = ss.str();
            }
            compile_one(m.text, m.begin);
        }
        if (mods_.compiled.empty()) compile_one("Module Prelude.\n", 0);
    }

    std::vector<Statement> statements(const std::vector<Statement>& in) {
        std::vector<Statement> out;
        for (const auto& s0 : in) {
            Statement s = s0;
            std::vector<Statement> before;
            std::vector<Statement> after;
            switch (s.kind) {
                case Statement::Kind::assign:
                    s.value = expr(record_value(s.value, s.line), before, s.line);
                    if (std::string c; s.target && s.target->path.size() <= 1 && record_of(s.target->name, &c)) {
                        // r := (a record value): into a local of the record's type, then field by field
                        const Record* r = record_of(s.target->name);
                        const std::string tmp = "_rec" + std::to_string(++calls_);
                        svc_->locals.emplace_back(tmp, onto::NativeType::STRING);
                        svc_->local_datatypes[tmp] = c;
                        const std::string var = s.target->name;
                        s.target = Target{tmp, std::nullopt, {tmp}};
                        for (std::size_t i = 0; i < r->fields.size(); ++i) {
                            Statement a;
                            a.kind = Statement::Kind::assign;
                            a.line = s.line;
                            a.target = Target{var, r->fields[i].first, {var, r->fields[i].first}};
                            Expr from;
                            from.kind = Expr::Kind::target;
                            from.target = Target{tmp, std::nullopt, {tmp}};
                            Expr v;
                            v.kind = Expr::Kind::apply;
                            v.ext = mdf::data::project(i);
                            v.target.name = v.ext->name;
                            v.target.path = {v.ext->name};
                            v.kids = {from};
                            v.line = s.line;
                            a.value = v;
                            after.push_back(a);
                        }
                    }
                    break;
                case Statement::Kind::ret: s.value = expr(s.value, before, s.line); break;
                case Statement::Kind::invoke:
                    for (auto& a : s.invocation->args) a = expr(a, before, s.line);
                    for (auto& [n, a] : s.invocation->named) a = expr(a, before, s.line);
                    break;
                case Statement::Kind::ite:
                    s.cond = cond(s.cond, before, s.line);
                    s.body = statements(s.body);
                    s.otherwise = statements(s.otherwise);
                    break;
                case Statement::Kind::loop: {
                    std::vector<Statement> again;
                    std::vector<std::string> results;
                    record_ = &results;
                    s.cond = cond(s.cond, before, s.line);
                    record_ = nullptr;
                    s.body = statements(s.body);
                    // the condition's calls, again at the end of each iteration, into the same results
                    reuse_ = &results;
                    reuse_i_ = 0;
                    (void)cond(s0.cond, again, s.line);
                    reuse_ = nullptr;
                    s.body.insert(s.body.end(), again.begin(), again.end());
                    break;
                }
                case Statement::Kind::atomic: s.body = statements(s.body); break;
                case Statement::Kind::skip: break;
            }
            out.insert(out.end(), before.begin(), before.end());
            out.push_back(std::move(s));
            out.insert(out.end(), after.begin(), after.end());
        }
        return out;
    }

    Cond cond(Cond c, std::vector<Statement>& before, int line) {
        for (auto& e : c.sides) e = expr(e, before, line);
        for (auto& k : c.kids) k = cond(k, before, line);
        return c;
    }

    /// The integers an argument ranges over, from the function's contract (its `requires`)
    std::optional<std::pair<long long, long long>> range(const Expr& e) const {
        auto as_ll = [](const mdf::Rational& r, bool up) -> std::optional<long long> {
            const BigInt b = up ? r.ceil() : r.floor();
            return b.to_ll();
        };
        switch (e.kind) {
            case Expr::Kind::number: {
                auto lo = as_ll(e.value, false);
                if (!lo || !e.value.is_integer()) return std::nullopt;
                return std::make_pair(*lo, *lo);
            }
            case Expr::Kind::target: {
                if (!fn_ || e.target.field) return std::nullopt;
                for (const auto& c : fn_->contract)
                    if (c.kind == ContractItem::Kind::requires_ && c.name == e.target.name) {
                        if (!c.range.lo().finite() || !c.range.hi().finite()) return std::nullopt;
                        auto lo = as_ll(c.range.lo().value, true), hi = as_ll(c.range.hi().value, false);
                        if (!lo || !hi) return std::nullopt;
                        return std::make_pair(*lo, *hi);
                    }
                return std::nullopt;
            }
            case Expr::Kind::neg: {
                auto r = range(e.kids[0]);
                if (!r) return std::nullopt;
                return std::make_pair(-r->second, -r->first);
            }
            case Expr::Kind::binary: {
                auto a = range(e.kids[0]), b = range(e.kids[1]);
                if (!a || !b) return std::nullopt;
                if (e.op == '+') return std::make_pair(a->first + b->first, a->second + b->second);
                if (e.op == '-') return std::make_pair(a->first - b->second, a->second - b->first);
                if (e.op == '*') {
                    const long long p[] = {a->first * b->first, a->first * b->second, a->second * b->first, a->second * b->second};
                    return std::make_pair(*std::min_element(p, p + 4), *std::max_element(p, p + 4));
                }
                return std::nullopt;
            }
            default: return std::nullopt;
        }
    }

    Expr expr(Expr e, std::vector<Statement>& before, int line) {
        for (auto& k : e.kids) k = expr(k, before, line);
        if (e.kind != Expr::Kind::apply || language_function(e.target.name)) return e;
        if (e.ext) return e;  // (a construction, a projection, a test of a structured value; a call already compiled)
        // a Christine call: its code before the statement, its result in a private local; a record
        // variable of the service passed as the value of its record type
        for (auto& k : e.kids) k = record_value(k, line);
        const std::string name = e.target.name;
        std::optional<Program> prog;
        const christine::Compiled* in = nullptr;
        std::string why;
        for (auto it = mods_.compiled.rbegin(); it != mods_.compiled.rend() && !prog; ++it) {
            try {
                std::optional<Program> p;
                std::string crash;
                christine::with_big_stack([&] {
                    try {
                        // M.f for f of the module M itself (defined there unqualified)
                        const std::string own = !it->module.empty() && name.rfind(it->module + ".", 0) == 0 ? name.substr(it->module.size() + 1) : name;
                        p = extract(it->env, own, e.kids.size());
                        p->entry_name = name;
                    } catch (const std::invalid_argument& x) {
                        crash = x.what();
                    }
                });
                if (p) {
                    prog = std::move(p);
                    in = &*it;
                } else if (why.empty()) why = crash;
            } catch (const std::exception& x) {
                if (why.empty()) why = x.what();
            }
        }
        if (!prog) {
            const std::string at = where_ + ", line " + std::to_string(line);
            if (why.rfind("unknown Christine name", 0) == 0)
                throw std::invalid_argument(at + ": unknown function " + name + " (not of the language, nor of a Christine module)");
            throw std::invalid_argument(at + ": " + name + " cannot be compiled from Christine: " + why);
        }
        const Machine m = compile(*prog);
        Certificate cert = certify(*prog, m);
        if (!cost::finite(cert.blocks)) {
            // no polynomial bound: the worst case over the arguments' ranges (the contract), if finite
            std::vector<std::pair<long long, long long>> box;
            bool finite = true;
            for (std::size_t i = 0; i < e.kids.size(); ++i) {
                auto r = range(e.kids[i]);
                const int ind = i < prog->param_inds.size() ? prog->param_inds[i] : -1;
                const std::string type = ind >= 0 ? short_name(prog->inds[static_cast<std::size_t>(ind)].name) : std::string();
                if (!r || type == "float") {  // (a float's values are not enumerated)
                    finite = false;
                    break;
                }
                // a z keeps its sign; a natural or a bin is floor(max(0, x))
                box.emplace_back(type == "z" ? r->first : std::max(0LL, r->first), type == "z" ? r->second : std::max(0LL, r->second));
            }
            if (finite)
                if (auto c2 = certify_by_enumeration(*prog, m, box)) {
                    for (const auto& n : cert.notes) c2->notes.insert(c2->notes.begin(), n);
                    cert = *c2;
                }
        }
        // the verified function, applied in one step of the LTS: its machine (COtt) runs to the end
        // (memoized); the step costs the blocks it ran, certified by `cert.blocks`
        auto& ext = externs_[name];
        if (!ext) {
            struct Run {
                Machine m;
                std::unique_ptr<BlockMachine> bm;
                bool proposition = false;
                std::mutex mu;
                std::map<std::vector<BigInt>, std::pair<BigInt, std::size_t>> memo;
            };
            auto run = std::make_shared<Run>();
            run->m = m;
            run->bm = std::make_unique<BlockMachine>(run->m);
            run->proposition = prog->proposition;
            auto program = std::make_shared<const Program>(*prog);
            auto go = [run, program](const std::vector<mdf::Number>& xs) -> std::pair<BigInt, std::size_t> {
                if (run->proposition) return {BigInt(1), 0};
                std::vector<BigInt> args;
                // a natural number: floor(max(0, x)); a structured value (Type.Ctor(…)): its code; a
                // number where Data.Bin's bin, Data.Z's z or Data.Float's float is expected: that
                // value (mdf::christine_value: the default mappings, as the generated C++ makes them)
                for (std::size_t i = 0; i < xs.size(); ++i) {
                    const int ind = i < program->param_inds.size() ? program->param_inds[i] : -1;
                    const std::string type = ind >= 0 ? short_name(program->inds[static_cast<std::size_t>(ind)].name) : std::string();
                    args.push_back(code_of(*program, mdf::christine_value(xs[i], type)));
                }
                std::lock_guard<std::mutex> g(run->mu);
                if (auto it = run->memo.find(args); it != run->memo.end()) return it->second;
                return run->memo[args] = run->bm->run(args);
            };
            auto x = std::make_shared<mdf::Extern>();
            x->name = name;
            x->arity = e.kids.size();
            x->natural = prog->result_ind < 0 || prog->inds[static_cast<std::size_t>(prog->result_ind)].enc != Ind::Enc::general;
            x->apply = [go, program](const std::vector<mdf::Number>& xs) {
                try {
                    // a bin, z or float result: a number (mdf::number_value)
                    return mdf::number_value(value_of(*program, program->result_ind, go(xs).first));
                } catch (const std::exception& e) {
                    return mdf::Safe{mdf::Number(0), 0, e.what()};
                }
            };
            x->cost = [go](const std::vector<mdf::Number>& xs) -> std::size_t {
                try {
                    return go(xs).second;
                } catch (const std::exception&) {
                    return 0;
                }
            };
            ext = x;
        }
        // what the IDE shows and the generated code runs: the private function (once per service and name)
        Target result;
        result.name = "result";
        result.path = {result.name};
        auto& pf = functions_[{svc_->name, name}];
        if (pf.name.empty()) {
            pf.service = svc_->name;
            pf.name = name;
            const auto [full, ty] = [&]() -> std::pair<std::string, std::string> {
                const auto& env = in->env;
                const std::string own = !in->module.empty() && name.rfind(in->module + ".", 0) == 0 ? name.substr(in->module.size() + 1) : name;
                if (const T* t = env.global_ctx.get(own)) return {own, christine::to_string(*t)};
                for (const auto& [k, v] : env.global_ctx.map())
                    if (k.size() > own.size() && k.compare(k.size() - own.size() - 1, std::string::npos, "." + own) == 0)
                        return {k, christine::to_string(v)};
                return {name, "?"};
            }();
            pf.type = ty;
            pf.ir = prog->to_string();
            // the private function: its code with generic register names
            std::vector<Expr> params;
            for (std::size_t i = 0; i < e.kids.size(); ++i) {
                Expr x;
                x.kind = Expr::Kind::target;
                x.target.name = "a" + std::to_string(i);
                x.target.path = {x.target.name};
                params.push_back(x);
            }
            const Compiled code = to_while(*prog, m, cert, "", params, result);
            pf.code = code.text;
            pf.structured = structured_while(*prog, name);
            pf.cpp = structured_cpp(*prog, "@ENTRY@");
            pf.decl = code.decl;
            pf.locals = code.locals;
            pf.blocks = cert.blocks;
            pf.cost = cost::show(cert.blocks);
            pf.big_o = cert.tight ? cost::theta(cert.blocks) : cost::big_o(cert.blocks);
            pf.theorem = prog->proposition;
            for (int ind : prog->param_inds) pf.param_types.push_back(ind >= 0 ? short_name(prog->inds[static_cast<std::size_t>(ind)].name) : "");
            pf.result_type = prog->result_ind >= 0 ? short_name(prog->inds[static_cast<std::size_t>(prog->result_ind)].name) : "";
            pf.notes = cert.notes;
            for (const auto& n : prog->notes) pf.notes.push_back(n);
        }
        // x := M.f(args): one step, which costs the blocks certified (in the arguments as written,
        // each taken as floor(max(0, x)) <= max(0, x))
        const std::string tmp = "chr" + std::to_string(++calls_) + "_result";
        Target t;
        t.name = reuse_ && reuse_i_ < reuse_->size() ? (*reuse_)[reuse_i_++] : tmp;
        t.path = {t.name};
        if (record_) record_->push_back(t.name);
        new_locals_[svc_->name].insert(t.name);
        Expr call = e;
        call.ext = ext;
        Statement st;
        st.kind = Statement::Kind::assign;
        st.target = t;
        st.value = call;
        st.line = line;
        std::map<std::string, Cost> pos_args;
        for (std::size_t i = 0; i < e.kids.size(); ++i) pos_args["@" + std::to_string(i)] = cost::pos(cost::var("@" + std::to_string(i)));
        st.bound = cost::subst(cert.blocks, pos_args);
        st.bound_args = e.kids;
        st.bound_reason = "the blocks " + name + " runs (certified by its structural recursion)";
        before.push_back(st);
        if (std::find(pf.called_from.begin(), pf.called_from.end(), where_) == pf.called_from.end()) pf.called_from.push_back(where_);
        Expr r;
        r.kind = Expr::Kind::target;
        r.target = t;
        r.line = e.line;
        return r;
    }

    std::map<std::string, std::shared_ptr<const mdf::Extern>> externs_;
};

}  // namespace

bool uses_christine(const Specification& s) {
    if (!s.christine.empty()) return true;
    for (const auto& svc : s.services)
        for (const auto& f : svc.functions)
            if (has_call(f.body)) return true;
    return false;
}

std::vector<PrivateFunction> lower(Specification& s) {
    Lower l(s);
    return l.run();
}

}  // namespace spec::chr
