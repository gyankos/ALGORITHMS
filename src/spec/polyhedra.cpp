// formallogic -- convex polyhedra by Fourier-Motzkin elimination, exactly.
// GNU GPL v3 or later (see COPYING).
#include "spec/polyhedra.hpp"

#include <algorithm>
#include <functional>
#include <stdexcept>

namespace spec::poly {

namespace {

const Q zero{};
Q abs_(const Q& q) { return q.sign() < 0 ? -q : q; }

Linear scale(const Linear& l, const Q& k) {
    Linear out;
    for (const auto& [x, a] : l.coef)
        if (a.sign() != 0) out.coef[x] = a * k;
    out.constant = l.constant * k;
    return out;
}
Linear plus(const Linear& a, const Linear& b) {
    Linear out = a;
    for (const auto& [x, v] : b.coef) {
        out.coef[x] = out.coef[x] + v;
        if (out.coef[x].sign() == 0) out.coef.erase(x);
    }
    out.constant = a.constant + b.constant;
    return out;
}

/// The canonical form: the first coefficient ±1 (positive multiples of a constraint are the same
/// constraint).  A constraint without variables is left as it is.
Constraint canonical(Constraint c) {
    if (c.e.coef.empty()) return c;
    const Q k = abs_(c.e.coef.begin()->second);
    if (k == Q(mdf::BigInt(1))) return c;
    const Q inv = Q(mdf::BigInt(1)) / k;
    for (auto& [x, a] : c.e.coef) a = a * inv;
    c.e.constant = c.e.constant * inv;
    return c;
}

bool trivially_false(const Constraint& c) {
    return c.e.coef.empty() && (c.e.constant.sign() > 0 || (c.strict && c.e.constant.sign() == 0));
}

/// Canonical constraints, sorted by their linear part, only the tightest of each linear part (e + k
/// ≤ 0 with k larger is stronger, strict stronger on ties), constraints without variables decided:
/// false if one is false (the set is empty), else dropped.
bool tighten(std::vector<Constraint>& cs) {
    for (auto& c : cs) c = canonical(std::move(c));
    std::sort(cs.begin(), cs.end(), [](const Constraint& a, const Constraint& b) {
        if (a.e.coef != b.e.coef) return a.e.coef < b.e.coef;
        if (a.e.constant != b.e.constant) return a.e.constant > b.e.constant;
        return a.strict && !b.strict;
    });
    std::size_t out = 0;
    for (std::size_t i = 0; i < cs.size(); ++i) {
        if (cs[i].e.coef.empty()) {
            if (trivially_false(cs[i])) return false;
            continue;
        }
        if (out > 0 && cs[out - 1].e.coef == cs[i].e.coef) continue;  // a looser one of the same linear part
        if (out != i) cs[out] = std::move(cs[i]);
        ++out;
    }
    cs.resize(out);
    return true;
}

/// Eliminate x: every pair of a lower and an upper bound on x combined.
std::vector<Constraint> eliminate(std::vector<Constraint> cs, const std::string& x) {
    std::vector<Constraint> pos, neg, out;
    for (auto& c : cs) {
        auto it = c.e.coef.find(x);
        if (it == c.e.coef.end() || it->second.sign() == 0) out.push_back(std::move(c));
        else (it->second.sign() > 0 ? pos : neg).push_back(std::move(c));
    }
    out.reserve(out.size() + pos.size() * neg.size());
    for (const auto& p : pos)
        for (const auto& n : neg) {
            const Q ap = p.e.coef.at(x), an = abs_(n.e.coef.at(x));
            Constraint c{plus(scale(p.e, Q(mdf::BigInt(1)) / ap), scale(n.e, Q(mdf::BigInt(1)) / an)), p.strict || n.strict};
            c.e.coef.erase(x);
            out.push_back(std::move(c));
        }
    return out;
}

bool empty_cs(std::vector<Constraint> cs) {
    if (!tighten(cs)) return true;
    for (;;) {
        // the variable with the fewest lower × upper pairs first (the set grows the least)
        std::map<std::string, std::pair<std::size_t, std::size_t>> count;
        for (const auto& c : cs)
            for (const auto& [x, a] : c.e.coef) (a.sign() > 0 ? count[x].first : count[x].second)++;
        if (count.empty()) return false;  // no variables left, none false (tighten decided them)
        auto best = count.begin();
        for (auto it = count.begin(); it != count.end(); ++it)
            if (it->second.first * it->second.second < best->second.first * best->second.second) best = it;
        cs = eliminate(std::move(cs), best->first);
        if (!tighten(cs)) return true;
    }
}

Constraint negate(const Constraint& c) {  // ¬(e ≤ 0) = -e < 0;  ¬(e < 0) = -e ≤ 0
    return Constraint{scale(c.e, Q(mdf::BigInt(-1))), !c.strict};
}

std::size_t mix(std::size_t seed, std::size_t v) noexcept {
    return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}

}  // namespace

std::string Linear::to_string() const {
    std::string s;
    for (const auto& [x, a] : coef) {
        if (a.sign() == 0) continue;
        const bool neg = a.sign() < 0;
        const Q m = abs_(a);
        s += s.empty() ? (neg ? "-" : "") : (neg ? " - " : " + ");
        if (!(m == Q(mdf::BigInt(1)))) s += m.to_string() + "*";
        s += x;
    }
    if (constant.sign() != 0 || s.empty()) {
        if (s.empty()) s = constant.to_string();
        else s += (constant.sign() < 0 ? " - " : " + ") + abs_(constant).to_string();
    }
    return s;
}

std::string Constraint::to_string() const { return e.to_string() + (strict ? " < 0" : " <= 0"); }

std::size_t Linear::hash() const noexcept {
    std::size_t h = constant.hash();
    for (const auto& [x, a] : coef) h = mix(mix(h, std::hash<std::string>{}(x)), a.hash());
    return h;
}

std::size_t Constraint::hash() const noexcept { return mix(e.hash(), strict ? 1 : 2); }

std::size_t Polyhedron::hash() const noexcept {
    std::size_t h = bottom_ ? 0x7f4a7c15 : 0x9e3779b9;
    for (const auto& c : cs_) h = mix(h, c.hash());
    return h;
}

Polyhedron Polyhedron::bottom() {
    Polyhedron p;
    p.bottom_ = true;
    return p;
}

Polyhedron::Polyhedron(std::vector<Constraint> cs) : cs_(std::move(cs)) { normalise(); }

void Polyhedron::normalise() {
    if (bottom_ || !tighten(cs_) || empty_cs(cs_)) {
        bottom_ = true;
        cs_.clear();
        return;
    }
    // drop the redundant constraints (implied by the others)
    for (std::size_t i = 0; i < cs_.size();) {
        std::vector<Constraint> others;
        others.reserve(cs_.size());
        for (std::size_t j = 0; j < cs_.size(); ++j)
            if (j != i) others.push_back(cs_[j]);
        others.push_back(negate(cs_[i]));
        if (empty_cs(std::move(others))) cs_.erase(cs_.begin() + static_cast<long>(i));
        else ++i;
    }
}

bool Polyhedron::empty() const { return bottom_; }

Polyhedron Polyhedron::meet(const Polyhedron& o) const {
    if (bottom_ || o.bottom_) return bottom();
    std::vector<Constraint> cs = cs_;
    cs.insert(cs.end(), o.cs_.begin(), o.cs_.end());
    return Polyhedron(std::move(cs));
}

Polyhedron Polyhedron::forget(const std::set<std::string>& vars) const {
    if (bottom_) return bottom();
    std::vector<Constraint> cs = cs_;
    for (const auto& x : vars) cs = eliminate(std::move(cs), x);
    return Polyhedron(std::move(cs));
}

bool Polyhedron::includes(const Polyhedron& o) const {
    if (o.bottom_) return true;
    if (bottom_) return false;
    for (const auto& c : cs_) {
        std::vector<Constraint> t = o.cs_;
        t.push_back(negate(c));
        if (!empty_cs(std::move(t))) return false;
    }
    return true;
}

std::set<std::string> Polyhedron::vars() const {
    std::set<std::string> v;
    for (const auto& c : cs_)
        for (const auto& [x, a] : c.e.coef) v.insert(x);
    return v;
}

std::optional<std::map<std::string, Q>> Polyhedron::point() const {
    if (bottom_) return std::nullopt;
    const auto vs = vars();
    const std::vector<std::string> order(vs.begin(), vs.end());
    // stages[k]: the constraints after eliminating order[0 … k-1]
    std::vector<std::vector<Constraint>> stages{cs_};
    for (const auto& x : order) stages.push_back(eliminate(stages.back(), x));
    // assign order[n-1] … order[0], each within the bounds the stage gives it once the later ones
    // are fixed (always possible on rationals: Fourier-Motzkin); preferring integers, by a small
    // search over a few candidates per variable (the first rational assignment is the fallback)
    std::map<std::string, Q> val, first;
    std::size_t budget = 4000;
    bool have_first = false;
    std::function<bool(std::size_t)> assign = [&](std::size_t k) -> bool {
        if (k == 0) return true;
        const auto& x = order[k - 1];
        std::optional<Q> lo, hi;
        bool lo_strict = false, hi_strict = false;
        for (const auto& c : stages[k - 1]) {
            Q a, rest = c.e.constant;
            bool mentions = false;
            for (const auto& [y, b] : c.e.coef) {
                if (y == x) {
                    a = b;
                    mentions = true;
                } else {
                    rest = rest + b * val.at(y);
                }
            }
            if (!mentions) continue;
            const Q bound = -rest / a;  // a·x + rest ≤ 0
            if (a.sign() > 0) {
                if (!hi || bound < *hi || (bound == *hi && c.strict)) {
                    hi = bound;
                    hi_strict = c.strict;
                }
            } else if (!lo || bound > *lo || (bound == *lo && c.strict)) {
                lo = bound;
                lo_strict = c.strict;
            }
        }
        auto fits = [&](const Q& q) {
            return (!lo || (lo_strict ? q > *lo : q >= *lo)) && (!hi || (hi_strict ? q < *hi : q <= *hi));
        };
        const Q one(mdf::BigInt(1)), two(mdf::BigInt(2));
        std::vector<Q> cands;
        auto add = [&](const Q& q) {
            if (fits(q) && std::find(cands.begin(), cands.end(), q) == cands.end()) cands.push_back(q);
        };
        if (!lo && !hi) {
            add(Q());
            add(one);
            add(-one);
        } else {
            const Q base = lo ? (lo->is_integer() ? *lo : Q(lo->floor())) : Q(hi->ceil());
            for (int d = -2; d <= 3; ++d) add(base + Q(mdf::BigInt(d)));
            if (lo) add(Q(lo->floor() + mdf::BigInt(1)));
            if (hi) add(Q(hi->ceil() - mdf::BigInt(1)));
            if (lo && hi) add((*lo + *hi) / two);
            if (lo && !hi) add(*lo + one);
            if (hi && !lo) add(*hi - one);
            if (cands.empty() && lo && hi) cands.push_back((*lo + *hi) / two);
            if (cands.empty() && lo) cands.push_back(lo_strict ? *lo + one : *lo);
            if (cands.empty() && hi) cands.push_back(hi_strict ? *hi - one : *hi);
        }
        std::stable_sort(cands.begin(), cands.end(), [](const Q& a, const Q& b) { return a.is_integer() && !b.is_integer(); });
        for (const auto& v : cands) {
            if (budget == 0) break;
            --budget;
            val[x] = v;
            if (assign(k - 1)) {
                bool all_int = true;
                for (const auto& [y, q] : val) all_int = all_int && q.is_integer();
                if (all_int) return true;
                if (!have_first) {
                    first = val;
                    have_first = true;
                }
            }
        }
        val.erase(x);
        return false;
    };
    if (assign(order.size())) return val;
    // no integer point found within the budget: the first (rational) one -- the first descent always
    // completes, as every value within the bounds of a stage extends to a point (Fourier-Motzkin)
    return first;
}

std::string Polyhedron::key() const {
    if (bottom_) return "⊥";
    std::string s;
    for (const auto& c : cs_) s += (s.empty() ? "" : " ∧ ") + c.to_string();
    return s.empty() ? "⊤" : s;
}

std::string Polyhedron::to_string() const { return key(); }

std::optional<Linear> linear(const Expr& e) {
    switch (e.kind) {
        case Expr::Kind::number: return Linear{{}, e.value};
        case Expr::Kind::target: return Linear{{{e.target.to_string(), Q(mdf::BigInt(1))}}, Q()};
        case Expr::Kind::neg: {
            auto a = linear(e.kids[0]);
            if (!a) return std::nullopt;
            return scale(*a, Q(mdf::BigInt(-1)));
        }
        case Expr::Kind::binary: {
            auto a = linear(e.kids[0]), b = linear(e.kids[1]);
            if (!a || !b) return std::nullopt;
            switch (e.op) {
                case '+': return plus(*a, *b);
                case '-': return plus(*a, scale(*b, Q(mdf::BigInt(-1))));
                case '*':
                    if (a->coef.empty()) return scale(*b, a->constant);
                    if (b->coef.empty()) return scale(*a, b->constant);
                    return std::nullopt;
                default:
                    if (b->coef.empty() && b->constant.sign() != 0) return scale(*a, Q(mdf::BigInt(1)) / b->constant);
                    return std::nullopt;
            }
        }
        case Expr::Kind::apply: return std::nullopt;
    }
    return std::nullopt;
}

namespace {
using Pieces = std::vector<Polyhedron>;
Pieces product(const Pieces& a, const Pieces& b) {
    Pieces out;
    for (const auto& x : a)
        for (const auto& y : b) {
            auto m = x.meet(y);
            if (!m.empty()) out.push_back(m);
        }
    return out;
}
Pieces one(Constraint c) {
    Polyhedron p({std::move(c)});
    return p.empty() ? Pieces{} : Pieces{p};
}
}  // namespace

std::optional<std::vector<Polyhedron>> pieces(const Cond& c, bool positive) {
    switch (c.kind) {
        case Cond::Kind::tt: return positive ? Pieces{Polyhedron::top()} : Pieces{};
        case Cond::Kind::ff: return positive ? Pieces{} : Pieces{Polyhedron::top()};
        case Cond::Kind::negation: return pieces(c.kids[0], !positive);
        case Cond::Kind::conjunction:
        case Cond::Kind::disjunction: {
            const bool meet = (c.kind == Cond::Kind::conjunction) == positive;
            Pieces acc = meet ? Pieces{Polyhedron::top()} : Pieces{};
            for (const auto& k : c.kids) {
                auto p = pieces(k, positive);
                if (!p) return std::nullopt;
                if (meet) acc = product(acc, *p);
                else acc.insert(acc.end(), p->begin(), p->end());
            }
            return acc;
        }
        case Cond::Kind::compare: {
            auto a = linear(c.sides[0]), b = linear(c.sides[1]);
            if (!a || !b) return std::nullopt;
            const Linear d = plus(*a, scale(*b, Q(mdf::BigInt(-1))));  // a - b
            const Linear md = scale(d, Q(mdf::BigInt(-1)));
            std::string op = c.op;
            if (!positive) {
                static const std::map<std::string, std::string> flip = {{"<", ">="}, {"<=", ">"}, {"==", "!="},
                                                                        {"!=", "=="}, {">=", "<"}, {">", "<="}};
                op = flip.at(op);
            }
            if (op == "<") return one({d, true});
            if (op == "<=") return one({d, false});
            if (op == ">") return one({md, true});
            if (op == ">=") return one({md, false});
            if (op == "==") return product(one({d, false}), one({md, false}));
            Pieces out = one({d, true});  // !=
            auto o = one({md, true});
            out.insert(out.end(), o.begin(), o.end());
            return out;
        }
        case Cond::Kind::member: {
            auto e = linear(c.sides[0]);
            if (!e) return std::nullopt;
            const Linear me = scale(*e, Q(mdf::BigInt(-1)));
            const auto& lo = c.range.lo();
            const auto& hi = c.range.hi();
            if (c.range.is_empty()) return positive ? Pieces{} : Pieces{Polyhedron::top()};
            // lo ≤ e  is  lo - e ≤ 0;  e ≤ hi  is  e - hi ≤ 0
            std::optional<Constraint> l, h;
            if (lo.finite()) l = Constraint{plus(me, Linear{{}, lo.value}), lo.open};
            if (hi.finite()) h = Constraint{plus(*e, Linear{{}, -hi.value}), hi.open};
            if (positive) {
                Pieces acc{Polyhedron::top()};
                if (l) acc = product(acc, one(*l));
                if (h) acc = product(acc, one(*h));
                return acc;
            }
            Pieces out;
            if (l) {
                auto p = one(negate(*l));
                out.insert(out.end(), p.begin(), p.end());
            }
            if (h) {
                auto p = one(negate(*h));
                out.insert(out.end(), p.begin(), p.end());
            }
            return out;
        }
    }
    return std::nullopt;
}

// (projected and met, then normalised once)
Polyhedron post(const Polyhedron& p, const std::set<std::string>& writes, const Polyhedron& c) {
    if (p.empty() || c.empty()) return Polyhedron::bottom();
    std::vector<Constraint> cs = p.constraints();
    for (const auto& x : writes) cs = eliminate(std::move(cs), x);
    cs.insert(cs.end(), c.constraints().begin(), c.constraints().end());
    return Polyhedron(std::move(cs));
}

Polyhedron pre(const Polyhedron& q, const std::set<std::string>& writes, const Polyhedron& c) {
    return c.meet(q).forget(writes);
}

}  // namespace spec::poly
