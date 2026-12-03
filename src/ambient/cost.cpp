// formallogic -- cost expressions for the time certification.
// GNU GPL v3 or later (see COPYING).
#include "ambient/cost.hpp"

#include <algorithm>
#include <functional>
#include <cmath>
#include <limits>
#include <optional>
#include <sstream>

namespace amb::cost {

namespace {

constexpr double INF = std::numeric_limits<double>::infinity();

Cost make(Node::Kind k, std::vector<Cost> kids, double v = 0, std::string name = {}) {
    auto n = std::make_shared<Node>();
    n->kind = k;
    n->kids = std::move(kids);
    n->value = v;
    n->name = std::move(name);
    return n;
}

bool is_num(const Cost& c, double v) { return c->kind == Node::Kind::num && c->value == v; }
bool is_num(const Cost& c) { return c->kind == Node::Kind::num; }

}  // namespace

Cost num(double v) { return make(Node::Kind::num, {}, v); }
Cost var(std::string name) { return make(Node::Kind::var, {}, 0, std::move(name)); }
Cost infinite() { return make(Node::Kind::inf, {}); }

namespace {
void sum_operands(const Cost& c, double k, std::vector<std::pair<double, Cost>>& out) {
    if (c->kind == Node::Kind::add) {
        sum_operands(c->kids[0], k, out);
        sum_operands(c->kids[1], k, out);
    } else if (c->kind == Node::Kind::mul && c->kids[0]->kind == Node::Kind::num) {
        sum_operands(c->kids[1], k * c->kids[0]->value, out);
    } else {
        out.emplace_back(k, c);
    }
}
}  // namespace

Cost add(Cost a, Cost b) {
    if (a->kind == Node::Kind::inf || b->kind == Node::Kind::inf) return infinite();
    if (is_num(a) && is_num(b)) return num(a->value + b->value);
    if (is_num(a, 0)) return b;
    if (is_num(b, 0)) return a;
    {
        // like terms collected: k·x + k'·x = (k + k')·x, one constant, last
        std::vector<std::pair<double, Cost>> ops;
        sum_operands(a, 1, ops);
        sum_operands(b, 1, ops);
        std::vector<std::pair<double, Cost>> terms;
        std::vector<std::string> keys;
        double constant = 0;
        for (const auto& [k, t] : ops) {
            if (is_num(t)) {
                constant += k * t->value;
                continue;
            }
            const std::string key = show(t);
            auto it = std::find(keys.begin(), keys.end(), key);
            if (it == keys.end()) {
                keys.push_back(key);
                terms.emplace_back(k, t);
            } else {
                terms[static_cast<std::size_t>(it - keys.begin())].first += k;
            }
        }
        if (terms.size() < ops.size() - (constant != 0 ? 0 : 0)) {
            Cost r;
            for (const auto& [k, t] : terms) {
                if (k == 0) continue;
                const Cost term = k == 1 ? t : make(Node::Kind::mul, {num(k), t});
                r = r ? make(Node::Kind::add, {r, term}) : term;
            }
            if (!r) return num(constant);
            return constant != 0 ? make(Node::Kind::add, {r, num(constant)}) : r;
        }
    }
    if (is_num(a) && !is_num(b)) std::swap(a, b);  // constants last
    // (x + k) + k' = x + (k + k'): one constant per sum
    if (is_num(b) && a->kind == Node::Kind::add && is_num(a->kids[1]))
        return add(a->kids[0], num(a->kids[1]->value + b->value));
    if (b->kind == Node::Kind::add && is_num(b->kids[1]))
        return add(add(std::move(a), b->kids[0]), b->kids[1]);
    return make(Node::Kind::add, {std::move(a), std::move(b)});
}

Cost sub(Cost a, Cost b) {
    if (a->kind == Node::Kind::inf) return infinite();
    if (is_num(a) && is_num(b)) return num(a->value - b->value);
    if (is_num(b, 0)) return a;
    return make(Node::Kind::sub, {std::move(a), std::move(b)});
}

Cost mul(Cost a, Cost b) {
    if (is_num(a, 0) || is_num(b, 0)) return num(0);
    if (a->kind == Node::Kind::inf || b->kind == Node::Kind::inf) return infinite();
    if (is_num(a) && is_num(b)) return num(a->value * b->value);
    if (is_num(a, 1)) return b;
    if (is_num(b, 1)) return a;
    if (is_num(b)) std::swap(a, b);  // constants first
    return make(Node::Kind::mul, {std::move(a), std::move(b)});
}

namespace {
/// Never negative: a non-negative constant, max(0, ·), a bit length, and their sums, products, maxima
bool nonneg(const Cost& c) {
    switch (c->kind) {
        case Node::Kind::num: return c->value >= 0;
        case Node::Kind::pos:
        case Node::Kind::log2:
        case Node::Kind::exp2:
        case Node::Kind::inf: return true;
        case Node::Kind::add:
        case Node::Kind::mul: return nonneg(c->kids[0]) && nonneg(c->kids[1]);
        case Node::Kind::max: return nonneg(c->kids[0]) || nonneg(c->kids[1]);
        case Node::Kind::ceil_div:
        case Node::Kind::floor_div: return nonneg(c->kids[0]);
        default: return false;
    }
}
void max_operands(const Cost& c, std::vector<Cost>& out) {
    if (c->kind == Node::Kind::max) {
        max_operands(c->kids[0], out);
        max_operands(c->kids[1], out);
    } else if (c->kind == Node::Kind::pos) {
        out.push_back(num(0));
        max_operands(c->kids[0], out);
    } else {
        out.push_back(c);
    }
}
}  // namespace

Cost max(Cost a, Cost b) {
    if (a->kind == Node::Kind::inf || b->kind == Node::Kind::inf) return infinite();
    if (is_num(a) && is_num(b)) return num(std::max(a->value, b->value));
    if (show(a) == show(b)) return a;
    // flattened: the operands once each, the constants as one
    std::vector<Cost> ops, kept;
    max_operands(a, ops);
    max_operands(b, ops);
    std::optional<double> k;
    std::set<std::string> seen;
    for (const auto& o : ops) {
        if (is_num(o)) {
            k = k ? std::max(*k, o->value) : o->value;
            continue;
        }
        if (seen.insert(show(o)).second) kept.push_back(o);
    }
    // x is dropped beside x + c (c ≥ 0)
    {
        std::vector<Cost> undominated;
        for (const auto& o : kept) {
            const std::string so = show(o);
            bool dominated = false;
            for (const auto& p : kept)
                if (p != o && p->kind == Node::Kind::add && is_num(p->kids[1]) && p->kids[1]->value >= 0 && show(p->kids[0]) == so) dominated = true;
            if (!dominated) undominated.push_back(o);
        }
        kept = undominated;
    }
    const bool all_nonneg = std::all_of(kept.begin(), kept.end(), [](const Cost& o) { return nonneg(o); });
    if (k && !(all_nonneg && *k <= 0 && !kept.empty())) {
        if (*k == 0 && kept.size() == 1) return make(Node::Kind::pos, {kept[0]});
        kept.push_back(num(*k));
    }
    if (kept.empty()) return num(0);
    Cost r = kept[0];
    for (std::size_t i = 1; i < kept.size(); ++i) r = make(Node::Kind::max, {r, kept[i]});
    return r;
}

Cost ceil_div(Cost a, double c) {
    if (a->kind == Node::Kind::inf) return infinite();
    if (is_num(a)) return num(std::ceil(a->value / c));
    if (c == 1) return a;
    return make(Node::Kind::ceil_div, {std::move(a)}, c);
}

Cost floor_div(Cost a, double c) {
    if (a->kind == Node::Kind::inf) return infinite();
    if (is_num(a)) return num(std::floor(a->value / c));
    if (c == 1) return a;
    return make(Node::Kind::floor_div, {std::move(a)}, c);
}

Cost pos(Cost a) {
    if (a->kind == Node::Kind::inf) return infinite();
    if (is_num(a)) return num(std::max(0.0, a->value));
    if (a->kind == Node::Kind::pos) return a;
    if (a->kind == Node::Kind::log2) return a;
    return make(Node::Kind::pos, {std::move(a)});
}

Cost exp2(Cost a) {
    if (a->kind == Node::Kind::inf) return infinite();
    if (a->kind == Node::Kind::pos) return exp2(a->kids[0]);
    if (is_num(a)) return num(std::pow(2.0, std::max(0.0, a->value)));
    return make(Node::Kind::exp2, {std::move(a)});
}

Cost log2(Cost a) {
    if (a->kind == Node::Kind::inf) return infinite();
    if (a->kind == Node::Kind::pos) return log2(a->kids[0]);  // (the bit length of a negative number is 0)
    if (is_num(a)) {
        double v = std::max(0.0, std::floor(a->value)), bits = 0;
        while (v >= 1) {
            v = std::floor(v / 2);
            ++bits;
        }
        return num(bits);
    }
    return make(Node::Kind::log2, {std::move(a)});
}

double bitlen(double a) {
    if (std::isinf(a)) return a;
    if (std::isnan(a)) return a;
    return a < 1 ? 0 : std::floor(std::log2(std::floor(a))) + 1;
}

Cost subst(const Cost& c, const std::map<std::string, Cost>& by) {
    switch (c->kind) {
        case Node::Kind::num:
        case Node::Kind::inf: return c;
        case Node::Kind::var: {
            auto it = by.find(c->name);
            return it == by.end() ? c : it->second;
        }
        case Node::Kind::add: return add(subst(c->kids[0], by), subst(c->kids[1], by));
        case Node::Kind::sub: return sub(subst(c->kids[0], by), subst(c->kids[1], by));
        case Node::Kind::mul: return mul(subst(c->kids[0], by), subst(c->kids[1], by));
        case Node::Kind::max: return max(subst(c->kids[0], by), subst(c->kids[1], by));
        case Node::Kind::ceil_div: return ceil_div(subst(c->kids[0], by), c->value);
        case Node::Kind::floor_div: return floor_div(subst(c->kids[0], by), c->value);
        case Node::Kind::pos: return pos(subst(c->kids[0], by));
        case Node::Kind::log2: return log2(subst(c->kids[0], by));
        case Node::Kind::exp2: return exp2(subst(c->kids[0], by));
    }
    return c;
}

std::set<std::string> vars(const Cost& c) {
    std::set<std::string> out;
    if (c->kind == Node::Kind::var) out.insert(c->name);
    for (const Cost& k : c->kids) {
        auto v = vars(k);
        out.insert(v.begin(), v.end());
    }
    return out;
}

bool finite(const Cost& c) {
    if (c->kind == Node::Kind::inf) return false;
    return std::all_of(c->kids.begin(), c->kids.end(), [](const Cost& k) { return finite(k); });
}

std::string show(const Cost& c) {
    auto num_text = [](double v) {
        std::ostringstream os;
        os << v;
        return os.str();
    };
    auto paren = [](const Cost& k) {
        const std::string s = show(k);
        return (k->kind == Node::Kind::add || k->kind == Node::Kind::sub) ? "(" + s + ")" : s;
    };
    switch (c->kind) {
        case Node::Kind::num: return num_text(c->value);
        case Node::Kind::var: return c->name;
        case Node::Kind::inf: return "∞";
        case Node::Kind::add: return show(c->kids[0]) + " + " + show(c->kids[1]);
        case Node::Kind::sub: {
            const std::string r = show(c->kids[1]);
            return show(c->kids[0]) + " - " + (c->kids[1]->kind == Node::Kind::add || c->kids[1]->kind == Node::Kind::sub ? "(" + r + ")" : r);
        }
        case Node::Kind::mul: return paren(c->kids[0]) + "·" + paren(c->kids[1]);
        case Node::Kind::max: return "max(" + show(c->kids[0]) + ", " + show(c->kids[1]) + ")";
        case Node::Kind::ceil_div: return "⌈(" + show(c->kids[0]) + ")/" + num_text(c->value) + "⌉";
        case Node::Kind::floor_div: return "⌊(" + show(c->kids[0]) + ")/" + num_text(c->value) + "⌋";
        case Node::Kind::pos: return "max(0, " + show(c->kids[0]) + ")";
        case Node::Kind::log2: return "log₂(" + show(c->kids[0]) + ")";
        case Node::Kind::exp2: return "2^(" + show(c->kids[0]) + ")";
    }
    return "?";
}

double eval(const Cost& c, const std::map<std::string, double>& env) {
    switch (c->kind) {
        case Node::Kind::num: return c->value;
        case Node::Kind::inf: return INF;
        case Node::Kind::var: {
            auto it = env.find(c->name);
            return it == env.end() ? std::numeric_limits<double>::quiet_NaN() : it->second;
        }
        case Node::Kind::add: return eval(c->kids[0], env) + eval(c->kids[1], env);
        case Node::Kind::sub: return eval(c->kids[0], env) - eval(c->kids[1], env);
        case Node::Kind::mul: return eval(c->kids[0], env) * eval(c->kids[1], env);
        case Node::Kind::max: return std::max(eval(c->kids[0], env), eval(c->kids[1], env));
        case Node::Kind::ceil_div: return std::ceil(eval(c->kids[0], env) / c->value);
        case Node::Kind::floor_div: return std::floor(eval(c->kids[0], env) / c->value);
        case Node::Kind::pos: return std::max(0.0, eval(c->kids[0], env));
        case Node::Kind::log2: return bitlen(eval(c->kids[0], env));
        case Node::Kind::exp2: return std::pow(2.0, std::max(0.0, eval(c->kids[0], env)));
    }
    return 0;
}

Range bound(const Cost& c, const std::map<std::string, Range>& ranges) {
    auto mul_r = [](Range a, Range b) {
        auto m = [](double x, double y) { return (x == 0 || y == 0) ? 0.0 : x * y; };  // 0·∞ = 0
        const double p[] = {m(a.lo, b.lo), m(a.lo, b.hi), m(a.hi, b.lo), m(a.hi, b.hi)};
        return Range{*std::min_element(p, p + 4), *std::max_element(p, p + 4)};
    };
    switch (c->kind) {
        case Node::Kind::num: return {c->value, c->value};
        case Node::Kind::inf: return {INF, INF};
        case Node::Kind::var: {
            auto it = ranges.find(c->name);
            return it == ranges.end() ? Range{-INF, INF} : it->second;
        }
        case Node::Kind::add: {
            const Range a = bound(c->kids[0], ranges), b = bound(c->kids[1], ranges);
            return {a.lo + b.lo, a.hi + b.hi};
        }
        case Node::Kind::sub: {
            const Range a = bound(c->kids[0], ranges), b = bound(c->kids[1], ranges);
            return {a.lo - b.hi, a.hi - b.lo};
        }
        case Node::Kind::mul: return mul_r(bound(c->kids[0], ranges), bound(c->kids[1], ranges));
        case Node::Kind::max: {
            const Range a = bound(c->kids[0], ranges), b = bound(c->kids[1], ranges);
            return {std::max(a.lo, b.lo), std::max(a.hi, b.hi)};
        }
        case Node::Kind::ceil_div: {
            const Range a = bound(c->kids[0], ranges);
            return {std::ceil(a.lo / c->value), std::ceil(a.hi / c->value)};
        }
        case Node::Kind::floor_div: {
            const Range a = bound(c->kids[0], ranges);
            return {std::floor(a.lo / c->value), std::floor(a.hi / c->value)};
        }
        case Node::Kind::pos: {
            const Range a = bound(c->kids[0], ranges);
            return {std::max(0.0, a.lo), std::max(0.0, a.hi)};
        }
        case Node::Kind::log2: {
            const Range a = bound(c->kids[0], ranges);
            return {bitlen(a.lo), bitlen(a.hi)};
        }
        case Node::Kind::exp2: {
            const Range a = bound(c->kids[0], ranges);
            return {std::pow(2.0, std::max(0.0, a.lo)), std::pow(2.0, std::max(0.0, a.hi))};
        }
    }
    return {-INF, INF};
}

namespace {

/// Degree in the variables, and the power of the logarithms (∞ for an unbounded cost).
std::pair<int, int> degree(const Cost& c) {
    switch (c->kind) {
        case Node::Kind::num: return {0, 0};
        case Node::Kind::var: return {1, 0};
        case Node::Kind::inf: return {1 << 20, 0};
        case Node::Kind::log2: {
            const auto d = degree(c->kids[0]);
            return {0, d.first > 0 || d.second > 0 ? 1 : 0};
        }
        case Node::Kind::exp2: return {0, 0};  // (the exponential factors apart: exponent())
        case Node::Kind::mul: {
            const auto a = degree(c->kids[0]), b = degree(c->kids[1]);
            return {a.first + b.first, a.second + b.second};
        }
        default: {
            std::pair<int, int> d{0, 0};
            for (const Cost& k : c->kids) d = std::max(d, degree(k));
            return d;
        }
    }
}

/// The largest exponential factor 2^(k·x + …): k, the coefficient of its exponent's linear part
/// (0 without one); its base is 2^k
double exponent(const Cost& c) {
    switch (c->kind) {
        case Node::Kind::exp2: {
            // k·x + …: the coefficient of the variables (a constant times a sum of variables)
            std::function<double(const Cost&)> lin = [&](const Cost& e) -> double {
                switch (e->kind) {
                    case Node::Kind::var: return 1;
                    case Node::Kind::num: return 0;
                    case Node::Kind::add:
                    case Node::Kind::max: return std::max(lin(e->kids[0]), lin(e->kids[1]));
                    case Node::Kind::pos: return lin(e->kids[0]);
                    case Node::Kind::mul:
                        if (is_num(e->kids[0])) return e->kids[0]->value * lin(e->kids[1]);
                        return 1;
                    default: return 1;
                }
            };
            return lin(c->kids[0]);
        }
        case Node::Kind::mul: return exponent(c->kids[0]) + exponent(c->kids[1]);
        default: {
            double k = 0;
            for (const Cost& x : c->kids) k = std::max(k, exponent(x));
            return k;
        }
    }
}

}  // namespace

namespace {
/// The monomials of c, coefficients dropped: each a map variable ↦ power ("log x" for log₂ factors)
using Monomial = std::map<std::string, int>;
std::set<Monomial> monomials(const Cost& c) {
    switch (c->kind) {
        case Node::Kind::num: return {Monomial{}};
        case Node::Kind::var: return {Monomial{{c->name, 1}}};
        case Node::Kind::add:
        case Node::Kind::max: {
            auto a = monomials(c->kids[0]);
            auto b = monomials(c->kids[1]);
            a.insert(b.begin(), b.end());
            return a;
        }
        case Node::Kind::sub:
        case Node::Kind::pos:
        case Node::Kind::ceil_div:
        case Node::Kind::floor_div: return monomials(c->kids[0]);
        case Node::Kind::mul: {
            std::set<Monomial> out;
            for (const auto& x : monomials(c->kids[0]))
                for (const auto& y : monomials(c->kids[1])) {
                    Monomial m = x;
                    for (const auto& [v, k] : y) m[v] += k;
                    out.insert(m);
                }
            return out;
        }
        case Node::Kind::log2: {
            std::set<Monomial> out;
            for (const auto& v : vars(c->kids[0])) out.insert(Monomial{{"log " + v, 1}});
            if (out.empty()) out.insert(Monomial{});
            return out;
        }
        default: return {Monomial{}};
    }
}
}  // namespace

std::string theta(const Cost& c) {
    if (!finite(c)) return "unbounded";
    if (exponent(c) > 0) {
        const std::string o = big_o(c);
        return o.rfind("O(", 0) == 0 ? "Θ(" + o.substr(2) : o;
    }
    // the dominant monomials: those no other one is at least as large as in every factor
    const auto all = monomials(c);
    std::vector<Monomial> top;
    for (const auto& m : all) {
        bool dominated = false;
        for (const auto& o : all) {
            if (o == m) continue;
            bool ge = true;
            for (const auto& [v, k] : m) ge = ge && o.count(v) && o.at(v) >= k;
            dominated = dominated || ge;
        }
        if (!dominated) top.push_back(m);
    }
    static const char* sup[] = {"", "", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"};
    std::string out;
    for (const auto& m : top) {
        std::string t;
        for (const auto& [v, k] : m) {
            if (v.rfind("log ", 0) == 0) continue;
            t += (t.empty() ? "" : "·") + v + (k == 1 ? "" : k < 10 ? sup[k] : "^" + std::to_string(k));
        }
        for (const auto& [v, k] : m) {
            if (v.rfind("log ", 0) != 0) continue;
            t += (t.empty() ? "" : "·") + v + (k == 1 ? "" : k < 10 ? sup[k] : "^" + std::to_string(k));
        }
        out += (out.empty() ? "" : " + ") + (t.empty() ? std::string("1") : t);
    }
    return "Θ(" + (out.empty() ? std::string("1") : out) + ")";
}

std::string big_o(const Cost& c) {
    if (!finite(c)) return "unbounded";
    const auto [d, l] = degree(c);
    const double k = exponent(c);
    if (k > 0) {
        const auto vs = vars(c);
        std::string base;
        for (const auto& v : vs) base += (base.empty() ? "" : "+") + v;
        if (vs.size() > 1) base = "(" + base + ")";
        std::ostringstream b;
        b << std::pow(2.0, k);
        std::string out = b.str() + "^" + base;
        static const char* sup[] = {"", "", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"};
        if (d > 0) out += "·" + (d == 1 ? base : base + (d < 10 ? sup[d] : "^" + std::to_string(d)));
        return "O(" + out + ")";
    }
    if (d == 0 && l == 0) return "O(1)";
    const auto vs = vars(c);
    std::string base;
    for (const auto& v : vs) base += (base.empty() ? "" : "+") + v;
    if (vs.size() > 1) base = "(" + base + ")";
    static const char* sup[] = {"", "", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"};
    auto power = [&](const std::string& b, int k) { return k == 1 ? b : b + (k < 10 ? sup[k] : "^" + std::to_string(k)); };
    std::string out;
    if (d > 0) out = power(base, d);
    if (l > 0) out += (out.empty() ? "" : "·") + power("log " + base, l);
    return "O(" + out + ")";
}

}  // namespace amb::cost
