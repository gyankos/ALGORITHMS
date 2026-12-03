// formallogic -- cost expressions for the time certification.
// GNU GPL v3 or later (see COPYING).
#include "ambient/cost.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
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

Cost add(Cost a, Cost b) {
    if (a->kind == Node::Kind::inf || b->kind == Node::Kind::inf) return infinite();
    if (is_num(a) && is_num(b)) return num(a->value + b->value);
    if (is_num(a, 0)) return b;
    if (is_num(b, 0)) return a;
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

Cost max(Cost a, Cost b) {
    if (a->kind == Node::Kind::inf || b->kind == Node::Kind::inf) return infinite();
    if (is_num(a) && is_num(b)) return num(std::max(a->value, b->value));
    if (show(a) == show(b)) return a;
    return make(Node::Kind::max, {std::move(a), std::move(b)});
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
    return make(Node::Kind::pos, {std::move(a)});
}

Cost log2(Cost a) {
    if (a->kind == Node::Kind::inf) return infinite();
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

}  // namespace

std::string big_o(const Cost& c) {
    if (!finite(c)) return "unbounded";
    const auto [d, l] = degree(c);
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
