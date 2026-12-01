// Tests of the generic lattice / Galois connection library (include/lattice/lattice.hpp)
// on small finite lattices, where checking all elements is a proof.
#include <climits>
#include <iostream>
#include <string>

#include "lattice/lattice.hpp"

using namespace lattice;

namespace {

int failures = 0;
int checks = 0;

void check(bool ok, const std::string& what) {
    ++checks;
    if (!ok) {
        ++failures;
        std::cerr << "FAIL " << what << '\n';
    }
}

// ----------------------------------------------------------------- the sign domain
enum class Sign { Bot, Neg, Zero, Pos, Top };

struct SignLattice {
    using value_type = Sign;
    bool leq(Sign a, Sign b) const { return a == Sign::Bot || b == Sign::Top || a == b; }
    Sign join(Sign a, Sign b) const { return leq(a, b) ? b : (leq(b, a) ? a : Sign::Top); }
    Sign meet(Sign a, Sign b) const { return leq(a, b) ? a : (leq(b, a) ? b : Sign::Bot); }
    Sign bottom() const { return Sign::Bot; }
    Sign top() const { return Sign::Top; }
};
const std::vector<Sign> SIGNS{Sign::Bot, Sign::Neg, Sign::Zero, Sign::Pos, Sign::Top};

Sign sign_of(int x) { return x < 0 ? Sign::Neg : (x == 0 ? Sign::Zero : Sign::Pos); }

const std::set<int> U{-2, -1, 0, 1, 2};

GaloisConnection<PowersetLattice<int>, SignLattice> sign_connection() {
    return {PowersetLattice<int>{U}, SignLattice{},
            [](const std::set<int>& s) {  // α
                Sign r = Sign::Bot;
                for (int x : s) r = SignLattice{}.join(r, sign_of(x));
                return r;
            },
            [](Sign s) {  // γ
                std::set<int> r;
                for (int x : U)
                    if (SignLattice{}.leq(sign_of(x), s)) r.insert(x);
                return r;
            }};
}

// ----------------------------------------------------------------- integer intervals
struct IntInterval {
    bool empty = true;
    long lo = 0, hi = 0;  // LONG_MIN / LONG_MAX stand for -inf / +inf
    bool operator==(const IntInterval&) const = default;
};
struct IntIntervalLattice {
    using value_type = IntInterval;
    bool leq(const IntInterval& a, const IntInterval& b) const {
        return a.empty || (!b.empty && b.lo <= a.lo && a.hi <= b.hi);
    }
    IntInterval join(const IntInterval& a, const IntInterval& b) const {
        if (a.empty) return b;
        if (b.empty) return a;
        return {false, std::min(a.lo, b.lo), std::max(a.hi, b.hi)};
    }
    IntInterval meet(const IntInterval& a, const IntInterval& b) const {
        if (a.empty || b.empty) return {};
        const long lo = std::max(a.lo, b.lo), hi = std::min(a.hi, b.hi);
        return lo <= hi ? IntInterval{false, lo, hi} : IntInterval{};
    }
    IntInterval bottom() const { return {}; }
    IntInterval top() const { return {false, LONG_MIN, LONG_MAX}; }
};
long sat_add(long a, long d) { return (a == LONG_MIN || a == LONG_MAX) ? a : a + d; }

void test_sign_domain() {
    const auto g = sign_connection();
    const auto subsets = g.p_lattice.elements();
    check(check_lattice(PowersetLattice<int>{U}, subsets).ok, "℘(U) is a lattice");
    check(check_lattice(SignLattice{}, SIGNS).ok, "Sign is a lattice");
    check(check_lattice(DualLattice<SignLattice>{}, SIGNS).ok, "Sign^∂ is a lattice");
    const GaloisReport r = check_galois(g, subsets, SIGNS);
    check(r.ok(), "α ⊣ γ is a Galois connection:\n" + r.summary());
    check(check_insertion(g, SIGNS).ok, "and a Galois insertion (αγ = id)");
    check(g.closure({1}) == std::set<int>{1, 2}, "γα({1}) = {1, 2}");
    check(check_closure(g.p_lattice, [&](const std::set<int>& s) { return g.closure(s); }, subsets).ok, "γα is a closure");

    // α determines γ and γ determines α (6.11)
    auto G = upper_adjoint<PowersetLattice<int>, SignLattice>(g.p_lattice, g.q_lattice, g.lower, subsets, SIGNS);
    check(G.has_value(), "α has an upper adjoint");
    bool same = true;
    for (Sign s : SIGNS) same = same && (*G)(s) == g.upper(s);
    check(same, "the derived upper adjoint is γ");
    auto F = lower_adjoint<PowersetLattice<int>, SignLattice>(g.p_lattice, g.q_lattice, g.upper, subsets, SIGNS);
    same = F.has_value();
    for (const auto& s : subsets) same = same && (*F)(s) == g.lower(s);
    check(same, "the derived lower adjoint is α");

    // best abstract transformer of negation: α ∘ neg ∘ γ
    auto neg = [](const std::set<int>& s) {
        std::set<int> r;
        for (int x : s) r.insert(-x);
        return r;
    };
    auto neg_sharp = g.best_transformer(neg);
    check(neg_sharp(Sign::Pos) == Sign::Neg && neg_sharp(Sign::Zero) == Sign::Zero && neg_sharp(Sign::Top) == Sign::Top,
          "best transformer of negation on signs");
}

void test_not_a_connection() {
    auto g = sign_connection();
    g.upper = [](Sign s) {  // forgets 0 in γ(⊤)
        std::set<int> r;
        for (int x : U)
            if (SignLattice{}.leq(sign_of(x), s) && !(s == Sign::Top && x == 0)) r.insert(x);
        return r;
    };
    const GaloisReport r = check_galois(g, g.p_lattice.elements(), SIGNS);
    check(!r.gal.ok && !r.gal1.ok, "a broken γ is rejected: " + r.gal.counterexample);
    check(!upper_adjoint<PowersetLattice<int>, SignLattice>(
               g.p_lattice, g.q_lattice,
               [](const std::set<int>& s) { return s.size() >= 2 ? Sign::Top : Sign::Bot; },  // does not preserve joins
               g.p_lattice.elements(), SIGNS)
               .has_value(),
          "a map that does not preserve joins has no upper adjoint");
}

void test_relation_composition_product() {
    // Method II: G = {1,2,3}, M = {a,b}, R = {(1,a), (2,a), (2,b)}
    const auto g = from_relation(std::set<int>{1, 2, 3}, std::set<char>{'a', 'b'}, [](int x, char m) {
        return (x == 1 && m == 'a') || (x == 2);
    });
    check(check_galois(g, g.p_lattice.elements(), g.q_lattice.elements()).ok(), "Method II connection");
    check(g.lower({1}) == std::set<char>{'a'} && g.upper({'a'}) == std::set<int>{1, 3}, "F_R({1}) = {a}, G_R({a}) = {1,3}");

    // composition ℘(U) ⇄ Sign ⇄ {⊥, ⊤} (is it non-empty?)
    struct Two {
        using value_type = bool;
        bool leq(bool a, bool b) const { return !a || b; }
        bool join(bool a, bool b) const { return a || b; }
        bool meet(bool a, bool b) const { return a && b; }
        bool bottom() const { return false; }
        bool top() const { return true; }
    };
    GaloisConnection<SignLattice, Two> nonempty{SignLattice{}, Two{}, [](Sign s) { return s != Sign::Bot; },
                                                [](bool b) { return b ? Sign::Top : Sign::Bot; }};
    check(check_galois(nonempty, SIGNS, {false, true}).ok(), "Sign ⇄ 2");
    const auto composed = compose(sign_connection(), nonempty);
    check(check_galois(composed, composed.p_lattice.elements(), {false, true}).ok(), "composition is a connection");

    // product ℘(U) × ℘(U) ⇄ Sign × Sign
    const auto pr = product(sign_connection(), sign_connection());
    std::vector<std::pair<std::set<int>, std::set<int>>> ps;
    for (const auto& a : std::vector<std::set<int>>{{}, {-1}, {0, 2}, {-2, 1}})
        for (const auto& b : std::vector<std::set<int>>{{}, {1}, {-2, 0}})
            ps.emplace_back(a, b);
    std::vector<std::pair<Sign, Sign>> qs;
    for (Sign a : SIGNS)
        for (Sign b : SIGNS) qs.emplace_back(a, b);
    check(check_galois(pr, ps, qs).ok(), "product of connections");
    check(check_lattice(pr.q_lattice, qs).ok, "Sign × Sign is a lattice");

    // pointwise lattice {x, y} → Sign
    PointwiseLattice<char, SignLattice> pw{SignLattice{}, {'x', 'y'}};
    std::vector<std::map<char, Sign>> fs;
    for (Sign a : SIGNS)
        for (Sign b : {Sign::Bot, Sign::Pos, Sign::Top}) {
            std::map<char, Sign> f;
            if (a != Sign::Bot) f['x'] = a;
            if (b != Sign::Bot) f['y'] = b;
            fs.push_back(f);
        }
    check(check_lattice(pw, fs).ok, "pointwise lattice");
}

void test_fixpoints() {
    PowersetLattice<int> L{{0, 1, 2, 3, 4}};
    auto f = [](const std::set<int>& x) {  // reachable from 0 by +2 within {0..4}
        std::set<int> r{0};
        for (int v : x)
            if (v + 2 <= 4) r.insert(v + 2);
        return r;
    };
    const auto k = lfp(L, f);
    check(k.converged && k.value == std::set<int>{0, 2, 4}, "Kleene lfp");
    check(k.value == lfp_tarski(L, f, L.elements()), "Kleene = Knaster–Tarski");
    auto g = [&L](const std::set<int>& x) {  // {v : v + 1 ∈ X}: only ∅ is a fixpoint below U
        std::set<int> r;
        for (int v : L.universe)
            if (x.count(v + 1)) r.insert(v);
        return r;
    };
    check(gfp(L, g).value.empty(), "gfp from ⊤");

    // x := 0; while x <= 9 do x := x + 1  — the loop head, on integer intervals
    IntIntervalLattice I;
    auto head = [&](const IntInterval& x) {
        IntInterval body = I.meet(x, {false, LONG_MIN, 9});
        IntInterval next = body.empty ? body : IntInterval{false, sat_add(body.lo, 1), sat_add(body.hi, 1)};
        return I.join({false, 0, 0}, next);
    };
    auto widen = [](const IntInterval& a, const IntInterval& b) {
        if (a.empty) return b;
        return IntInterval{false, b.lo < a.lo ? LONG_MIN : a.lo, b.hi > a.hi ? LONG_MAX : a.hi};
    };
    auto narrow = [](const IntInterval& a, const IntInterval& b) {
        if (b.empty) return b;
        return IntInterval{false, a.lo == LONG_MIN ? b.lo : a.lo, a.hi == LONG_MAX ? b.hi : a.hi};
    };
    const auto w = lfp_widening(I, head, widen, narrow, 1, 2);
    check(w.converged && w.value == IntInterval{false, 0, 10}, "widening then narrowing: x ∈ [0, 10] at the loop head");
    const auto plain = lfp(I, head);
    check(plain.converged && plain.value == w.value, "Kleene needs 11 steps here and agrees");
}

}  // namespace

int main() {
    test_sign_domain();
    test_not_a_connection();
    test_relation_composition_product();
    test_fixpoints();
    std::cout << checks - failures << '/' << checks << " lattice checks passed\n";
    return failures == 0 ? 0 : 1;
}
