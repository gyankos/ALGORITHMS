// Unit tests for the C++ port of the Matita Dataflow Library.
// The expected values were worked out by hand from the Matita definitions.
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>

#include "mdf/mdf.hpp"

using namespace mdf;

namespace {

int failures = 0;
int checks = 0;

#define CHECK(cond)                                                                       \
    do {                                                                                  \
        ++checks;                                                                         \
        if (!(cond)) {                                                                    \
            ++failures;                                                                   \
            std::cerr << __FILE__ << ':' << __LINE__ << ": CHECK failed: " #cond << '\n'; \
        }                                                                                 \
    } while (0)

#define CHECK_SHOW(value, expected)                                                                  \
    do {                                                                                             \
        ++checks;                                                                                    \
        const std::string got_ = show(value);                                                        \
        if (got_ != (expected)) {                                                                    \
            ++failures;                                                                              \
            std::cerr << __FILE__ << ':' << __LINE__ << ": " #value "\n   got:      " << got_ \
                      << "\n   expected: " << (expected) << '\n';                                    \
        }                                                                                            \
    } while (0)

const auto nat_eq = [](nat a, nat b) { return a == b; };

void test_list_ops() {
    const Eq<nat> eq = nat_eq;
    CHECK_SHOW(union_(eq, List<nat>{1, 2, 3}, List<nat>{2}), "[1; 3; 2]");
    CHECK_SHOW(intersect(eq, List<nat>{3, 1, 2}, List<nat>{2, 3}), "[3; 2]");
    CHECK_SHOW(difference(eq, List<nat>{3, 1, 2}, List<nat>{2}), "[3; 1]");
    CHECK_SHOW(make_len_n(3), "[0; 1; 2; 3]");
    CHECK(minus(2, 5) == 0);

    // Union / Intersect go through meta_funb: faithful, not set-theoretic.
    CHECK_SHOW(Union<nat>(eq, {}), "[]");
    CHECK_SHOW(Union<nat>(eq, {{1, 2}}), "[1; 2]");
    CHECK_SHOW(Union<nat>(eq, {{1, 2}, {2, 3}}), "[1; 2; 3]");
    CHECK_SHOW(Union<nat>(eq, {{1, 2}, {2, 3}, {3, 4}}), "[2; 3; 4]");  // = (〚2,3〛∩〚1,2〛) ∪ 〚3,4〛
    CHECK_SHOW(Union<nat>(eq, {{1}, {}, {5}}), "[5]");
    CHECK_SHOW(Union<nat>(eq, {{1}, {2}, {}, {7}}), "[1; 2]");  // stops before the empty list
    CHECK_SHOW(Intersect<nat>(eq, {{1, 2}, {2, 3}}), "[2]");
}

void test_equalities() {
    // Matita expr_e, literally.
    CHECK(expr_e(Var(3), Var(3)));
    CHECK(expr_e(Nat(3), Var(3)));
    CHECK(!expr_e(Var(3), Nat(3)));
    CHECK(!expr_e(Nat(3), Nat(3)));
    CHECK(expr_e(Var(1) + Var(2), Var(1) + Var(2)));
    CHECK(!expr_e(Var(1) + Var(2), Var(1) - Var(2)));

    // Structural equality, ordering and hashing.
    CHECK(Nat(3) == Nat(3));
    CHECK(Var(3) != Nat(3));
    CHECK((Var(1) + Nat(2)) * Var(3) == (Var(1) + Nat(2)) * Var(3));
    CHECK(Var(1) < Nat(0));  // Var alternative comes first
    std::unordered_set<Expr> hs{Var(1) + Var(2), Var(1) + Var(2), Var(2) + Var(1)};
    CHECK(hs.size() == 2);
    std::set<Expr> os{Nat(4), Var(1) * Var(1), Nat(4)};
    CHECK(os.size() == 2);
    std::unordered_set<BExpr> hb{Var(1) >= Var(2), Var(1) >= Var(2), !(Var(1) >= Var(2))};
    CHECK(hb.size() == 2);
    std::unordered_set<Block> blk{Block{ASkip{1}}, Block{ASkip{1}}, Block{AAssign{0, 1, Nat(2)}}};
    CHECK(blk.size() == 2);
    std::unordered_set<RDef> rd{{1, LabelExt::wat()}, {1, LabelExt::wat()}, {1, LabelExt::lnat(0)}};
    CHECK(rd.size() == 2);
    CHECK(cp_e({1, LabelExt::lnat(3)}, {1, LabelExt::lnat(3)}));
    CHECK(!cp_e({1, LabelExt::lnat(3)}, {1, LabelExt::wat()}));
    CHECK(assign(1, Nat(2)) >> dskip() == assign(1, Nat(2)) >> dskip());
}

void test_program() {
    // example ex (dataflow.ma)
    const Stm ex = assign(5, Nat(2)) >> assign(6, Nat(3)) >> While(tt(), assign(6, Nat(3)));
    CHECK(depth(ex) == 3);
    CHECK_SHOW(stmc(ex), "((⌊5 <- Nat 2⌋^0 ;; ⌊6 <- Nat 3⌋^1) ;; "
                         "(While ⌊⊤⌋^2 do ⌊6 <- Nat 3⌋^3 done))");
    CHECK_SHOW(flow(ex), "[〈0,1〉; 〈2,3〉; 〈3,2〉; 〈1,2〉]");
    CHECK(init(ex) == 0);
    CHECK_SHOW(final_(ex), "[2]");
    CHECK_SHOW(labels(ex), "[0; 1; 2; 3]");

    // if-then-else labelling: the else branch starts after the then branch.
    const Stm ite = se(Var(1) >= Var(2), assign(3, Var(1)) >> assign(4, Var(2)), assign(3, Var(2)));
    CHECK_SHOW(stmc(ite), "(se ⌊(Var 1 ≥ Var 2)⌋^0 allora (⌊3 <- Var 1⌋^1 ;; "
                          "⌊4 <- Var 2⌋^2) altri ⌊3 <- Var 2⌋^3)");
    CHECK_SHOW(final_(ite), "[2; 3]");
    CHECK_SHOW(flow(ite), "[〈1,2〉; 〈0,1〉; 〈0,3〉]");

    // Program caches agree with the plain functions.
    const Program p(ite);
    CHECK(p.labelled() == stmc(ite));
    CHECK(show(p.blocks()) == show(blocks(ite)));
    CHECK(show(p.flowR()) == show(fflowR(ite)));
    CHECK(show(p.get_lth(3)) == show(get_lth(ite, 3)));
    CHECK(show(p.get_lth(42)) == show(get_lth(ite, 42)));
    CHECK_SHOW(p.get_lth(42), "⌈skip⌉^99");

    // Free variables and arithmetic sub-expressions.
    CHECK_SHOW(FV(stmc(assign(1, Nat(1)) >> assign(2, Var(1)))), "[2; 1]");
    CHECK_SHOW(AExp_a((Var(1) + Var(2)) * Var(1)), "[((Var 1 + Var 2) * Var 1); (Var 1 + Var 2)]");
    CHECK_SHOW(AExp_b(!(Var(1) + Var(2) >= Nat(0))), "[]");  // the original does not look under ¬
}

void test_live_variables() {
    // x := 1; y := x   (labels 0, 1).  Worked out by hand from LVan.ma.
    const Program p(assign(1, Nat(1)) >> assign(2, Var(1)));
    const auto approx = approx_LV(2, p);
    CHECK(approx.size() == 3);
    CHECK_SHOW(approx[0], "[〈[],[]〉; 〈[],[]〉]");
    CHECK_SHOW(approx[1], "[〈[],[]〉; 〈[1],[2; 1]〉]");
    CHECK_SHOW(approx[2], "[〈[],[1]〉; 〈[1],[2; 1]〉]");
    CHECK(show(compute_soft_F<nat>(LV_bot, 2, p, LV)) == show(approx[2]));
    CHECK(show(LV_step(p, approx[1])) == show(approx[2]));

    const auto fx = solve_LV(p);
    CHECK(fx.converged);
    CHECK(fx.iterations == 2);
    CHECK(fx.state == approx[2]);
    const auto capped = solve_LV(p, 1);
    CHECK(!capped.converged);
    CHECK(capped.state == approx[1]);
}

void test_available_expressions() {
    // AE_top has one element fewer than there are labels, as in the original.
    const Program p(assign(1, Var(2) + Var(3)) >> assign(2, Nat(0)));
    CHECK(AE_top(p).size() == 1);
    CHECK_SHOW(killAE(p, 1), "[(Var 2 + Var 3)]");
    CHECK_SHOW(genAE(p, 0), "[(Var 2 + Var 3)]");
    CHECK_SHOW(genAE(p, 1), "[]");
    const auto approx = approx_AE(2, p);
    CHECK_SHOW(approx[1], "[〈[],[(Var 2 + Var 3)]〉; 〈[(Var 2 + Var 3)],[]〉]");
}

void test_reaching_definitions() {
    const Program p(assign(1, Nat(1)) >> assign(2, Var(1)));
    CHECK_SHOW(iRD(p), "[〈2,?〉; 〈1,?〉]");
    // killRD pairs the assigned variable with *every* assignment label (as in RDan.ma).
    CHECK_SHOW(killRD(p, 0), "[〈1,?〉; 〈1,0〉; 〈1,1〉]");
    CHECK_SHOW(genRD(p, 1), "[〈2,1〉]");
}

// ---------------------------------------------------------------------------- mdf::fixed
// Expected values: the worked examples of Nielson, Nielson & Hankin,
// "Principles of Program Analysis", sect. 2.1 (labels shifted to start at 0,
// `>` written as `≥`, which does not affect these analyses).

template <class A>
void check_both(const fixed::Framework<A>& fw, const std::vector<fixed::Set<A>>& entry,
                const std::vector<fixed::Set<A>>& exit, const char* name) {
    const auto naive = fixed::solve_naive(fw);
    const auto work = fixed::solve_worklist(fw);
    CHECK(naive.solution == work.solution);
    CHECK(fixed::approx(fw, naive.iterations).back() == naive.solution);
    CHECK(fw.step(naive.solution) == naive.solution);
    for (std::size_t l = 0; l < entry.size(); ++l) {
        ++checks;
        if (work.solution.at(l).entry != entry[l] || work.solution.at(l).exit != exit[l]) {
            ++failures;
            std::cerr << name << " label " << l << ": got entry=" << show(work.solution[l].entry)
                      << " exit=" << show(work.solution[l].exit) << "\n   expected entry=" << show(entry[l])
                      << " exit=" << show(exit[l]) << '\n';
        }
    }
    CHECK(work.solution.size() == entry.size());
}

void test_fixed() {
    constexpr nat x = 1, y = 2, a = 3, b = 4, z = 5;
    const Expr vx = Var(x), vy = Var(y), va = Var(a), vb = Var(b), vz = Var(z);

    // Available Expressions (NNH Example 2.5).
    {
        const Program p(assign(x, va + vb) >> assign(y, va * vb) >>
                        While(vy >= va + vb, assign(a, va + Nat(1)) >> assign(x, va + vb)));
        const fixed::Set<Expr> ab{va + vb}, both{va + vb, va * vb}, none{};
        check_both(fixed::AE(p), {none, ab, ab, ab, none}, {ab, both, ab, none, ab}, "AE");
    }
    // Reaching Definitions (NNH Example 2.7).
    {
        const Program p(assign(x, Nat(5)) >> assign(y, Nat(1)) >>
                        While(vx >= Nat(1), assign(y, vx * vy) >> assign(x, vx - Nat(1))));
        using S = fixed::Set<RDef>;
        auto L = LabelExt::lnat;
        const auto W = LabelExt::wat();
        const S loop{{x, L(0)}, {y, L(1)}, {y, L(3)}, {x, L(4)}};
        check_both(fixed::RD(p),
                   {S{{x, W}, {y, W}}, S{{y, W}, {x, L(0)}}, loop, loop, S{{x, L(0)}, {y, L(3)}, {x, L(4)}}},
                   {S{{y, W}, {x, L(0)}}, S{{x, L(0)}, {y, L(1)}}, loop, S{{x, L(0)}, {y, L(3)}, {x, L(4)}},
                    S{{y, L(3)}, {x, L(4)}}},
                   "RD");
    }
    // Very Busy Expressions (NNH Example 2.9) -- the profe_1 program of VBEan.ma.
    {
        const Program p(se(va >= vb, assign(x, vb - va) >> assign(y, va - vb),
                           assign(y, vb - va) >> assign(x, va - vb)));
        const fixed::Set<Expr> both{va - vb, vb - va}, amb{va - vb}, none{};
        check_both(fixed::VB(p), {both, both, amb, both, amb}, {both, amb, none, amb, none}, "VB");
    }
    // Live Variables (NNH Example 2.11) -- the profe_2 program of LVan.ma.
    {
        const Program p(assign(x, Nat(2)) >> (assign(y, Nat(4)) >> (assign(x, Nat(1)) >>
                        (se(vy >= vx, assign(z, vy), assign(z, vy * vy)) >> assign(x, vz)))));
        using S = fixed::Set<nat>;
        check_both(fixed::LV(p), {S{}, S{}, S{y}, S{x, y}, S{y}, S{y}, S{z}},
                   {S{}, S{y}, S{x, y}, S{y}, S{z}, S{z}, S{}}, "LV");
    }
    // The corrected AExp counts Nat-containing expressions once and looks under ¬.
    CHECK(fixed::aexp(Nat(2) * va + Nat(2) * va).size() == 2);
    CHECK(fixed::aexp(!(va + vb >= Nat(0))).size() == 1);
}

}  // namespace

int main() {
    test_list_ops();
    test_equalities();
    test_program();
    test_live_variables();
    test_available_expressions();
    test_reaching_definitions();
    test_fixed();
    std::cout << checks - failures << '/' << checks << " checks passed\n";
    return failures == 0 ? 0 : 1;
}
