// Regression tests for the HML library (include/hml).
// Expected sets were worked out by hand from the semantics of Hennessy–Milner Logic
// with recursion (least / greatest fixed points over a finite LTS).
#include <iostream>
#include <sstream>
#include <string>

#include <hml/hml.h>

namespace {

int failures = 0;
int checks = 0;

std::string show(const ResultSet& s) {
    std::ostringstream os;
    os << '{';
    bool first = true;
    for (size_t x : s) {
        os << (first ? "" : ",") << x;
        first = false;
    }
    os << '}';
    return os.str();
}

void expect(const char* what, const ResultSet& got, const ResultSet& expected) {
    ++checks;
    if (got != expected) {
        ++failures;
        std::cerr << "FAIL " << what << ": got " << show(got) << ", expected " << show(expected) << '\n';
    }
}

void expect_true(const char* what, bool cond) {
    ++checks;
    if (!cond) {
        ++failures;
        std::cerr << "FAIL " << what << '\n';
    }
}

using F = hml_formula;
const F tt{};
const F ff = F::FALSEHOOD();

ResultSet sem(const LTS& lts, const F& f) {
    std::vector<ResultSet> repo;
    return semantics(f, lts, repo, 0, {});
}

void test_modalities() {
    // 0 --a--> 1 --b--> 2
    const LTS lts({Rel(0, "a", 1), Rel(1, "b", 2)});
    expect("<a>tt", sem(lts, F::DIAM("a", tt)), {0});
    expect("[a]ff", sem(lts, F::BOX("a", ff)), {1, 2});
    expect("<a><b>tt", sem(lts, F::DIAM("a", F::DIAM("b", tt))), {0});
    // OR used to return only its left operand.
    expect("<a>tt or <b>tt", sem(lts, F::OR(F::DIAM("a", tt), F::DIAM("b", tt))), {0, 1});
    expect("<a>tt and <b>tt", sem(lts, F::AND(F::DIAM("a", tt), F::DIAM("b", tt))), {});
    // LDIAM / LBOX used to build a plain Diam / Box over an empty action name.
    expect("<->tt", sem(lts, F::LDIAM(Act(true), tt)), {0, 1});
    expect("[-]ff", sem(lts, F::LBOX(Act(true), ff)), {2});
    expect("<a,b>tt", sem(lts, F::LDIAM(StringSet{"a", "b"}, tt)), {0, 1});
    expect("[a,b]ff", sem(lts, F::LBOX(StringSet{"a", "b"}, ff)), {2});
    // Empty action sets: <{}>F = {} and [{}]F = Q.
    expect("<{}>tt", sem(lts, F::LDIAM(StringSet{}, tt)), {});
    expect("[{}]ff", sem(lts, F::LBOX(StringSet{}, ff)), {0, 1, 2});
}

void test_formula_equality() {
    // Equality used to ignore the variable index.
    expect_true("REC(0) != REC(1)", F::REC(0) != F::REC(1));
    expect_true("REC(2) == REC(2)", F::REC(2) == F::REC(2));
    expect_true("LBOX builds hml_LBox", F::LBOX(Act(true), tt).casusu == hml_LBox);
    expect_true("LDIAM builds hml_LDiam", F::LDIAM(Act(true), tt).casusu == hml_LDiam);
}

void test_rel_printing() {
    std::ostringstream os;
    os << Rel(3, "a", 7);
    expect_true("Rel prints src\\tlabel\\tdst", os.str() == "3\ta\t7");
    std::istringstream is(os.str());
    Rel r;
    is >> r;
    expect_true("Rel round-trips through >>", r == Rel(3, "a", 7));
}

void test_systems() {
    // 0 --a--> 1 --b--> 2
    const LTS chain({Rel(0, "a", 1), Rel(1, "b", 2)});
    // solve_system used to crash (dangling reference in the fixed-point iteration).
    expect("pos(<b>tt)", solve_system({pos(0, F::DIAM("b", tt))}, chain)[0], {0, 1});
    expect("inv(<->tt)", solve_system({inv(0, F::LDIAM(Act(true), tt))}, chain)[0], {});
    expect("even([-]ff)", solve_system({even(0, F::LBOX(Act(true), ff))}, chain)[0], {0, 1, 2});
    expect("safe(tt)", solve_system({safe(0, tt)}, chain)[0], {0, 1, 2});
    // An equation can now use the solution of an earlier one.
    const auto two = solve_system({{Sol_MAX, F::DIAM("b", tt)}, pos(1, F::REC(0))}, chain);
    expect("X0 = <b>tt", two[0], {1});
    expect("X1 = pos(X0)", two[1], {0, 1});

    // The LTSs and systems of main_hml.cpp.
    const LTS mlts1({Rel(0, "t", 1), Rel(1, "t", 0), Rel(2, "a", 1), Rel(2, "a", 3)});
    const LTS mltsg({Rel(0, "a", 1), Rel(1, "t", 1), Rel(1, "t", 2), Rel(2, "t", 3)});
    const System livelocknow_t{Sol_MAX, F::DIAM("t", F::REC(0))};
    const System lnm{Sol_MIN, F::DIAM("t", F::REC(0))};
    const System lng{Sol_MAX, F::BOX("t", F::REC(0))};
    const System lng2{Sol_MIN, F::BOX("t", F::REC(0))};
    expect("max X.<t>X on mlts1 (t-livelock)", solve_system({livelocknow_t}, mlts1)[0], {0, 1});
    expect("min X.<t>X on mlts1", solve_system({lnm}, mlts1)[0], {});
    expect("max X.[t]X on mltsg", solve_system({lng}, mltsg)[0], {0, 1, 2, 3});
    expect("min X.[t]X on mltsg (no infinite t-run)", solve_system({lng2}, mltsg)[0], {0, 2, 3});
    expect("inv([t]tt) on mltsg", solve_system({inv(0, F::BOX("t", tt))}, mltsg)[0], {0, 1, 2, 3});
    expect("pos(livelock) on mlts1", solve_system({livelocknow_t, pos(1, F::REC(0))}, mlts1)[1], {0, 1, 2});
}

}  // namespace

int main() {
    test_modalities();
    test_formula_equality();
    test_rel_printing();
    test_systems();
    std::cout << checks - failures << '/' << checks << " HML checks passed\n";
    return failures == 0 ? 0 : 1;
}
