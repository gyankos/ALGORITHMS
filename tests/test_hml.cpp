// Regression tests for the HML library (include/hml).
// Expected sets were worked out by hand from the semantics of Hennessy–Milner Logic
// with recursion (least / greatest fixed points over a finite LTS).
#include <iostream>
#include <sstream>
#include <string>
#include <functional>
#include <hml/semantics.h>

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

// Activities: modalities over the actions with a property, not a list of names.
void test_activities() {
    // 0 --call:S.f--> 1 --ret:S.f--> 2 --call:T.g--> 3
    const LTS lts({Rel(0, "call:S.f", 1), Rel(1, "ret:S.f", 2), Rel(2, "call:T.g", 3)});
    const Activity calls("any call", [](const std::string& l) { return l.rfind("call:", 0) == 0; });
    const Activity of_s("anything of S", [](const std::string& l) { return l.find(":S.") != std::string::npos; });
    expect("<any call>tt", sem(lts, F::LDIAM(calls, tt)), {0, 2});
    expect("[any call]ff", sem(lts, F::LBOX(calls, ff)), {1, 3});
    expect("<anything of S><any call>tt", sem(lts, F::LDIAM(of_s, F::LDIAM(calls, tt))), {1});
    expect("<anything of S, any call>tt", sem(lts, F::LDIAM(Activity::any_of({of_s, calls}), tt)), {0, 1, 2});
    expect("<call:S.f>tt as a named activity", sem(lts, F::LDIAM(Activity::named("call:S.f"), tt)), {0});
    // eventually a call of T, from everywhere
    const std::vector<System> ev{even(0, F::LDIAM(Activity("call of T", [](const std::string& l) { return l == "call:T.g"; }), tt))};
    expect("even(<call of T>tt)", solve_system(ev, lts)[0], {0, 1, 2});
    expect_true("local = Kleene with activities", solve_system_local(ev, lts) == solve_system(ev, lts));
    // the same activity, by name
    expect_true("activities compare by name", F::LDIAM(calls, tt) == F::LDIAM(Activity("any call", nullptr), tt));
}

// HML modulo a theory: conditions on the states.
void test_conditions() {
    // 0 --a--> 1 --a--> 2 --a--> 3, with x = 10 * state
    const LTS lts({Rel(0, "a", 1), Rel(1, "a", 2), Rel(2, "a", 3)});
    const Condition big{"x >= 20", [](size_t q) { return q * 10 >= 20; }};
    const Condition small{"x < 10", [](size_t q) { return q * 10 < 10; }};
    expect("{x >= 20}", sem(lts, F::ATOM(big)), {2, 3});
    expect("<a>{x >= 20}", sem(lts, F::DIAM("a", F::ATOM(big))), {1, 2});
    expect("{x < 10} or [a]{x >= 20}", sem(lts, F::OR(F::ATOM(small), F::BOX("a", F::ATOM(big)))), {0, 1, 2, 3});
    const std::vector<System> ev{even(0, F::ATOM(big))}, al{inv(0, F::ATOM(small))};
    expect("even({x >= 20})", solve_system(ev, lts)[0], {0, 1, 2, 3});
    expect("inv({x < 10})", solve_system(al, lts)[0], {});
    expect_true("local = Kleene with conditions", solve_system_local(ev, lts) == solve_system(ev, lts) &&
                                                      solve_system_local(al, lts) == solve_system(al, lts));
    expect_true("conditions compare by name", F::ATOM(big) == F::ATOM(Condition{"x >= 20", nullptr}) && F::ATOM(big) != F::ATOM(small));
}

// Mutually recursive equations: REC(j) for any equation j, the order as priority.
void test_mutual_equations() {
    // 0 -a-> 1 -b-> 0 (a cycle through a), 2 -b-> 2 (only b), 3 -b-> 0, 4 -c-> 5, 1 -c-> 5, 6 -a-> 7 -b-> 1
    const LTS lts({Rel(0, "a", 1), Rel(1, "b", 0), Rel(2, "b", 2), Rel(3, "b", 0), Rel(4, "c", 5), Rel(1, "c", 5),
                   Rel(6, "a", 7), Rel(7, "b", 1)});
    // X = <a>Y ∨ <c>tt,  Y = <b>X  (min, min): c, after (ab)*
    {
        const std::vector<System> eq{{Sol_MIN, F::OR(F::DIAM("a", F::REC(1)), F::DIAM("c", tt))}, {Sol_MIN, F::DIAM("b", F::REC(0))}};
        const auto r = solve_equations(eq, lts);
        expect("mutual min: X", r[0], {1, 4, 6});  // 6 -a-> 7 -b-> 1 -c->
        expect("mutual min: Y", r[1], {7});
        expect_true("mutual min = naive", r == solve_equations_naive(eq, lts));
    }
    // ν X. μ Y. <a>X ∨ <b>Y, as equations with X outermost: a path with infinitely many a
    {
        const std::vector<System> eq{{Sol_MAX, F::REC(1)}, {Sol_MIN, F::OR(F::DIAM("a", F::REC(0)), F::DIAM("b", F::REC(1)))}};
        const auto r = solve_equations(eq, lts);
        expect("infinitely often a (X outer)", r[0], {0, 1, 3, 6, 7});
        expect_true("alternation = naive", r == solve_equations_naive(eq, lts));
        // the other priority: μ outermost -- no state
        const std::vector<System> swapped{{Sol_MIN, F::OR(F::DIAM("a", F::REC(1)), F::DIAM("b", F::REC(0)))}, {Sol_MAX, F::REC(0)}};
        expect("priority matters (μ outer)", solve_equations(swapped, lts)[0], {});
    }
    // hierarchical systems: the same solution as solve_system
    expect_true("hierarchical: = solve_system",
                solve_equations({even(0, F::DIAM("c", tt)), inv(1, F::OR(F::REC(0), F::BOX("a", ff)))}, lts) ==
                    solve_system({even(0, F::DIAM("c", tt)), inv(1, F::OR(F::REC(0), F::BOX("a", ff)))}, lts));
    bool threw = false;
    try {
        solve_equations({{Sol_MIN, F::REC(3)}}, lts);
    } catch (const std::out_of_range&) {
        threw = true;
    }
    expect_true("REC of no equation: an error", threw);
}

// solve_system_local: the same solutions as solve_system, on the systems above
// and on random LTSs and systems.
void test_local_solver() {
    const LTS mlts1({Rel(0, "t", 1), Rel(1, "t", 0), Rel(2, "a", 1), Rel(2, "a", 3)});
    const LTS mltsg({Rel(0, "a", 1), Rel(1, "t", 1), Rel(1, "t", 2), Rel(2, "t", 3)});
    const std::vector<std::vector<System>> fixed = {
        {pos(0, F::DIAM("b", tt))}, {inv(0, F::LDIAM(Act(true), tt))}, {even(0, F::LBOX(Act(true), ff))},
        {safe(0, tt)}, {{Sol_MAX, F::DIAM("t", F::REC(0))}, pos(1, F::REC(0))}, {{Sol_MIN, F::BOX("t", F::REC(0))}}};
    for (const auto& sys : fixed)
        for (const LTS* l : {&mlts1, &mltsg}) expect_true("local = Kleene (fixed)", solve_system_local(sys, *l) == solve_system(sys, *l));

    unsigned seed = 12345;
    auto rnd = [&](unsigned m) { seed = seed * 1103515245u + 12345u; return (seed >> 8) % m; };
    const char* labels[] = {"a", "b", "c"};
    std::function<F(size_t, int)> formula = [&](size_t vars, int depth) -> F {
        switch (depth <= 0 ? rnd(3) : rnd(12)) {
            case 0: return tt;
            case 1: return ff;
            case 2: return vars ? F::REC(rnd(static_cast<unsigned>(vars))) : tt;
            case 3: return F::AND(formula(vars, depth - 1), formula(vars, depth - 1));
            case 4: return F::OR(formula(vars, depth - 1), formula(vars, depth - 1));
            case 5: return F::DIAM(labels[rnd(3)], formula(vars, depth - 1));
            case 6: return F::BOX(labels[rnd(3)], formula(vars, depth - 1));
            case 7: return F::LDIAM(rnd(2) ? strings(Act(true)) : strings(StringSet{labels[rnd(3)], labels[rnd(3)]}), formula(vars, depth - 1));
            case 8: return F::LBOX(rnd(2) ? strings(Act(true)) : strings(StringSet{labels[rnd(3)]}), formula(vars, depth - 1));
            case 10: {
                const size_t m = 2 + rnd(3);
                return F::ATOM(Condition{"q mod " + std::to_string(m), [m](size_t q) { return q % m == 0; }});
            }
            case 9: {
                const std::string x = labels[rnd(3)];
                const strings not_x = Activity("not " + x, [x](const std::string& l) { return l != x; });
                return rnd(2) ? F::LDIAM(not_x, formula(vars, depth - 1)) : F::LBOX(not_x, formula(vars, depth - 1));
            }
            default: return vars ? F::DIAM(labels[rnd(3)], F::REC(vars - 1)) : tt;
        }
    };
    int agree = 0;
    for (int t = 0; t < 400; ++t) {
        std::unordered_set<Rel> rels;
        const unsigned n = 2 + rnd(10);
        for (unsigned k = rnd(3 * n); k-- > 0;) rels.insert(Rel(rnd(n), labels[rnd(3)], rnd(n)));
        if (rels.empty()) rels.insert(Rel(0, "a", 1));
        const LTS l(rels);
        std::vector<System> sys;
        for (size_t i = 0, m = 1 + rnd(3); i < m; ++i) {
            const F f = formula(i + 1, 3);  // may use the variables 0 … i (its own: i)
            switch (rnd(5)) {
                case 0: sys.push_back(inv(i, formula(i, 2))); break;
                case 1: sys.push_back(pos(i, formula(i, 2))); break;
                case 2: sys.push_back(even(i, formula(i, 2))); break;
                default: sys.push_back({rnd(2) ? Sol_MIN : Sol_MAX, f});
            }
        }
        agree += solve_system_local(sys, l) == solve_system(sys, l);
    }
    expect_true("local = Kleene on 400 random systems", agree == 400);

    // solve_equations: = solve_system on hierarchical systems, = the definition on mutual ones
    int hier = 0, mutual = 0;
    for (int t = 0; t < 400; ++t) {
        std::unordered_set<Rel> rels;
        const unsigned n = 2 + rnd(9);
        for (unsigned k = rnd(3 * n); k-- > 0;) rels.insert(Rel(rnd(n), labels[rnd(3)], rnd(n)));
        if (rels.empty()) rels.insert(Rel(0, "a", 1));
        const LTS l(rels);
        const size_t m = 1 + rnd(4);
        std::vector<System> h, mu;
        for (size_t i = 0; i < m; ++i) {
            h.push_back({rnd(2) ? Sol_MIN : Sol_MAX, formula(i + 1, 3)});  // REC(0 … i)
            mu.push_back({rnd(2) ? Sol_MIN : Sol_MAX, formula(m, 3)});     // REC(0 … m-1)
        }
        hier += solve_equations(h, l) == solve_system(h, l);
        mutual += solve_equations(mu, l) == solve_equations_naive(mu, l);
    }
    expect_true("solve_equations = solve_system on 400 random hierarchical systems", hier == 400);
    expect_true("solve_equations = nested iteration on 400 random mutual systems", mutual == 400);
}

}  // namespace

int main() {
    test_modalities();
    test_formula_equality();
    test_rel_printing();
    test_systems();
    test_activities();
    test_conditions();
    test_local_solver();
    test_mutual_equations();
    std::cout << checks - failures << '/' << checks << " HML checks passed\n";
    return failures == 0 ? 0 : 1;
}
