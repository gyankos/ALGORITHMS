// Tests of the extended While syntax (numeric literals, constants, functions),
// of the analyses on it, and of the interpreter with admissibility flags.
#include <iostream>
#include <string>

#include "mdf/eval.hpp"
#include "mdf/mdf.hpp"

using namespace mdf;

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

void check_eq(const std::string& got, const std::string& expected, const std::string& what) {
    ++checks;
    if (got != expected) {
        ++failures;
        std::cerr << "FAIL " << what << "\n   got      " << got << "\n   expected " << expected << '\n';
    }
}

const Expr x1 = Var(1), x2 = Var(2), x3 = Var(3);

void test_syntax() {
    check_eq(to_source(sqrt(x1) / Rat(7, 2)), "sqrt(x1)/(7/2)", "to_source sqrt/rational");
    check_eq(to_source(-x1 + pow(x2, Real(0.5))), "(-x1)+(x2^0.5)", "to_source neg/pow");
    check_eq(to_source(tan(Pi() / Int(2))), "tan(pi/2)", "to_source tan(pi/2)");
    check_eq(to_source(atan2(Int(0), Int(-3))), "atan2(0,-3)", "to_source atan2");
    check_eq(show(log(x1) + Int(-3)), "(log(Var 1) + Int -3)", "Matita-style printing");
    check_eq(show(Rat(6, 3)), "Nat 2", "6/3 is the natural 2");
    bool threw = false;
    try { (void)call(Fn::sqrt, x1, x2); } catch (const std::invalid_argument&) { threw = true; }
    check(threw, "wrong arity is rejected");

    // Structural equality, order and hashing include the new constructors.
    check(sqrt(x1) == sqrt(x1) && sqrt(x1) != sqrt(x2) && sqrt(x1) != exp(x1), "== on App");
    check(Int(3) != Nat(3) && Real(3.0) != Int(3), "literals of different kinds differ");
    check(std::hash<Expr>{}(sin(x1) / x2) == std::hash<Expr>{}(sin(x1) / x2), "hash on App");
    check(to_set(List<Expr>{sqrt(x1), sqrt(x1), Pi(), Pi()}).size() == 2, "std::set of new expressions");

    // The faithful expr_e: structural on the extension, the Nat quirk unchanged.
    check(expr_e(sqrt(x1), sqrt(x1)), "expr_e App");
    check(expr_e(Int(3), Int(3)) && !expr_e(Int(3), Real(3.0)), "expr_e Num");
    check(!expr_e(Nat(3), Nat(3)), "expr_e Nat quirk preserved");

    // Free variables and non-trivial sub-expressions.
    check_eq(show(FVe(atan2(x1, x2 * x3))), "[1; 2; 3]", "FVe App");
    check_eq(show(AExp_a(sqrt(x1 + x2))), "[sqrt((Var 1 + Var 2)); (Var 1 + Var 2)]", "AExp_a App");
    check(fixed::aexp(Program(assign(1, log(x2 / x3)))).size() == 2, "fixed::aexp App");
}

void test_analyses_on_extended_programs() {
    // x2 := sqrt(x1); x3 := sqrt(x1) / 2; x1 := -x1; x4 := sqrt(x1)
    const Program p(assign(2, sqrt(x1)) >> assign(3, sqrt(x1) / Int(2)) >> assign(1, -x1) >> assign(4, sqrt(x1)));
    const auto ae = fixed::solve_AE(p).solution;
    check(ae[1].entry.count(sqrt(x1)) == 1, "AE: sqrt(x1) available before label 1");
    check(ae[3].entry.count(sqrt(x1)) == 0, "AE: sqrt(x1) killed by x1 := -x1");
    check(fixed::solve_naive(fixed::AE(p)).solution == ae, "AE naive == worklist");
    const auto lv = fixed::solve_LV(p).solution;
    check(lv[0].entry == fixed::Set<nat>{1}, "LV: only x1 live at the start");
    const auto faithful = solve_AE(p);
    check(faithful.converged, "faithful AE converges");
}

void test_eval() {
    Store s{{1, Number(-4)}, {2, Number(Rational(BigInt(1), BigInt(2)))}, {3, Number::real(0.5)}};
    std::vector<Diagnostic> d;
    Safe r = eval(sqrt(x1) + Int(1), s, {}, &d);
    check(r.value == Number(1) && r.admissible == 0, "sqrt(-4) + 1 = 1, inadmissible");
    check(d.size() == 1 && d[0].message == "sqrt(x1) with -4: square root of a negative number: not a real number",
          "diagnostic text: " + (d.empty() ? std::string("none") : d[0].message));
    r = eval(x2 + x2, s);
    check(r.value == Number(1) && r.admissible == 1, "1/2 + 1/2 = 1 exact");
    r = eval(x2 * Int(4) / Int(0), s);
    check(r.value == Number(0) && r.admissible == 0, "x/0");
    r = eval(tan(Pi() / Int(2)), s);
    check(r.value == Number::real(0.0) && r.admissible == 0, "tan(pi/2)");
    r = eval(asin(Int(2)) + atan2(Int(0), Int(0)), s);
    check(r.admissible == 0 && r.value.to_double() > 1.57 && r.value.to_double() < 1.571, "asin(2) + atan2(0,0) = pi/2");
    r = eval(log(x1 + Int(4)), s);
    check(r.value == Number(0) && r.admissible == 0, "log(0)");
    r = eval(exp(-x3), s);
    check(r.admissible == 1 && r.value.to_double() > 0.6065 && r.value.to_double() < 0.6066, "exp(-0.5)");
    r = eval(pow(-E(), Real(0.5)), s);
    check(r.admissible == 0 && r.value == Number::real(0.0), "(-e)^0.5");
    r = eval(x3 + Var(9), s);
    check(r.admissible == 0 && r.reason == "x9 is read before being assigned", "uninitialised read");
    check(eval(x2 <= x3, s).value && eval(x2 <= x3, s).admissible == 1, "1/2 <= 0.5 holds");
    const SafeBool t = eval(sqrt(x1) >= Int(0), s);
    check(t.value && t.admissible == 0, "a test with an inadmissible operand is inadmissible");
}

void test_run() {
    {
        // x1 := -4; x2 := sqrt(x1); x3 := x2 + 1
        const Program p(assign(1, Int(-4)) >> assign(2, sqrt(x1)) >> assign(3, x2 + Int(1)));
        const Execution e = run(p);
        check(e.terminated && e.steps == 3 && e.admissible == 0 && e.inadmissible_steps == 1, "run: one bad step");
        check(e.store.at(2) == Number(0) && e.store.at(3) == Number(1), "run: safe values flow on");
        check(e.diagnostics.size() == 1 && e.diagnostics[0].label == 1 && e.diagnostics[0].step == 2,
              "run: diagnostic at label 1, step 2");
    }
    {
        // x1 := 10; while x1 >= 0 do x1 := x1 - 1/2   (exact rationals)
        const Program p(assign(1, Int(10)) >> While(x1 >= Int(0), assign(1, x1 - Rat(1, 2))));
        const Execution e = run(p);
        check(e.terminated && e.admissible == 1, "loop: admissible, terminates");
        check(e.store.at(1) == Number(Rational(BigInt(-1), BigInt(2))), "loop: ends at -1/2");
        check(e.steps == 1 + 22 + 21, "loop: 1 assignment + 22 tests + 21 body steps");
    }
    {
        const Program p(While(tt(), dskip()));
        RunOptions opt;
        opt.fuel = 100;
        const Execution e = run(p, {}, opt);
        check(!e.terminated && e.steps == 100, "fuel: stops after 100 blocks");
    }
    {
        // x1 := 2; while x1 >= 0 do x1 := x1 - 1 - 0*(1/(x1 - 1)): at x1 = 1 the 1/0 is inadmissible
        const Program p(assign(1, Int(2)) >>
                        While(x1 >= Int(0), assign(1, x1 - Int(1) - Int(0) * (Int(1) / (x1 - Int(1))))));
        const Execution e = run(p);
        check(e.terminated && e.admissible == 0, "division by zero inside a loop is reported");
        check(!e.diagnostics.empty() && e.diagnostics[0].message.find("division by zero") != std::string::npos,
              "diagnostic: division by zero");
    }
}

void test_relational_operators() {
    const Store s{};
    auto holds = [&](const BExpr& b, const MathConfig& cfg = {}) { return eval(b, s, cfg).value; };
    // exact numbers: exact comparisons
    check(holds(lt(Rat(1, 3), Rat(1, 2))) && !holds(gt(Rat(1, 3), Rat(1, 2))), "1/3 < 1/2");
    check(holds(eq(Rat(2, 4), Rat(1, 2))) && !holds(ne(Int(1), Rat(3, 3))), "2/4 == 1/2, 1 == 3/3");
    const Expr big = Num(Number(BigInt::pow(BigInt(10), 20)));
    check(holds(lt(big, big + Int(1))), "10^20 < 10^20 + 1 (exact: no tolerance)");
    // reals: tolerance
    check(holds(eq(Real(0.1) + Real(0.2), Real(0.3))), "0.1 + 0.2 == 0.3");
    check(!holds(lt(Real(0.3), Real(0.1) + Real(0.2))), "0.3 < 0.1 + 0.2 is false");
    check(holds(eq(Rat(3, 10), Real(0.1) + Real(0.2))), "3/10 == 0.1 + 0.2");
    check(holds(eq(sin(Pi()), Int(0))), "sin(pi) == 0");
    check(holds(eq(Real(1e-17), Int(0))) && !holds(lt(Real(-1e-17), Int(0))), "comparisons with 0: 1e-17 == 0");
    check(holds(gt(Real(1e-6), Int(0))), "1e-6 > 0");
    check(holds(eq(Real(1e20), Real(1e20 + 1e7))), "relative tolerance on large reals");
    MathConfig strict;
    strict.cmp_abs_tolerance = strict.cmp_rel_tolerance = 0;
    check(!holds(eq(Real(0.1) + Real(0.2), Real(0.3)), strict), "tolerance 0: 0.1 + 0.2 != 0.3");
    // consistency of the six relations on many pairs
    const std::vector<Expr> vals{Int(0), Int(-3), Rat(1, 3), Real(1.0 / 3), Real(1e-17), Real(-1e-17), Real(0.3),
                                 Real(0.1) + Real(0.2), Pi(), Real(3.141592653589793), big, Real(1e20)};
    int bad = 0;
    for (const Expr& a : vals)
        for (const Expr& b : vals) {
            const bool l = holds(lt(a, b)), e = holds(eq(a, b)), g = holds(gt(a, b));
            if (int(l) + int(e) + int(g) != 1) ++bad;
            if (holds(le(a, b)) != (l || e) || holds(ge(a, b)) != (g || e) || holds(ne(a, b)) != !e) ++bad;
            if (holds(lt(a, b)) != holds(gt(b, a)) || holds(!lt(a, b)) != holds(ge(a, b))) ++bad;
        }
    check(bad == 0, "exactly one of <, ==, > holds, and the others agree (" + std::to_string(bad) + " bad)");
    check_eq(to_source(lt(x1, x2) || ne(x3, Int(0))), "x1<x2||x3!=0", "to_source of the new relations");
    check_eq(show(eq(x1, Rat(1, 2))), "(Var 1 = Rat 1/2)", "Matita-style printing of ==");
}

}  // namespace

int main() {
    test_syntax();
    test_analyses_on_extended_programs();
    test_eval();
    test_run();
    test_relational_operators();
    std::cout << checks - failures << '/' << checks << " extension checks passed\n";
    return failures == 0 ? 0 : 1;
}
