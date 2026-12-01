// formallogic -- the numeric extension of the While language.
// GNU GPL v3 or later (see COPYING).
//
// 1. Safe mathematical functions: value, kind, admissible flag (1/0), reason.
// 2. Programs over ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ run by the interpreter, with diagnostics.
// 3. The dataflow analyses on the extended syntax.
#include <iomanip>
#include <iostream>

#include "mdf/mdf.hpp"

using namespace mdf;

namespace {

void row(const Expr& e) {
    const Safe r = eval(e, {});
    std::cout << "  " << std::left << std::setw(26) << to_source(e) << std::setw(28) << r.value.to_string()
              << std::setw(6) << kind_name(r.value.kind()) << r.admissible << "  " << r.reason << '\n';
}

void print_run(const Program& p, const Execution& ex) {
    std::cout << "  steps " << ex.steps << ", terminated " << ex.terminated << ", admissible " << ex.admissible << '\n';
    for (const auto& [x, v] : ex.store) std::cout << "  x" << x << " = " << v.to_string() << "  (" << kind_name(v.kind()) << ")\n";
    for (const Diagnostic& d : ex.diagnostics)
        std::cout << "  ! label " << d.label << ", step " << d.step << ": " << d.message << '\n';
    (void)p;
}

}  // namespace

int main() {
    std::cout << "== Safe functions: expression, value, kind, admissible, reason\n";
    for (const Expr& e : {asin(Int(2)), atan2(Int(0), Int(0)), tan(Pi() / Int(2)), log(Int(0)), log(-E()),
                          sqrt(Int(-4)), sqrt(Rat(9, 4)), sqrt(Int(2)), Int(1) / Int(0), Int(7) / Int(2),
                          exp(Real(-0.5)), pow(-E(), Real(0.5)), pow(Int(-8), Rat(1, 3)), root(Int(-8), Int(3)),
                          pow(Int(2), Int(-3)), fact(Int(25)), exp(Int(1000)), mod(Int(7), Int(0)),
                          gamma(Int(-1)), acos(Real(1.0000000000000002))})
        row(e);

    const Expr x1 = Var(1), x2 = Var(2), x3 = Var(3), x4 = Var(4);

    std::cout << "\n== Newton's method for sqrt(2) in exact rationals\n";
    // x1 := 2; x2 := 1; x3 := 0; while x3 <= 4 do (x2 := (x2 + x1/x2)/2; x3 := x3 + 1); x4 := x2*x2 - x1
    const Program newton(assign(1, Int(2)) >> assign(2, Int(1)) >> assign(3, Int(0)) >>
                         While(x3 <= Int(4), assign(2, (x2 + x1 / x2) / Int(2)) >> assign(3, x3 + Int(1))) >>
                         assign(4, x2 * x2 - x1));
    std::cout << "  " << newton.source() << '\n';
    print_run(newton, run(newton));

    std::cout << "\n== A program with inadmissible steps\n";
    // x1 := -1/2; x2 := asin(x1 * 4); x3 := log(x1 + 1/2); x4 := x2 + x3
    const Program bad(assign(1, Rat(-1, 2)) >> assign(2, asin(x1 * Int(4))) >> assign(3, log(x1 + Rat(1, 2))) >>
                      assign(4, x2 + x3));
    print_run(bad, run(bad));

    std::cout << "\n== Available expressions on the extended syntax (corrected analysis)\n";
    // x2 := sqrt(x1); x3 := sqrt(x1)/2; x1 := -x1; x4 := sqrt(x1)
    const Program p(assign(2, sqrt(x1)) >> assign(3, sqrt(x1) / Int(2)) >> assign(1, -x1) >> assign(4, sqrt(x1)));
    print_solution(std::cout, fixed::solve_AE(p).solution);
    (void)x4;
    return 0;
}
