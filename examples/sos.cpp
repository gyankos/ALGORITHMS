// formallogic -- small-step semantics of the extended While language (COtt rules),
// derivation sequences, and the configuration graph checked with HML.
// GNU GPL v3 or later (see COPYING).
#include <iostream>

#include "mdf/mdf.hpp"
#include "mdf/program_graph.hpp"
#include "mdf/sos.hpp"

using namespace mdf;
using F = hml_formula;

namespace {

void print_derivation(const sos::Derivation& d) {
    for (std::size_t k = 0; k < d.steps.size(); ++k)
        std::cout << "  " << d.configs[k] << "\n    ⇒ " << d.steps[k] << '\n';
    std::cout << "  " << d.configs.back() << '\n'
              << "  terminated " << d.terminated << ", admissible " << d.admissible << "\n\n";
}

void check(const char* what, const LTS& lts, const std::vector<System>& sys, size_t initial) {
    std::cout << "  " << what << ": " << (holds(lts, sys).count(initial) ? "holds" : "does not hold") << '\n';
}

}  // namespace

int main() {
    const Expr x = Var(1), y = Var(2);
    const F ff = F::FALSEHOOD();

    std::cout << "== Factorial: y := 1; while x >= 2 do (y := y*x; x := x-1), from x = 3\n";
    const Program fact(assign(2, Nat(1)) >> While(x >= Nat(2), assign(2, y * x) >> assign(1, x - Nat(1))));
    print_derivation(sos::derive(fact, {{1, Number(3)}}));

    std::cout << "== A step that is not admissible: x1 := -1/2; x2 := asin(x1*4); x3 := log(x1 + 1/2)\n";
    const Program bad(assign(1, Rat(-1, 2)) >> assign(2, asin(x * Int(4))) >> assign(3, log(x + Rat(1, 2))));
    print_derivation(sos::derive(bad));

    std::cout << "== The configuration graph as an LTS, checked with HML\n";
    for (const auto& [name, prog, sigma] :
         {std::tuple{"factorial", fact, Store{{1, Number(3)}}}, std::tuple{"inadmissible program", bad, Store{}},
          std::tuple{"while true do skip", Program(While(tt(), dskip())), Store{}}}) {
        const auto g = sos::configuration_lts(prog, sigma);
        const StringSet B = sos::inadmissible_actions(g.lts);
        std::cout << " " << name << ": " << g.states.size() << " configurations, " << g.lts.R.size() << " steps\n";
        check("every run terminates        even([-]ff)", g.lts, {even(0, F::LBOX(Act(true), ff))}, g.initial);
        check("no inadmissible step ahead  inv([B]ff)", g.lts, {inv(0, F::LBOX(B, ff))}, g.initial);
    }
    return 0;
}
