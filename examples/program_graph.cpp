// formallogic -- While programs and CCS terms as LTSs, checked with HML.
// GNU GPL v3 or later (see COPYING).
//
// For a few example programs of the dataflow library:
//   1. build the program graph (an LTS of the HML library) and print it as
//      Rel triples (src \t action \t dst, the format Rel's >> reads);
//   2. attach the results of a dataflow analysis as self-loops;
//   3. check HML properties that mix control flow and dataflow facts.
// Finally, the same checker on a CCS process.
#include <iostream>

#include <ccs/to_lts.h>

#include "mdf/program_graph.hpp"
#include "programs.hpp"

using namespace mdf;
using F = hml_formula;

namespace {

const F TT{};
const F FF = F::FALSEHOOD();

void print_set(const char* what, const ResultSet& s, size_t initial) {
    std::cout << "  " << what << ": {";
    bool first = true;
    for (size_t q : s) {
        std::cout << (first ? "" : ", ") << q;
        first = false;
    }
    std::cout << "}  -> " << (s.count(initial) ? "holds" : "does not hold") << " initially\n";
}

void print_graph(const std::string& name, const ProgramGraph& g) {
    std::cout << "== " << name << ": program graph (initial " << g.initial() << ", end " << g.end() << ")\n";
    for (const auto& s : g.steps()) std::cout << "  " << Rel(s.src, s.action, s.dst) << '\n';
}

/// States where some assignment stores into a variable that is dead afterwards.
F dead_store(const ProgramGraph& g, const std::vector<nat>& vars) {
    std::vector<F> cases;
    for (nat v : vars) {
        if (g.assignments_to(v).empty()) continue;
        cases.push_back(F::AND(F::LDIAM(g.assignments_to(v), TT),
                               F::BOX(ProgramGraph::fact_action("LV", "exit", fact_string(v)), FF)));
    }
    return any_of(cases);
}

/// Its dual (HML has no negation): no assignment here stores into a variable dead afterwards.
F no_dead_store(const ProgramGraph& g, const std::vector<nat>& vars) {
    std::vector<F> cases;
    for (nat v : vars) {
        if (g.assignments_to(v).empty()) continue;
        cases.push_back(F::OR(F::LBOX(g.assignments_to(v), FF),
                              F::DIAM(ProgramGraph::fact_action("LV", "exit", fact_string(v)), TT)));
    }
    return all_of(cases);
}

}  // namespace

int main() {
    // ------------------------------------------------------------------ profe_2 + live variables
    {
        const Program p(examples::profe_2());
        ProgramGraph g(p);
        print_graph("profe_2", g);
        const StringSet C = g.control_actions();
        print_set("always terminates   even([C]ff)", holds(g.lts(), {even(0, F::LBOX(C, FF), C)}), g.initial());

        g.annotate("LV", fixed::solve_LV(p).solution);
        const fixed::Set<nat> fv = fixed::fv(p);
        const std::vector<nat> vars(fv.begin(), fv.end());
        const F dead = dead_store(g, vars);
        print_set("dead stores (corrected LV)", holds(g.lts(), dead), g.initial());
        print_set("no dead store ahead  inv(no_dead_store)", holds(g.lts(), {inv(0, no_dead_store(g, vars), C)}),
                  g.initial());

        // The faithful LV joins ι = FV(S) at the end, so the last store x1:=x3 looks live.
        ProgramGraph h(p);
        h.annotate("LV", solve_LV(p).state);
        print_set("dead stores (faithful LV)", holds(h.lts(), dead_store(h, vars)), h.initial());
        std::cout << '\n';
    }

    // ------------------------------------------------------------------ available expressions
    {
        // Nielson, Nielson & Hankin, Example 2.5, with a = x3, b = x4:
        // [x1:=a+b]; [x2:=a*b]; while [x2>=a+b] do ([a:=a+1]; [x1:=a+b])
        const Expr a = Var(3), b = Var(4);
        const Program p(assign(1, a + b) >> assign(2, a * b) >>
                        While(Var(2) >= a + b, assign(3, a + Nat(1)) >> assign(1, a + b)));
        ProgramGraph g(p);
        print_graph("NNH Example 2.5", g);
        g.annotate("AE", fixed::solve_AE(p).solution);
        const StringSet C = g.control_actions();
        for (const char* e : {"x3+x4", "x3*x4"}) {
            // Whenever the loop test is evaluated, expression e is available.
            const F at_tests = F::OR(F::LBOX(g.tests(), FF), F::DIAM(ProgramGraph::fact_action("AE", "entry", e), TT));
            const std::string what = std::string(e) + " available at every test   inv(...)";
            print_set(what.c_str(), holds(g.lts(), {inv(0, at_tests, C)}), g.initial());
        }
        std::cout << '\n';
    }

    // ------------------------------------------------------------------ termination of a loop
    {
        const Program p(examples::software());
        const ProgramGraph g(p);
        print_graph("software", g);
        const StringSet C = g.control_actions();
        print_set("may terminate   pos([C]ff)", holds(g.lts(), {pos(0, F::LBOX(C, FF), C)}), g.initial());
        print_set("must terminate  even([C]ff)", holds(g.lts(), {even(0, F::LBOX(C, FF), C)}), g.initial());
        std::cout << '\n';
    }

    // ------------------------------------------------------------------ CCS through the same checker
    {
        const act coin("coin"), coffee("coffee"), tea("tea");
        // BAD := coin.(coffee.0 + tea.BAD)
        auto body = ccs::pref(coin, ccs::sum({ccs::pref(coffee, ccs::nil()), ccs::pref(tea, nullptr)}));
        auto bad = ccs::cons(act("BAD"), body);
        body->set_recursive(bad);
        const CcsLts m = ccs_to_lts(*bad);
        std::cout << "== CCS BAD := coin.(coffee.0 + tea.BAD)\n";
        for (size_t q = 0; q < m.states.size(); ++q) std::cout << "  state " << q << ": " << m.states[q] << '\n';
        print_set("never deadlocks  inv(<->tt)", holds(m.lts, {inv(0, F::LDIAM(Act(true), TT))}), m.initial);
        print_set("may deadlock     pos([-]ff)", holds(m.lts, {pos(0, F::LBOX(Act(true), FF))}), m.initial);
    }
    return 0;
}
