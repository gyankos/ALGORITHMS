// Tests for the bridge: While programs and CCS terms as LTSs checked with HML.
// Expected values worked out by hand.
#include <iostream>
#include <sstream>
#include <string>

#include <ccs/to_lts.h>

#include "mdf/program_graph.hpp"
#include "mdf/print.hpp"

using namespace mdf;
using F = hml_formula;

namespace {

int failures = 0;
int checks = 0;

std::string show_set(const ResultSet& s) {
    std::ostringstream os;
    os << '{';
    bool first = true;
    for (size_t x : s) {
        os << (first ? "" : ",") << x;
        first = false;
    }
    return os.str() + '}';
}

void expect(const char* what, const ResultSet& got, const ResultSet& expected) {
    ++checks;
    if (got != expected) {
        ++failures;
        std::cerr << "FAIL " << what << ": got " << show_set(got) << ", expected " << show_set(expected) << '\n';
    }
}

void expect_eq(const char* what, const std::string& got, const std::string& expected) {
    ++checks;
    if (got != expected) {
        ++failures;
        std::cerr << "FAIL " << what << ":\n  got      " << got << "\n  expected " << expected << '\n';
    }
}

std::string steps_string(const ProgramGraph& g) {
    std::ostringstream os;
    for (const auto& s : g.steps()) os << s.src << ' ' << s.action << ' ' << s.dst << "; ";
    return os.str();
}

const F tt{};
const F ff = F::FALSEHOOD();
constexpr nat x = 1, y = 2, z = 3, a = 3, b = 4;

void test_rendering() {
    expect_eq("to_source expr", to_source((Var(1) + Var(4)) * (Var(2) - Nat(1))), "(x1+x4)*(x2-1)");
    expect_eq("to_source bexpr", to_source(!(Var(1) >= Nat(0)) && (Var(2) <= Var(3))), "!(x1>=0)&&x2<=x3");
    expect_eq("fact RD", fact_string(RDef{2, LabelExt::lnat(5)}) + " " + fact_string(RDef{2, LabelExt::wat()}),
              "x2@5 x2@?");
}

// Nielson, Nielson & Hankin, Example 2.11 (= profe_2 of LVan.ma), labels from 0:
// [x:=2]0; [y:=4]1; [x:=1]2; (if [y>=x]3 then [z:=y]4 else [z:=y*y]5); [x:=z]6
void test_live_variables_graph() {
    const Program p(assign(x, Nat(2)) >> (assign(y, Nat(4)) >> (assign(x, Nat(1)) >>
                    (se(Var(y) >= Var(x), assign(z, Var(y)), assign(z, Var(y) * Var(y))) >> assign(x, Var(z))))));
    ProgramGraph g(p);
    expect_eq("profe_2 steps", steps_string(g),
              // flow order of the original fflow: inner statements first
              "3 x2>=x1 4; 3 !(x2>=x1) 5; 4 x3:=x2 6; 5 x3:=x2*x2 6; 2 x1:=1 3; 1 x2:=4 2; 0 x1:=2 1; "
              "6 x1:=x3 7; ");
    ++checks;
    if (g.initial() != 0 || g.end() != 7) {
        ++failures;
        std::cerr << "FAIL profe_2 initial/end\n";
    }
    const StringSet C = g.control_actions();
    expect("profe_2 terminated = [C]ff", holds(g.lts(), F::LBOX(C, ff)), {7});
    expect("profe_2 always terminates", holds(g.lts(), {even(0, F::LBOX(C, ff), C)}), {0, 1, 2, 3, 4, 5, 6, 7});

    // Dead stores: an assignment to v at state l whose v is not live after it.
    g.annotate("LV", fixed::solve_LV(p).solution);
    std::vector<F> dead;
    for (nat v : {x, y, z})
        dead.push_back(F::AND(F::LDIAM(g.assignments_to(v), tt),
                              F::BOX(ProgramGraph::fact_action("LV", "exit", fact_string(v)), ff)));
    expect("profe_2 dead stores", holds(g.lts(), any_of(dead)), {0, 6});
    // Annotations are self-loops: they do not change the control-only temporal properties.
    expect("profe_2 always terminates (annotated)", holds(g.lts(), {even(0, F::LBOX(C, ff), C)}),
           {0, 1, 2, 3, 4, 5, 6, 7});
    // ...whereas ranging over all actions they would: every annotated state now has a move.
    expect("profe_2 [-]ff with annotations", holds(g.lts(), F::LBOX(Act(true), ff)), {7});
}

// maggio24_2012: While x1 >= x4-x5 do (if x4 >= x5 then x1 := (x4-x5)*x1 else x1 := (x4-x5)*x1)
void test_loop_graph() {
    const Expr v1 = Var(1), v4 = Var(4), v5 = Var(5);
    const Program p(While(v1 >= v4 - v5, se(v4 >= v5, assign(1, (v4 - v5) * v1), assign(1, (v4 - v5) * v1))));
    const ProgramGraph g(p);
    expect_eq("loop steps", steps_string(g),
              "1 x4>=x5 2; 1 !(x4>=x5) 3; 0 x1>=x4-x5 1; 2 x1:=(x4-x5)*x1 0; 3 x1:=(x4-x5)*x1 0; "
              "0 !(x1>=x4-x5) 4; ");
    const StringSet C = g.control_actions();
    expect("loop may terminate", holds(g.lts(), {pos(0, F::LBOX(C, ff), C)}), {0, 1, 2, 3, 4});
    expect("loop must terminate (graph has a cycle)", holds(g.lts(), {even(0, F::LBOX(C, ff), C)}), {4});
    expect("loop: tests", holds(g.lts(), F::LDIAM(g.tests(), tt)), {0, 1});
}

// Nielson, Nielson & Hankin, Example 2.5 (AE):
// [x:=a+b]0; [y:=a*b]1; while [y>=a+b]2 do ([a:=a+1]3; [x:=a+b]4)
void test_available_expressions_graph() {
    const Expr va = Var(a), vb = Var(b), vy = Var(y);
    const Program p(assign(x, va + vb) >> assign(y, va * vb) >>
                    While(vy >= va + vb, assign(a, va + Nat(1)) >> assign(x, va + vb)));
    ProgramGraph g(p);
    g.annotate("AE", fixed::solve_AE(p).solution);
    const StringSet C = g.control_actions();
    // Whenever the loop test is evaluated, a+b is already available.
    const F test_has_ab = F::OR(F::LBOX(g.tests(), ff),
                                F::DIAM(ProgramGraph::fact_action("AE", "entry", "x3+x4"), tt));
    expect("AE: a+b available at every reachable test", holds(g.lts(), {inv(0, test_has_ab, C)}), {0, 1, 2, 3, 4, 5});
    // a*b is not: it is killed by a:=a+1.
    const F test_has_atb = F::OR(F::LBOX(g.tests(), ff),
                                 F::DIAM(ProgramGraph::fact_action("AE", "entry", "x3*x4"), tt));
    expect("AE: a*b not available at the test", holds(g.lts(), {inv(0, test_has_atb, C)}), {5});
}

void test_ccs() {
    const act coin("coin"), coffee("coffee"), tea("tea");
    // VM := coin.(coffee.VM + tea.VM)
    auto vm_body = ccs::pref(coin, ccs::sum({ccs::pref(coffee, nullptr), ccs::pref(tea, nullptr)}));
    auto vm = ccs::cons(act("VM"), vm_body);
    vm_body->set_recursive(vm);
    const CcsLts m = ccs_to_lts(*vm);
    expect("VM states", m.lts.Q, {0, 1});
    expect("VM never deadlocks", holds(m.lts, {inv(0, F::LDIAM(Act(true), tt))}), {0, 1});
    expect("VM: after coin, coffee is possible", holds(m.lts, F::BOX("coin", F::DIAM("coffee", tt))), {0, 1});

    // BAD := coin.(coffee.0 + tea.BAD)
    auto bad_body = ccs::pref(coin, ccs::sum({ccs::pref(coffee, ccs::nil()), ccs::pref(tea, nullptr)}));
    auto bad = ccs::cons(act("BAD"), bad_body);
    bad_body->set_recursive(bad);
    const CcsLts bm = ccs_to_lts(*bad);
    expect("BAD states", bm.lts.Q, {0, 1, 2});
    expect("BAD may deadlock", holds(bm.lts, {pos(0, F::LBOX(Act(true), ff))}), {0, 1, 2});
    expect("BAD never deadlocks?", holds(bm.lts, {inv(0, F::LDIAM(Act(true), tt))}), {});
}

}  // namespace

int main() {
    test_rendering();
    test_live_variables_graph();
    test_loop_graph();
    test_available_expressions_graph();
    test_ccs();
    std::cout << checks - failures << '/' << checks << " bridge checks passed\n";
    return failures == 0 ? 0 : 1;
}
