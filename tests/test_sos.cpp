// Tests of the small-step semantics of the extended While language (mdf/sos.hpp):
// a textbook derivation, agreement with the interpreter on many programs and
// stores, and the configuration graph as an HML LTS.
#include <iostream>
#include <set>
#include <string>

#include "mdf/mdf.hpp"
#include "mdf/program_graph.hpp"
#include "mdf/sos.hpp"
#include "programs.hpp"

using namespace mdf;
using F = hml_formula;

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

const Expr x = Var(1), y = Var(2);

void collect_while_labels(const IdxStm& s, std::set<nat>& out) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Concat>(&n)) {
        collect_while_labels(p->first, out);
        collect_while_labels(p->second, out);
    } else if (auto p = std::get_if<IdxStm::Ifte>(&n)) {
        collect_while_labels(p->then_branch, out);
        collect_while_labels(p->else_branch, out);
    } else if (auto p = std::get_if<IdxStm::While>(&n)) {
        out.insert(p->label);
        collect_while_labels(p->body, out);
    }
}

void test_factorial_derivation() {
    // y := 1; while x >= 2 do (y := y*x; x := x-1), from x = 3
    const Program p(assign(2, Nat(1)) >> While(x >= Nat(2), assign(2, y * x) >> assign(1, x - Nat(1))));
    const sos::Derivation d = sos::derive(p, {{1, Number(3)}});
    std::string rules;
    for (const auto& s : d.steps) rules += s.rule + " ";
    check(rules == "ass while if-tt ass ass while if-tt ass ass while if-ff skip ", "factorial rules: " + rules);
    check(d.terminated && d.admissible == 1, "factorial terminates, admissible");
    check(d.configs.back().store == Store{{1, Number(1)}, {2, Number(6)}}, "factorial: x = 1, y = 6");
    check(d.steps[3].action == "x2:=x2*x1" && d.steps[3].label == 2, "step 4 is [ass]^2 y:=y*x");
    check(d.steps[10].action == "!(x1>=2)" && d.steps[10].label == 1, "step 11 is the loop exit test at label 1");
}

void test_agreement_with_interpreter() {
    std::vector<Stm> programs;
    for (auto& [name, s] : examples::all()) programs.push_back(s);
    const Expr a = Var(3), b = Var(4);
    programs.push_back(assign(1, Int(2)) >> assign(2, Int(1)) >> assign(3, Int(0)) >>
                       While(a <= Int(4), assign(2, (y + x / y) / Int(2)) >> assign(3, a + Int(1))));  // Newton
    programs.push_back(assign(1, Rat(-1, 2)) >> assign(2, asin(x * Int(4))) >> assign(3, log(x + Rat(1, 2))));
    programs.push_back(se(sqrt(x) >= Real(1.5), assign(2, Int(1) / (x - Int(4))), assign(2, tan(Pi() / Int(2)))));
    programs.push_back(While(x >= Int(1), assign(1, x - Int(1) - Int(0) * (Int(1) / (x - Int(1))))));
    programs.push_back(assign(3, pow(x, Rat(1, 2)) + atan2(y, b)) >> assign(4, fact(a)));

    const std::vector<Store> stores = {
        {},
        {{1, Number(3)}, {2, Number(2)}, {3, Number(4)}, {4, Number(1)}, {5, Number(2)}, {6, Number(2)}},
        {{1, Number(-4)}, {2, Number(0)}, {3, Number::real(0.5)}, {4, Number(Rational(BigInt(7), BigInt(2)))}},
        {{1, Number::real(9.0)}, {2, Number(-1)}, {4, Number(0)}, {5, Number(5)}, {6, Number(-3)}, {11, Number(1)}},
    };
    int compared = 0;
    for (const Stm& s : programs) {
        const Program p(s);
        std::set<nat> whiles;
        collect_while_labels(p.labelled(), whiles);
        for (const Store& sigma : stores) {
            RunOptions opt;
            opt.fuel = 2000;
            const Execution ex = run(p, sigma, opt);
            const sos::Derivation d = sos::derive(p, sigma, 10000);
            if (!ex.terminated || !d.terminated) {
                check(ex.terminated == d.terminated, "both diverge (within their budgets) or neither");
                continue;
            }
            ++compared;
            check(d.configs.back().store == ex.store, "same final store: " + show(s));
            check(d.admissible == ex.admissible, "same admissibility: " + show(s));
            nat inadmissible = 0, block_steps = 0;
            for (const sos::Step& st : d.steps) {
                if (!st.admissible) ++inadmissible;
                const bool unfold = st.rule == "while";
                const bool loop_exit_skip = st.rule == "skip" && whiles.count(st.label);
                if (!unfold && !loop_exit_skip) ++block_steps;
            }
            check(inadmissible == ex.inadmissible_steps, "same number of inadmissible steps: " + show(s));
            check(block_steps == ex.steps, "same blocks executed: " + show(s));
        }
    }
    check(compared >= 50, "enough terminating runs compared: " + std::to_string(compared));
}

void test_configuration_lts() {
    {
        const Program p(assign(2, Nat(1)) >> While(x >= Nat(2), assign(2, y * x) >> assign(1, x - Nat(1))));
        const auto g = sos::configuration_lts(p, {{1, Number(3)}});
        check(g.complete && g.states.size() == 13 && g.lts.R.size() == 12, "factorial: a path of 13 configurations");
        check(holds(g.lts, F::LBOX(Act(true), F::FALSEHOOD())) == ResultSet{12}, "only the last one is final");
        check(holds(g.lts, {even(0, F::LBOX(Act(true), F::FALSEHOOD()))}).count(0), "terminates");
        check(sos::inadmissible_actions(g.lts).empty(), "no inadmissible step");
    }
    {
        // x1 := -4; x2 := sqrt(x1); x3 := x2 + 1
        const Program p(assign(1, Int(-4)) >> assign(2, sqrt(x)) >> assign(3, y + Int(1)));
        const auto g = sos::configuration_lts(p);
        const StringSet bad = sos::inadmissible_actions(g.lts);
        check(bad == StringSet{"x2:=sqrt(x1) [inadmissible]"}, "the inadmissible step is marked");
        check(!holds(g.lts, {inv(0, F::LBOX(bad, F::FALSEHOOD()))}).count(0), "inv([bad]ff) fails initially");
        check(holds(g.lts, {pos(0, F::LDIAM(bad, F{}))}).count(0), "pos(<bad>tt) holds initially");
        check(holds(g.lts, {inv(0, F::LBOX(bad, F::FALSEHOOD()))}).count(2), "after the bad step, inv holds");
    }
    {
        // while true do skip: finitely many configurations, a cycle
        const auto g = sos::configuration_lts(Program(While(tt(), dskip())));
        check(g.complete && g.states.size() == 3, "while true do skip: 3 configurations");
        check(!holds(g.lts, {even(0, F::LBOX(Act(true), F::FALSEHOOD()))}).count(0), "never terminates");
        check(holds(g.lts, {inv(0, F::LDIAM(Act(true), F{}))}).count(0), "always has a next step");
    }
    {
        // x := 0; while true do x := x + 1: infinitely many configurations
        const auto g = sos::configuration_lts(Program(assign(1, Int(0)) >> While(tt(), assign(1, x + Int(1)))), {}, 50);
        check(!g.complete && g.states.size() >= 50, "infinite state space: exploration bounded");
    }
}

}  // namespace

int main() {
    test_factorial_derivation();
    test_agreement_with_interpreter();
    test_configuration_lts();
    std::cout << checks - failures << '/' << checks << " small-step checks passed\n";
    return failures == 0 ? 0 : 1;
}
