// formallogic -- example: While functions in components, deployed in ambients,
// verified against their interval contracts and compiled to finite-control
// mobile ambients with Multi-CCS locks and FRA-style registers.
// GNU GPL v3 or later (see COPYING).
#include <iostream>
#include <set>

#include <hml/hml.h>

#include "ambient/architecture.hpp"
#include "mdf/program_graph.hpp"

using namespace amb;
using namespace amb::arch;
using mdf::Int;
using mdf::Number;
using mdf::Rational;
using mdf::Var;
using mdf::absint::Interval;

static void print_lts_summary(const char* what, const LTS& lts, std::size_t states, bool complete) {
    std::set<size_t> has_succ;
    for (const Rel& r : lts.R) has_succ.insert(r.src);
    std::cout << what << ": " << states << " states, " << lts.R.size() << " transitions, " << (states - has_succ.size())
              << " final" << (complete ? "" : " (bound reached)") << "\n";
}

int main() {
    // ------------------------------------------------------------------ the architecture
    //   Bank (location):  Teller.deposit(amount), Auditor.fee()  share Bank.balance
    //   Rates (location): Fx.convert(v): exchange through a remote call
    Architecture a;
    a.location("Bank");
    a.location("Rates");
    const nat balance = a.variable("Bank", "balance", Number(100), Interval::at_least(Rational(0)));

    a.component("Fx", "Rates");
    const nat v = a.local("Fx", "v");
    Api fx;
    fx.input(v, Interval::closed(Rational(0), Rational(1000))).returns(Interval::at_least(Rational(0)));
    a.define("Fx", Function{"convert", {v}, skip(), Var(v) * mdf::Rat(9, 10), fx});

    a.component("Teller", "Bank");
    const nat amount = a.local("Teller", "amount");
    const nat eur = a.local("Teller", "eur");
    const nat old = a.local("Teller", "old");
    Api teller;
    teller.input(amount, Interval::closed(Rational(0), Rational(1000)));
    // eur := Fx.convert(amount); old := balance; balance := old + eur   (a read-modify-write)
    a.define("Teller", Function{"deposit", {amount},
                                seq({call(eur, "Fx", "convert", {Var(amount)}), arch::assign(old, Var(balance)),
                                     arch::assign(balance, Var(old) + Var(eur))}),
                                Var(balance), teller});

    a.component("Auditor", "Bank");
    const nat b = a.local("Auditor", "b");
    // if balance >= 11 then b := balance; balance := b - 10
    // (>= 11 rather than >= 10: balance may hold a real, and the interval domain
    //  rounds outward, so b - 10 >= 0 is provable only with some slack)
    a.define("Auditor", Function{"fee", {},
                                 ite(mdf::ge(Var(balance), Int(11)),
                                     seq({arch::assign(b, Var(balance)), arch::assign(balance, Var(b) - Int(10))}), skip()),
                                 std::nullopt, {}});

    a.client("alice", "Teller", "deposit");
    a.client("audit", "Auditor", "fee");
    const nat answer = *a.clients()[0].result;

    std::cout << "== races (only inside a location)\n";
    for (const Race& r : a.races())
        std::cout << "  " << r.location << ": " << a.registers()[r.var].name << " between " << r.first << " and "
                  << r.second << (r.write_write ? " (write/write)" : " (read/write)") << "\n";


    for (SyncPolicy policy : {SyncPolicy::none, SyncPolicy::automatic}) {
        const bool sync = policy == SyncPolicy::automatic;
        std::cout << "\n== compiled with SyncPolicy::" << (sync ? "automatic" : "none") << "\n";
        Compiled c = a.compile({policy});
        std::cout << "  contracts (assume-guarantee, interval abstract interpretation):\n";
        for (const auto& rep : c.reports) std::cout << "  " << rep.to_string();
        for (const auto& n : c.notes) std::cout << "  note: " << n << "\n";
        std::cout << "  finite control: " << (c.control.ok ? "yes" : "no") << ", at most " << c.control.ambient_bound
                  << " active ambients\n";
        const Naming names = c.regs.naming();
        if (sync) {
            std::cout << "  system: " << show(c.system, names) << "\n";
            for (const auto& [k, d] : c.defs) std::cout << "    " << k << " = " << show(d, names) << "\n";
        }
        auto sym = symbolic_lts(c.system, c.defs, c.regs);
        print_lts_summary("  symbolic LTS (any input)", sym.lts, sym.states.size(), sym.complete);
        for (int input : {50, 2000}) {
            auto con = concrete_lts(c.system, c.defs, c.regs, {Number(input)});
            print_lts_summary(("  concrete LTS, deposit " + std::to_string(input)).c_str(), con.lts, con.states.size(),
                              con.complete);
            std::set<std::string> finals;
            std::set<size_t> has_succ;
            for (const Rel& r : con.lts.R) has_succ.insert(r.src);
            for (size_t q = 0; q < con.states.size(); ++q)
                if (!has_succ.contains(q)) {
                    const auto& s = con.states[q]->store;
                    finals.insert("balance=" + (s.contains(balance) ? s.at(balance).to_string() : "?") +
                                  " answer=" + (s.contains(answer) ? s.at(answer).to_string() : "none"));
                }
            for (const auto& f : finals) std::cout << "    final: " << f << "\n";
            bool aborted = false;
            for (const auto& act : con.lts.A) aborted = aborted || act.find("@abort:") != std::string::npos;
            if (aborted) std::cout << "    (computation aborted: input outside the contract)\n";
        }
    }
    return 0;
}
