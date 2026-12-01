// formallogic -- relational operators with tolerance, Galois connections, and
// interval contracts: static verification and guarded execution.
// GNU GPL v3 or later (see COPYING).
#include <iostream>

#include "lattice/lattice.hpp"
#include "mdf/contract.hpp"
#include "mdf/mdf.hpp"

using namespace mdf;
using namespace mdf::absint;

namespace {

Rational Q(long long n, long long d = 1) { return Rational(BigInt(n), BigInt(d)); }

void show_run(const char* what, const GuardedRun& g) {
    std::cout << "  " << what << ": " << status_name(g.status);
    if (!g.message.empty()) std::cout << " (" << g.message << ")";
    if (g.status == GuardedRun::Status::completed) {
        std::cout << (g.runtime_checks ? ", with runtime checks" : ", no runtime checks") << "; ";
        for (const auto& [x, v] : g.execution.store) std::cout << "x" << x << " = " << v.to_string() << "  ";
    }
    std::cout << '\n';
}

}  // namespace

int main() {
    std::cout << "== Relational operators (tolerance 1e-12 when a real is involved)\n";
    for (const auto& [text, b] : {std::pair{"0.1 + 0.2 == 0.3", eq(Real(0.1) + Real(0.2), Real(0.3))},
                                  std::pair{"sin(pi) == 0", eq(sin(Pi()), Int(0))},
                                  std::pair{"1e-17 > 0", gt(Real(1e-17), Int(0))},
                                  std::pair{"1/3 < 0.3333333333333333", lt(Rat(1, 3), Real(0.3333333333333333))},
                                  std::pair{"10^20 < 10^20 + 1 (exact)", lt(Num(Number(BigInt::pow(10, 20))),
                                                                          Num(Number(BigInt::pow(10, 20) + BigInt(1))))}})
        std::cout << "  " << text << ": " << (eval(b, {}).value ? "true" : "false") << '\n';

    std::cout << "\n== The interval Galois connection α ⊣ γ over U = {-1, 0, 1/2, 1, 3}\n";
    const auto g = interval_connection({Q(-1), Q(0), Q(1, 2), Q(1), Q(3)});
    const std::vector<Interval> is{Interval::empty(), Interval::top(), Interval::closed(Q(0), Q(1)),
                                   Interval::open(Q(0), Q(1)), Interval::at_least(Q(1, 2), true), Interval::at_most(Q(0))};
    std::cout << lattice::check_galois(g, g.p_lattice.elements(), is).summary();
    std::cout << "  Galois insertion: " << (lattice::check_insertion(g, is).ok ? "yes" : "no (many intervals have the same γ)") << '\n';

    std::cout << "\n== A contract: kinetic energy and speed\n";
    // x1 mass ∈ (0, 1000], x2 velocity ∈ [-50, 50]
    // x3 := x1 * x2^2 / 2 ∈ [0, 1.3e6];  x4 := sqrt(2 * x3 / x1) ∈ [0, 51]
    const Expr m = Var(1), v = Var(2), E = Var(3);
    const Program energy(assign(3, m * pow(v, Int(2)) / Int(2)) >> assign(4, sqrt(Int(2) * E / m)));
    Contract c;
    c.input(1, Interval::open_closed(Q(0), Q(1000))).input(2, Interval::closed(Q(-50), Q(50)));
    c.bound(3, Interval::closed(Q(0), Q(1300000))).bound(4, Interval::closed(Q(0), Q(51)));
    std::cout << "  " << energy.source() << '\n' << verify(energy, c).to_string();
    std::cout << "  (x4 = |x2| <= 50, but intervals are non-relational: they do not know that x3 and x1 are\n"
                 "   related, so 2*x3/x1 looks unbounded as x1 -> 0; that bound is checked at run time)\n";
    {
        Contract naive = c;
        const Program vv(assign(3, m * v * v / Int(2)));
        std::cout << "  with x1*x2*x2 instead of x1*x2^2: x3 \u2208 "
                  << verify(vv, naive).obligations.front().computed.to_string()
                  << " (the two x2 are not known to be equal)\n";
    }
    show_run("m = 2, v = -3", guarded_run(energy, c, {{1, Number(2)}, {2, Number(-3)}}));
    show_run("m = 0, v = 1", guarded_run(energy, c, {{1, Number(0)}, {2, Number(1)}}));
    show_run("m = 1, v = 60", guarded_run(energy, c, {{1, Number(1)}, {2, Number(60)}}));

    std::cout << "\n== A loop, verified with widening and narrowing\n";
    // x1 ∈ [0, 100] exact; x2 := 0; while x2 < x1 do x2 := x2 + 1/4
    const Program loop(assign(2, Int(0)) >> While(lt(Var(2), Var(1)), assign(2, Var(2) + Rat(1, 4))));
    Contract lc;
    lc.input(1, Interval::closed(Q(0), Q(100)), true).bound(2, Interval::closed(Q(0), Q(101)));
    std::cout << verify(loop, lc).to_string();
    show_run("x1 = 7/2", guarded_run(loop, lc, {{1, Number(Rational(Q(7, 2)))}}));

    std::cout << "\n== A contract that cannot be proven: x3 := 1/x1 with x1 ∈ [-1, 1], x3 ∈ [-10, 10]\n";
    const Program inv(assign(3, Int(1) / Var(1)));
    Contract ic;
    ic.input(1, Interval::closed(Q(-1), Q(1))).bound(3, Interval::closed(Q(-10), Q(10)));
    std::cout << verify(inv, ic).to_string();
    show_run("x1 = 1/2, monitored", guarded_run(inv, ic, {{1, Number(Rational(Q(1, 2)))}}));
    show_run("x1 = 1/20, monitored", guarded_run(inv, ic, {{1, Number(Rational(Q(1, 20)))}}));
    show_run("x1 = 1/2, policy refuse", guarded_run(inv, ic, {{1, Number(Rational(Q(1, 2)))}}, OnUnproven::refuse));
    return 0;
}
