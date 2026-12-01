// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Runs the four analyses on every example program twice:
//   * faithful  (namespace mdf):        the Matita definitions, iterated to a fixed point;
//   * corrected (namespace mdf::fixed): textbook monotone frameworks, least fixed point.
// It prints a summary table, then for each pair the corrected solution and the
// labels where the faithful result (read as sets) differs from it.
//
//   compare                 summary + details for every program and analysis
//   compare --summary       summary table only
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>

#include "programs.hpp"

using namespace mdf;

namespace {

struct Row {
    std::string verdict;
    std::string details;
};

template <class A, class Faithful, class Fixed>
Row compare(const Program& p, Faithful faithful_solve, Fixed fixed_framework) {
    const FixpointResult<A> faithful = faithful_solve(p, 10000);
    const fixed::Framework<A> fw = fixed_framework(p);
    const fixed::Result<A> naive = fixed::solve_naive(fw);
    const fixed::Result<A> work = fixed::solve_worklist(fw);

    std::ostringstream os;
    os << "  corrected: least fixed point after " << naive.iterations << " naive steps ("
       << (naive.solution == work.solution ? "worklist agrees" : "WORKLIST DISAGREES") << ")\n";
    print_solution(os, work.solution);

    Row row;
    if (!faithful.converged) {
        os << "  faithful:  NOT converged after " << faithful.iterations << " steps\n";
        row.verdict = "faithful does not converge";
    } else {
        int diffs = 0;
        std::ostringstream d;
        for (std::size_t l = 0; l < work.solution.size(); ++l) {
            const auto fe = l < faithful.state.size() ? to_set(faithful.state[l].first) : fixed::Set<A>{};
            const auto fx = l < faithful.state.size() ? to_set(faithful.state[l].second) : fixed::Set<A>{};
            if (fe != work.solution[l].entry) {
                ++diffs;
                d << "    " << l << " entry: faithful " << fe << "  corrected " << work.solution[l].entry << '\n';
            }
            if (fx != work.solution[l].exit) {
                ++diffs;
                d << "    " << l << " exit:  faithful " << fx << "  corrected " << work.solution[l].exit << '\n';
            }
        }
        os << "  faithful:  converged after " << faithful.iterations << " steps; ";
        if (diffs == 0) {
            os << "same sets as the corrected solution\n";
            row.verdict = "same";
        } else {
            os << diffs << " differing sets:\n" << d.str();
            row.verdict = std::to_string(diffs) + " sets differ";
        }
    }
    row.details = os.str();
    return row;
}

}  // namespace

int main(int argc, char** argv) {
    const bool summary_only = argc > 1 && std::string(argv[1]) == "--summary";
    const char* names[] = {"AE", "RD", "VB", "LV"};

    std::ostringstream details;
    std::cout << "Faithful port (mdf) vs corrected analyses (mdf::fixed), compared as sets at the fixed point\n\n";
    std::cout << std::left << std::setw(17) << "program";
    for (const char* n : names) std::cout << std::setw(28) << n;
    std::cout << '\n';

    for (const auto& [name, stm] : examples::all()) {
        const Program p(stm);
        const Row rows[] = {
            compare<Expr>(p, [](const Program& q, nat m) { return solve_AE(q, m); }, fixed::AE),
            compare<RDef>(p, [](const Program& q, nat m) { return solve_RD(q, m); }, fixed::RD),
            compare<Expr>(p, [](const Program& q, nat m) { return solve_VB(q, m); }, fixed::VB),
            compare<nat>(p, [](const Program& q, nat m) { return solve_LV(q, m); }, fixed::LV),
        };
        std::cout << std::setw(17) << name;
        for (int k = 0; k < 4; ++k) {
            std::cout << std::setw(28) << rows[k].verdict;
            details << "== " << names[k] << ' ' << name << '\n' << rows[k].details << '\n';
        }
        std::cout << '\n';
    }
    if (!summary_only) std::cout << '\n' << details.str();
    return 0;
}
