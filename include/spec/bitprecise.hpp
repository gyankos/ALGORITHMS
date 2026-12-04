// formallogic -- bit-precise decision of a requirements' graph with machine data.
//
// The graph of the requirements (spec/declare.hpp) is finite; with machine integers the data is
// finite too (an INTEGER is a two's-complement word, ∞ in a range its maximum, -∞ its minimum), so
// whether some run is accepted with consistent data is decidable.  The question is a reachability
// one, answered by SAT on CaDiCaL:
//
//  * bounded model checking (Biere, Cimatti, Clarke, Zhu, TACAS 1999): the graph and the data
//    unrolled k steps, the state accepting at step k; satisfiable gives a run and its values;
//  * k-induction (Sheeran, Singh, Stålmarck, FMCAD 2000): no accepting state within k steps of the
//    initial one (the base, from BMC), and no path of k + 1 pairwise distinct configurations whose
//    first k are not accepting and whose last is (the step): then none is ever reached.  With the
//    distinctness ("simple path") constraint it is complete on a finite system, the k needed being
//    at most its recurrence diameter -- possibly huge with 64-bit data.
//
// The two run in parallel threads, each on its own incremental solver; further threads run
// differently configured BMC solvers on the same question (a portfolio, as ManySAT, Hamadi, Jabbour
// and Sais 2009); the first conclusive answer stops the others.
//
// A step's conditions are linear: each is scaled to integer coefficients and evaluated exactly, in a
// word wide enough that the sum cannot overflow; so the arithmetic of the conditions is that of
// the integers, on values that are machine words.  Floating-point data is not bit-blasted here
// (IEEE-754 circuits, as SymFPU builds them, are the way): a graph with real data is answered
// unknown.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "spec/declare.hpp"

namespace spec::bitprecise {

struct Options {
    unsigned bits = 64;              ///< the machine word of an INTEGER
    std::size_t max_depth = 64;      ///< the longest run (BMC) and the largest k (induction) tried
    unsigned threads = 2;            ///< BMC, k-induction, then BMC portfolio variants
    std::map<std::string, Interval> ranges;  ///< the variables' ranges (∞ ↦ the word's limits)
    std::set<std::string> reals;     ///< variables that are not integers (then: unknown)
};

struct Result {
    enum class Answer { satisfiable, unsatisfiable, unknown } answer = Answer::unknown;
    std::vector<std::size_t> trace;                        ///< letters of an accepted run
    std::vector<std::map<std::string, long long>> values;  ///< the data after each step
    std::size_t depth = 0;   ///< the run's length, or the k of the induction
    std::string engine;      ///< which engine answered
    std::string reason;
};

Result decide(const declare::Graph& g, const Options& o = {});

}  // namespace spec::bitprecise
