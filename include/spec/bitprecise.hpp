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
//  * IC3 / property-directed reachability (Bradley, VMCAI 2011), as IC3ref, Bradley's reference
//    implementation on minisat: it builds an inductive invariant frame by frame and proves
//    unreachability without unrolling, so it does not need the recurrence diameter.
//
// All three read one AIGER 1.9 transition system (latches: the state and the data; inputs: the
// step and the values it writes; invariant constraints: the step is allowed and its data fits).
// BMC and k-induction run in parallel threads, each on its own incremental solver; IC3 runs in a
// child process (IC3ref is not stoppable from outside); further threads run differently configured
// BMC solvers on the same question (a portfolio, as ManySAT, Hamadi, Jabbour and Sais 2009); the
// first conclusive answer stops the others.
//
// A step's conditions are linear: each is scaled to integer coefficients and evaluated exactly, in a
// word wide enough that the sum cannot overflow; so the arithmetic of the conditions is that of
// the rationals, on values that are machine values.  A floating-point variable is a binary64 word
// (or binary32), finite (a range's ∞ is the largest finite value); SymFPU (Brain, Schanda and Sun,
// CAV 2019) unpacks it, in the circuit, to its exact value times a power of two -- so `x == 0.1` has
// no solution, 0.1 being no binary64 value.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "spec/declare.hpp"
#include "mdf/program.hpp"
#include <functional>
#include <optional>

namespace spec::bitprecise {

struct Options {
    unsigned bits = 64;              ///< the machine word of an INTEGER
    std::size_t max_depth = 64;      ///< the longest run (BMC) and the largest k (induction) tried
    unsigned threads = 2;            ///< BMC, k-induction, then BMC portfolio variants (0: IC3 alone)
    bool ic3 = true;                 ///< also run IC3 (a child process)
    bool certify = true;             ///< check every answer (see Result::certified)
    /// seconds for the whole decision -- every engine, IC3 included, and the certificates; 0: none.
    /// When it is spent the engines stop, and the answer is unknown
    double timeout = 60.0;
    std::map<std::string, Interval> ranges;  ///< the variables' ranges (∞ ↦ the word's limits)
    std::set<std::string> reals;     ///< variables that are floating point (finite binary64, or binary32)
    unsigned float_bits = 64;        ///< 64: binary64, 32: binary32
};

struct Result {
    enum class Answer { satisfiable, unsatisfiable, unknown } answer = Answer::unknown;
    std::vector<std::size_t> trace;                        ///< letters of an accepted run
    std::vector<std::map<std::string, long long>> values;  ///< the integers after each step
    std::vector<std::map<std::string, double>> real_values;  ///< the floating-point data after each step
    std::size_t depth = 0;   ///< the run's length, or the k of the induction
    std::string engine;      ///< which engine answered
    std::string reason;
    /// the answer checked independently of the engine that gave it: an unsatisfiable one by its
    /// LRAT proofs, checked by spec/lrat.hpp -- k-induction's base and step as BMC and the step's
    /// solver derive them (in memory, no second solve), IC3's inductive invariant by three proofs
    /// (initiation, consecution, safety) --; a satisfiable one by replaying its run on the graph
    /// with exact arithmetic.  An answer that fails its check is unknown.
    bool certified = false;
    std::string certificate;
};

Result decide(const declare::Graph& g, const Options& o = {});

/// An obligation of a function the interval analysis did not prove, asked bit-precisely: can a
/// value at `label` fall outside `required`?  The function's program (spec/mdf) becomes a
/// transition system of 64-bit words -- its control one-hot, each INTEGER variable a latch, each
/// block one step (or none: a stutter) --, its arithmetic exact (+, -, ·, negation, abs, min, max,
/// int64's saturation, the comparisons) in words wide enough not to overflow; the same engines as
/// decide() answer, with the same certificates (LRAT proofs; a counterexample replayed by the
/// interpreter of mdf, from its inputs).  A program with anything else (a DOUBLE, a division, a
/// function, a structured value, an external call) is not encoded: unknown, with the reason.
struct ProgramQuestion {
    const mdf::Program* program = nullptr;
    std::map<mdf::nat, Interval> inputs;  ///< the variables given at the start: their ranges
    std::map<mdf::nat, Interval> havoc;   ///< written by others at any time: any value of their range at each step
    std::set<mdf::nat> words;             ///< the INTEGER variables (64-bit words)
    mdf::nat label = 0;
    std::optional<mdf::nat> var;          ///< an assignment's obligation: the value stored at `label`
    std::optional<mdf::Expr> operand;     ///< an operation's: the exact value of this expression there
    Interval required;
    std::function<std::string(mdf::nat)> name;  ///< for the counterexample
};
Result decide_program(const ProgramQuestion& q, const Options& o = {});

}  // namespace spec::bitprecise
