// formallogic -- the Reducer: are the requirements satisfiable together, and what do they reduce to?
//
// After Bergami's DECLAREd and its Reducer (Logics 2024): polynomial-time equational rewriting of
// Declare that finds "temporal short-circuits" (clauses that, together, force an activity to be
// absent, or contradict each other), extended here in three directions.
//
//  * Modulo theories.  An atom is an activity with a condition on its step's data (Declare's
//    `where`), or a condition on the configuration ({ c } in HML).  The rules no longer assume that
//    two different atoms never hold at once (DECLAREd's non-simultaneity axiom): they ask the theory
//    whether two atoms can hold at the same position (compatible) and whether one entails the other
//    (implies).  Linear conditions are decided exactly by convex polyhedra, or, more cheaply, by
//    their interval abstraction (the Galois connection between sets of stores and boxes): an
//    over-approximation of compatibility and an under-approximation of implication, both sound.
//    The variables' ranges (the contracts) are part of the theory.
//  * Poly-DECLARE.  A step may have several constituents, each with its own data: steps of any
//    activities may happen together, and a precedence is not released by a target in the same
//    step.  So no short-circuit of DECLAREd applies -- each rests on non-simultaneity -- and with
//    `polyadic` none is applied, whatever their data, and nothing is derived: only the blatant
//    contradictions are reported (a requirement and its negation: Existence(a) and Absence(a)),
//    the rest is left to the requirements' graph.  Not applied:
//      - ChainResponse(a, b) ∧ ChainResponse(a, c) ⇒ Absence(a);
//      - a cycle of Responses ⇒ its atoms absent;
//      - Precedence(a, b) is true when every b is an a;
//      - Init(a) ∧ Init(b) ⇒ ⊥, End(a) ∧ End(b) ⇒ ⊥.
//    In the monadic reading, besides these, what is pure LTLf: absences propagating backwards through
//    Response, ChainResponse, AltResponse and RespExistence and forwards through Precedence,
//    presences the other way, ChainResponse cycles, AltResponse(a, b) with every a a b, Choice,
//    NotCoExistence and NotSuccession with a response.  A cycle of Precedences forces its atoms
//    absent in Poly-DECLARE always (the activation must come strictly before), and in the monadic
//    reading when some edge's atoms cannot share a step.
//  * Generic LTLf.  Users write HML and Declare clauses, as in the rest of the language; the
//    Reducer reads them on a run (a finite trace), as LTLf: always = G, eventually = F,
//    <a> φ = a ∧ X φ, [a] φ = ¬a ∨ X̃ φ, <-> = X, [-] = X̃, { c } = a condition on the position.  The
//    shapes of Declare templates are recognised; every other formula is simplified by what the
//    rules found (an absent atom is false at every position), and kept.
//
// The rewriting is polynomial: each rule removes a clause or makes an atom absent or present, at
// most once, and the theory is asked O(atoms²) questions (each, with polyhedra, a Fourier-Motzkin
// elimination over the variables of two conditions; with intervals, linear).  What it cannot decide
// it leaves to `decide`, which builds the graph of what remains (LTLf → HML → automaton) and looks
// for a run whose data is consistent along it.
//
// Reading the requirements on one run is sound for showing them unsatisfiable: a system whose every
// run satisfies an always, a box, an eventually (on every path) or a Declare clause has each of its
// runs satisfy the formula read on the run.  The existential ones (a diamond, possibly) each need some
// run: each is checked with the universal ones, one at a time.  Equation variables are not read.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "spec/ltlf.hpp"
#include "spec/spec.hpp"

namespace spec::reducer {

/// A proposition of LTLf modulo the data: a step (its activity, and a condition on the
/// configuration it leads to) or a condition on the configuration at the position.
struct Atom {
    bool state = false;
    ActionSpec action;          ///< a step
    std::optional<Cond> where;  ///< a step: on the configuration after it; a state: the condition
    std::string to_string() const;
};

struct Options {
    bool polyadic = false;   ///< Poly-DECLARE: steps of several constituents
    bool intervals = false;  ///< decide the data by the interval abstraction instead of polyhedra
    /// the variables' ranges (Target::to_string ↦ range), part of the theory
    std::map<std::string, Interval> ranges;
    /// decide with machine data (spec/bitprecise.hpp): integers as two's-complement words, ∞ their
    /// limits; exact, by bounded model checking and k-induction on CaDiCaL, in `threads` threads
    /// (0: IC3 alone), and IC3 (IC3ref) in a child process
    bool machine = false;
    unsigned machine_bits = 64;
    unsigned float_bits = 64;     ///< a DOUBLE in machine mode: binary64 (or 32: binary32)
    unsigned threads = 2;
    bool ic3 = true;
    double timeout = 60.0;        ///< machine mode: seconds for a decision, every engine and certificate (0: none)
    std::set<std::string> reals;  ///< variables that are floating point (machine mode: finite binary64)
};

enum class Verdict { unsatisfiable, valid, reduced };

struct Result {
    Verdict verdict = Verdict::reduced;
    std::vector<Hml> requirements;     ///< what they reduce to (HML and Declare, as users write them)
    std::vector<std::string> log;      ///< the short-circuits found, in order
    std::size_t atoms = 0, before = 0, after = 0, theory_questions = 0;
    bool polyadic = false;             ///< read as Poly-DECLARE (no short-circuit rule)
    std::string to_string() const;
};

/// Reduce the requirements (each a conjunct: HML or a Declare clause), in polynomial time.
Result reduce(const std::vector<Hml>& requirements, const Options& options = {});

enum class Decision { satisfiable, unsatisfiable, unknown };

struct Decided {
    Decision decision = Decision::unknown;
    Result reduction;
    std::vector<std::string> witness;  ///< a run satisfying them all (with its data), if found
    std::string reason;
    std::string to_string() const;
};

/// Reduce, then decide what remains: the graph of the remaining requirements (states up to
/// max_states); no accepting run: unsatisfiable; a run whose data is consistent along it (length up
/// to max_length): satisfiable.  When the conditions of every step constrain only the data the
/// step writes, every run of the graph is consistent, and the answer is exact.  Otherwise a run of the
/// graph may need data no run has (a value kept from an earlier step), and not finding one up to
/// max_length leaves the answer unknown: with unbounded data (exact rationals, unbounded integers),
/// LTLf modulo theories is only semi-decidable (a counter machine can be written with two
/// variables).  Over finite domains (bounded integers, machine integers, IEEE floats) the product of
/// the graph and the data is finite and the question decidable, PSPACE-hard in the bits: by a
/// bit-precise search (bounded model checking, k-induction), which this function does not do.
Decided decide(const std::vector<Hml>& requirements, const Options& options = {},
               const std::vector<Equation>& equations = {}, std::size_t max_states = 20000,
               std::size_t max_length = 12);

/// Whether two sets of requirements hold on the same runs (each read on a run, as LTLf; the graph
/// of a ∧ ¬b and of b ∧ ¬a has no accepted run).  nullopt: one of them is not read on a run (an
/// existential or branching formula, an equation variable, a condition on the configuration).
/// The self-check of the reduction (tests/test_reducer.cpp).
std::optional<bool> equivalent(const std::vector<Hml>& a, const std::vector<Hml>& b, const Options& options = {},
                               std::size_t max_states = 20000);

/// The options of a specification: Poly-DECLARE if it says so, and its variables' ranges.
Options options_of(const Specification& s);

}  // namespace spec::reducer
