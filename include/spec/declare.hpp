// formallogic -- from declarative requirements to a graph: Declare clauses as
// LTLf (Bergami, GRADES-NDA 2023, Table 1), LTLf as HML with fixpoints (the
// translation T: p ↦ ∨_{a∋p} <a>tt, X φ ↦ <->T(φ), X̃ φ ↦ [-]T(φ),
// φ U ψ ↦ μZ.(T(ψ) ∨ (T(φ) ∧ <->Z)), φ R ψ ↦ νZ.(T(ψ) ∧ (T(φ) ∨ [-]Z))), and
// a system of HML equations as a graph: the states are the formulas still to
// satisfy, the edges the steps (activities, with the atoms of the data
// conditions), the accepting states those where the trace may end.  As in the
// paper, the graph is pruned of the states from which no accepting one is
// reachable, and traces are generated from it by a bounded BFS followed by a
// depth traversal padding simple paths with circuits (MinCoinChange).
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

#include "spec/ltlf.hpp"
#include "spec/polyhedra.hpp"
#include "spec/spec.hpp"

namespace spec::declare {

/// The definitions of the variables: the equations of the specification, and
/// the binders introduced by the translation (fresh names).
struct Env {
    struct Def {
        bool least = true;
        Hml body;
    };
    std::map<std::string, Def> defs;
    std::size_t fresh = 0;
    bool polyadic = false;  ///< Poly-DECLARE: steps with several constituents
    std::string fresh_name() { return "_Z" + std::to_string(fresh++); }
};

/// The LTLf meaning of a Declare clause, as HML (T): the binders of the
/// result are recorded in env, the result mentions them as variables.
Hml declare_to_hml(const Hml& clause, Env& env);

/// An LTLf formula over the given atoms, as HML (T); its binders are recorded in env.
Hml ltlf_to_hml(const ltlf::Ltl& f, const std::vector<DeclareAct>& atoms, Env& env);

/// h with its Declare clauses translated and its path modalities written as
/// fixpoints (always φ = νZ. φ ∧ [-]Z, possibly φ = μZ. φ ∨ <->Z,
/// eventually φ = μZ. φ ∨ (<->tt ∧ [-]Z)): only tt, ff, data, diamond, box,
/// conjunction, disjunction and var remain; env defines every variable.
Hml expand(const Hml& h, Env& env);

/// An abstract step: which activities of the formula it is, and which data
/// conditions hold in the configuration it leads to.
struct Letter {
    std::string label;                         ///< a representative (or concrete) label
    std::vector<char> matched;                 ///< per activity of the alphabet
    std::vector<char> valuation;               ///< per data condition of the alphabet
    std::map<std::string, double> payload;     ///< a witness of the valuation (generation)
    /// generation: the data of the step -- the variables it writes (its payload), and the convex
    /// piece of its valuation (the conditions true, the others false) they satisfy afterwards
    std::optional<poly::Polyhedron> cell;
    std::set<std::string> writes;
    std::set<std::string> reads;   ///< the other variables of the conditions on its activities (correlations)
    std::string to_string() const;
    std::string to_string(const std::map<std::string, double>& values) const;  ///< with these payload values
};

/// The activities and the data conditions a formula (with its definitions) mentions.
struct Alphabet {
    std::vector<ActionSpec> activities;
    std::vector<Cond> conditions;
    /// per condition: the activities whose step it describes (the modality right above it); empty: any step
    std::vector<std::vector<std::size_t>> attached;
    std::size_t activity(const ActionSpec& a) const;   ///< its index
    std::size_t condition(const Cond& c) const;
    /// the indices by value (filled by alphabet(); a hand-built alphabet is searched)
    std::unordered_map<ActionSpec, std::size_t, fl::Hash> activity_index;
    std::unordered_map<Cond, std::size_t, fl::Hash> condition_index;
};
Alphabet alphabet(const Hml& expanded, const Env& env);

/// The steps to generate from: one representative label per activity (and
/// one matching none), times the atoms of the data conditions that describe
/// it -- each combination of their truth values, split into convex polyhedra
/// (the atomisation of the paper, for linear conditions over any number of
/// variables: correlations included).  A step writes its payload (the
/// variables of the conditions on its activities; a step of no activity, the
/// variables of the conditions on any step); the others keep their values.
/// Conditions that are not linear are free: either truth value, no constraint.
/// Polyadic: also every pair of activities as one step (their constituents), unless both
/// write the same variable (they could not happen together: a race).
std::vector<Letter> representative_letters(const Alphabet& a, bool polyadic = false);

/// The graph of a formula over the given letters.
struct Graph {
    std::vector<std::string> states;    ///< the formula still to satisfy, in each state
    std::size_t initial = 0;
    std::vector<char> accepting;        ///< the trace may end here
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> edges;  ///< (letter, state)
    std::vector<Letter> letters;
    std::size_t pruned = 0;             ///< states removed: no accepting state reachable
    bool empty() const { return states.empty(); }
    std::size_t edge_count() const;
};
/// Throws if the graph exceeds max_states.
Graph build(const Hml& expanded, const Env& env, const Alphabet& a, std::vector<Letter> letters,
            std::size_t max_states = 20000);

/// The values of a trace's steps: the payload of each step, consistent along
/// the trace (each variable keeps its value until a step writes it again),
/// found as a point of the conjunction of the steps' pieces over renamed
/// copies of the variables (one per write), preferring integers.
std::vector<std::map<std::string, double>> witness(const Graph& g, const std::vector<std::size_t>& trace);

/// Whether some values make the trace's steps consistent along it (as witness finds them).
bool consistent(const Graph& g, const std::vector<std::size_t>& trace);

/// Up to `n` distinct accepted traces of length in [min, max] (as sequences of
/// letters), by BoundedBFS and FastDepthGT.
std::vector<std::vector<std::size_t>> traces(const Graph& g, std::size_t n, std::size_t min, std::size_t max);

/// Evaluate a data condition on named values (Target::to_string ↦ value); a
/// variable without a value makes the comparisons false.
bool holds(const Cond& c, const std::map<std::string, double>& values);

}  // namespace spec::declare
