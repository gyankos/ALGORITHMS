#pragma once
// Divergence-preserving branching bisimulation: the maximal one of a GLTS, and its quotient.
//
// The τ-loops (on states with the same node label) are collapsed first and marked divergent
// (Tarjan), then the classes are refined by signatures (Blom–Orzan, as in Boulgakov, Gibson-Robinson
// and Roscoe's iterative refinement): the signature of a state is the set of its non-inert steps
// (label, class of the target), together with the signatures of the states it reaches by an inert τ
// -- a τ to a state of its own class -- computed bottom-up in the τ-topological order (dynamic
// programming: the τ-graph is acyclic once its loops are collapsed).  The refinement stops when no
// class splits.  The node labels (e.g. the valuation of the formulas' atoms, the aborted flag) are
// kept: only states with the same label are related.
#include <cstddef>
#include <cstdint>
#include <vector>

namespace spec::bisim {

struct Edge {
    std::size_t src = 0, dst = 0;
    std::size_t label = 0;  ///< an index; the τ steps are those with tau set
    bool tau = false;
};

struct Quotient {
    std::vector<std::size_t> cls;   ///< the class of each state
    std::size_t classes = 0;
    std::vector<bool> divergent;    ///< per class: an infinite run of inert τ steps
    std::vector<Edge> edges;        ///< between classes, deduplicated, inert τ steps dropped
    std::size_t initial = 0;
};

/// The quotient of (n states, edges, node labels) modulo divergence-preserving branching bisimilarity
Quotient branching(std::size_t n, const std::vector<Edge>& edges, const std::vector<std::uint64_t>& node_label,
                   std::size_t initial);

}  // namespace spec::bisim
