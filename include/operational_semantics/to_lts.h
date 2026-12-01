/*
 * to_lts.h -- the transition graph of a COtt small-step semantics as an LTS of
 * the HML library (include/hml), so HML formulas can be checked on it.
 * Part of formallogic. GNU GPL v3 or later (see COPYING).
 */
#ifndef COTT_TO_LTS_H
#define COTT_TO_LTS_H

#include <algorithm>
#include <limits>
#include <map>
#include <memory>
#include <queue>
#include <string>
#include <tuple>
#include <vector>

#include <hml/LTS.h>
#include <operational_semantics/small_step_semantics.h>

template <typename Node>
struct GraphLTS {
    LTS lts;                                    ///< states 0, 1, …; transitions labelled by label_str
    size_t initial = 0;                         ///< the start configuration
    std::vector<std::shared_ptr<Node>> states;  ///< states[q]: the configuration of state q
    std::vector<std::string> names;             ///< names[q]: node_str(states[q])
    bool complete = true;                       ///< false if the exploration bound was reached
};

/**
 * Explore the configurations reachable from `start` with sem.visit(start, max_nodes), then number
 * them breadth-first from `start` (state 0), visiting successors in order of (label, configuration
 * name), so that the numbering does not depend on hash-table order.
 *
 * @param label_str   TransitionLabel -> std::string, the LTS action
 * @param node_str    TransitionNode  -> std::string, a name for the configuration (must be injective
 *                    on the configurations, as it orders them)
 */
template <typename Node, typename Label, typename LabelStr, typename NodeStr>
GraphLTS<Node> small_step_to_lts(small_step_semantics<Node, Label>& sem, const std::shared_ptr<Node>& start,
                                 LabelStr label_str, NodeStr node_str,
                                 std::size_t max_nodes = std::numeric_limits<std::size_t>::max()) {
    const bool complete = sem.visit(start, max_nodes);
    std::vector<std::shared_ptr<Node>> states{start};
    std::vector<std::string> names{node_str(*start)};
    std::map<std::string, size_t> id{{names[0], 0}};
    std::unordered_set<Rel> rels;
    std::queue<size_t> todo;
    todo.push(0);
    while (!todo.empty()) {
        const size_t q = todo.front();
        todo.pop();
        auto it = sem.forward_transition_graph.find(states[q]);
        if (it == sem.forward_transition_graph.end()) continue;
        std::vector<std::tuple<std::string, std::string, std::shared_ptr<Node>>> out;
        for (const auto& [label, dsts] : it->second)
            for (const auto& dst : dsts) out.emplace_back(label_str(label), node_str(*dst), dst);
        std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) {
            return std::tie(std::get<0>(a), std::get<1>(a)) < std::tie(std::get<0>(b), std::get<1>(b));
        });
        for (const auto& [label, name, dst] : out) {
            auto [pos, fresh] = id.emplace(name, states.size());
            if (fresh) {
                states.push_back(dst);
                names.push_back(name);
                todo.push(pos->second);
            }
            rels.emplace(q, label, pos->second);
        }
    }
    GraphLTS<Node> g{LTS(rels), 0, std::move(states), std::move(names), complete};
    for (size_t q = 0; q < g.states.size(); ++q) g.lts.Q.insert(q);  // also states without transitions
    return g;
}

#endif  // COTT_TO_LTS_H
