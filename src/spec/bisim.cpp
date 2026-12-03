#include "spec/bisim.hpp"

#include <algorithm>
#include <limits>
#include <map>
#include <set>
#include <tuple>
#include <utility>

namespace spec::bisim {

namespace {

constexpr std::size_t TAU = std::numeric_limits<std::size_t>::max();

/// The strongly connected components of the inert-candidate τ-graph (τ steps between states with
/// the same node label), iteratively; numbered in Tarjan's emission order: a component after every
/// component it reaches (the sinks first)
std::vector<std::size_t> tau_sccs(std::size_t n, const std::vector<std::vector<std::size_t>>& tsucc, std::size_t& count) {
    constexpr std::size_t NONE = std::numeric_limits<std::size_t>::max();
    std::vector<std::size_t> index(n, NONE), low(n, 0), comp(n, NONE), stack;
    std::vector<bool> on(n, false);
    std::size_t next = 0;
    count = 0;
    std::vector<std::pair<std::size_t, std::size_t>> call;  // (node, next successor position)
    for (std::size_t r = 0; r < n; ++r) {
        if (index[r] != NONE) continue;
        call.emplace_back(r, 0);
        index[r] = low[r] = next++;
        stack.push_back(r);
        on[r] = true;
        while (!call.empty()) {
            auto& [v, i] = call.back();
            if (i < tsucc[v].size()) {
                const std::size_t w = tsucc[v][i++];
                if (index[w] == NONE) {
                    index[w] = low[w] = next++;
                    stack.push_back(w);
                    on[w] = true;
                    call.emplace_back(w, 0);
                } else if (on[w]) {
                    low[v] = std::min(low[v], index[w]);
                }
                continue;
            }
            const std::size_t done = v;
            call.pop_back();
            if (!call.empty()) low[call.back().first] = std::min(low[call.back().first], low[done]);
            if (low[done] == index[done]) {
                while (true) {
                    const std::size_t w = stack.back();
                    stack.pop_back();
                    on[w] = false;
                    comp[w] = count;
                    if (w == done) break;
                }
                ++count;
            }
        }
    }
    return comp;
}

}  // namespace

Quotient branching(std::size_t n, const std::vector<Edge>& edges, const std::vector<std::uint64_t>& node_label,
                   std::size_t initial) {
    Quotient q;
    if (n == 0) return q;
    // 1. the τ-loops: collapsed, divergent
    std::vector<std::vector<std::size_t>> tsucc(n);
    for (const auto& e : edges)
        if (e.tau && node_label[e.src] == node_label[e.dst]) tsucc[e.src].push_back(e.dst);
    std::size_t m = 0;
    const std::vector<std::size_t> scc = tau_sccs(n, tsucc, m);
    std::vector<std::size_t> size(m, 0);
    std::vector<bool> div(m, false);
    std::vector<std::uint64_t> lab(m, 0);
    for (std::size_t s = 0; s < n; ++s) {
        ++size[scc[s]];
        lab[scc[s]] = node_label[s];
    }
    for (std::size_t c = 0; c < m; ++c) div[c] = size[c] > 1;
    // the steps of the components (a τ inside one: its divergence, nothing else)
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> out(m);  // (label or TAU, target component)
    for (const auto& e : edges) {
        const std::size_t a = scc[e.src], b = scc[e.dst];
        if (e.tau && a == b) {
            div[a] = true;
            continue;
        }
        out[a].emplace_back(e.tau ? TAU : e.label, b);
    }
    for (auto& v : out) {
        std::sort(v.begin(), v.end());
        v.erase(std::unique(v.begin(), v.end()), v.end());
    }
    // 2. the initial partition: the node label and the divergence
    std::vector<std::size_t> part(m);
    std::size_t classes = 0;
    {
        std::map<std::pair<std::uint64_t, bool>, std::size_t> ids;
        for (std::size_t c = 0; c < m; ++c) part[c] = ids.emplace(std::make_pair(lab[c], div[c]), ids.size()).first->second;
        classes = ids.size();
    }
    // 3. refinement by signatures, bottom-up (component c reaches by τ only components < c)
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> sig(m);
    while (true) {
        for (std::size_t c = 0; c < m; ++c) {
            auto& S = sig[c];
            S.clear();
            for (const auto& [a, t] : out[c]) {
                if (a == TAU && part[t] == part[c]) {
                    S.insert(S.end(), sig[t].begin(), sig[t].end());  // inert: the target's behaviour
                } else {
                    S.emplace_back(a, part[t]);
                }
            }
            std::sort(S.begin(), S.end());
            S.erase(std::unique(S.begin(), S.end()), S.end());
        }
        std::map<std::pair<std::size_t, std::vector<std::pair<std::size_t, std::size_t>>>, std::size_t> ids;
        std::vector<std::size_t> np(m);
        for (std::size_t c = 0; c < m; ++c) np[c] = ids.emplace(std::make_pair(part[c], sig[c]), ids.size()).first->second;
        const bool stable = ids.size() == classes;
        part = std::move(np);
        classes = ids.size();
        if (stable) break;
    }
    // 4. the quotient
    q.classes = classes;
    q.cls.resize(n);
    for (std::size_t s = 0; s < n; ++s) q.cls[s] = part[scc[s]];
    q.divergent.assign(classes, false);
    for (std::size_t c = 0; c < m; ++c)
        if (div[c]) q.divergent[part[c]] = true;
    std::set<std::tuple<std::size_t, std::size_t, std::size_t>> seen;
    for (const auto& e : edges) {
        const std::size_t a = q.cls[e.src], b = q.cls[e.dst];
        if (e.tau && a == b) continue;
        if (seen.emplace(a, e.tau ? TAU : e.label, b).second) q.edges.push_back(Edge{a, b, e.label, e.tau});
    }
    q.initial = q.cls[initial];
    return q;
}

}  // namespace spec::bisim
