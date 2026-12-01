// formallogic -- CCS terms as an LTS of the HML library.
// GNU GPL v3 or later (see COPYING).
#include <ccs/to_lts.h>

#include <algorithm>
#include <map>
#include <queue>
#include <sstream>
#include <unordered_map>

#include <ccs/generate_lts.h>

std::string ccs_label(const act& a) {
    if (a.tau) return "tau";
    return (a.sign ? "~" : "") + a.literal;
}

namespace {
std::string term_string(ccs c) {
    c.clearArguments();  // as build_graph does before naming a state
    std::ostringstream os;
    os << c;
    return os.str();
}
}  // namespace

CcsLts ccs_to_lts(const ccs& term) {
    const auto graph = build_graph(term, nullptr);

    // Successors by state name, sorted by (label, target) for a deterministic numbering.
    std::unordered_map<std::string, std::vector<std::pair<std::string, std::string>>> next;
    for (const auto& [src, outs] : graph) {
        auto& v = next[term_string(src)];
        for (const auto& [a, dst] : outs) v.emplace_back(ccs_label(a), term_string(dst));
    }
    for (auto& [name, v] : next) std::sort(v.begin(), v.end());

    std::map<std::string, size_t> id;
    std::vector<std::string> states;
    std::unordered_set<Rel> rels;
    std::queue<std::string> todo;
    const std::string root = term_string(term);
    id[root] = 0;
    states.push_back(root);
    todo.push(root);
    while (!todo.empty()) {
        const std::string s = todo.front();
        todo.pop();
        auto it = next.find(s);
        if (it == next.end()) continue;
        for (const auto& [label, dst] : it->second) {
            auto [pos, fresh] = id.emplace(dst, states.size());
            if (fresh) {
                states.push_back(dst);
                todo.push(dst);
            }
            rels.emplace(id.at(s), label, pos->second);
        }
    }
    return CcsLts{LTS(rels), 0, std::move(states)};
}
