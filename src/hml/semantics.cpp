/*
 * semantics.cpp
 * This file is part of hml
 *
 * Copyright (C) 2022 - Giacomo Bergami
 *
 * hml is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * hml is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with hml. If not, see <http://www.gnu.org/licenses/>.
 */

 

//
// Created by giacomo on 14/02/2022.
//

#include <hml/semantics.h>

ResultSet semantics(const hml_formula& s,
                    const LTS& qar,
                    std::vector<ResultSet>& repo,
                    size_t i,
                    const ResultSet& qset) {
    switch (s.casusu) {
        case hml_True:
            return qar.Q;
        case hml_And: {
            auto v1 = semantics(s.args.at(0), qar, repo, i, qset);
            auto v2 = semantics(s.args.at(1), qar, repo, i, qset);
            ResultSet v_intersection;
            std::set_intersection(v1.begin(), v1.end(),
                                  v2.begin(), v2.end(),
                                  std::inserter(v_intersection, v_intersection.begin()));
            return v_intersection;
        }
        case hml_Or:{
            auto v1 = semantics(s.args.at(0), qar, repo, i, qset);
            auto v2 = semantics(s.args.at(1), qar, repo, i, qset);
            v1.insert(v2.begin(), v2.end());
            return v1;
        }
        case hml_LDiam: {
            bool isFirst = true;
            auto QS = qar.getstring(s.args_l);
            if (QS.empty()) return {};
            ResultSet v1;
            for (const std::string& c : QS) {
                if (isFirst) {
                    v1 = semantics(hml_formula::DIAM(c, s.args.at(0)), qar, repo, i, qset);
                    isFirst = false;
                } else {
                    auto v2 = semantics(hml_formula::DIAM(c, s.args.at(0)), qar, repo, i, qset);
                    v1.insert(v2.begin(), v2.end());
                }
            }
            return v1;
        }
        case hml_LBox: {
            bool isFirst = true;
            auto QS = qar.getstring(s.args_l);
            if (QS.empty()) return qar.Q;
            ResultSet v1;
            for (const std::string& c : QS) {
                if (isFirst) {
                    v1 = semantics(hml_formula::BOX(c, s.args.at(0)), qar, repo, i, qset);
                    isFirst = false;
                } else {
                    ResultSet tmp;
                    auto v2 = semantics(hml_formula::BOX(c, s.args.at(0)), qar, repo, i, qset);
                    std::set_intersection(v1.begin(), v1.end(),
                                          v2.begin(), v2.end(),
                                          std::inserter(tmp, tmp.begin()));
                    std::swap(tmp, v1);
                }
            }
            return v1;
        }
        case hml_Diam: {
            // diasem2 qar a (semantics ss qar repo i qset  )
            auto v1 = semantics(s.args.at(0), qar, repo, i, qset);
            return qar.diasem2(s.arg, v1);
        }
            break;
        case hml_Box:{
            // diasem2 qar a (semantics ss qar repo i qset  )
            auto v1 = semantics(s.args.at(0), qar, repo, i, qset);
            return qar.boxsem2(s.arg, v1);
        }
        case hml_Rec: {
            return (s.i < i) ? repo.at(s.i) : qset;
        }
        default: // case hml_False
            return {};
    }
}

std::function<ResultSet(ResultSet)>
semantics(const hml_formula &s, const LTS &qar, std::vector<ResultSet> &repo, size_t i) {
    return [s, &qar, &repo, i](const ResultSet& x) {
        return semantics(s, qar, repo, i, x);
    };
}

static inline std::pair<size_t, ResultSet> min_max_otherwise(const hml_formula& s,
                                               const LTS& qar,
                                               std::vector<ResultSet>& repo,
                                               size_t i, bool min = true) {
    ResultSet rs;
    if (!min) rs = qar.Q;
    auto f = semantics(s, qar, repo, i);
    return approxim(rs, f, 1);
}

static inline std::pair<size_t, ResultSet> solve_step_system (Sol a, const hml_formula& b,
                                                const LTS& qar,
                                                std::vector<ResultSet>& repo,
                                                size_t i) {
    return min_max_otherwise(b, qar, repo, i, a == Sol_MIN);
}


std::vector<ResultSet> solve_system(const std::vector<System> &next, const LTS &qar, size_t i) {
    std::vector<ResultSet> prev;
    for (const System& sys : next) {
        prev.emplace_back(
                solve_step_system(sys.first, sys.second, qar, prev, i + prev.size()).second);
    }
    return prev;
}

// ---------------------------------------------------------------- the local solver

#include <deque>
#include <unordered_map>
#include <vector>

namespace {

struct Local {
    const LTS& qar;
    const std::vector<ResultSet>& repo;  // the solved equations 0 … i-1
    size_t i;                            // the equation being solved
    const std::vector<char>& x;          // its current approximation, by state
    // the transitions by source
    const std::unordered_map<size_t, std::vector<std::pair<const std::string*, size_t>>>& out;

    bool member(const strings& acts, const std::string& a) const {
        if (std::holds_alternative<bool>(acts)) return qar.A.contains(a);
        return std::get<StringSet>(acts).contains(a);
    }

    /// Whether state q satisfies s (pointwise, as semantics(s, …) ∋ q).
    bool eval(const hml_formula& s, size_t q) const {
        switch (s.casusu) {
            case hml_True: return qar.Q.contains(q);
            case hml_False: return false;
            case hml_And: return eval(s.args.at(0), q) && eval(s.args.at(1), q);
            case hml_Or: return eval(s.args.at(0), q) || eval(s.args.at(1), q);
            case hml_Rec: return s.i < i ? repo.at(s.i).contains(q) : static_cast<bool>(x[q]);
            case hml_Diam:
            case hml_Box:
            case hml_LDiam:
            case hml_LBox: {
                if (!qar.Q.contains(q)) return false;
                const bool box = s.casusu == hml_Box || s.casusu == hml_LBox;
                const bool list = s.casusu == hml_LDiam || s.casusu == hml_LBox;
                // as in semantics(): a list modality over no action is ff (diamond) or Q (box)
                if (list && qar.getstring(s.args_l).empty()) return box;
                auto it = out.find(q);
                if (it == out.end()) return box;
                for (const auto& [a, d] : it->second) {
                    if (list ? !member(s.args_l, *a) : *a != s.arg) continue;
                    const bool v = eval(s.args.at(0), d);
                    if (box && !v) return false;
                    if (!box && v) return true;
                }
                return box;
            }
        }
        return false;
    }
};

/// The modal depth of the occurrences of the variable i (or later) in s; -1 if none.
int rec_depth(const hml_formula& s, size_t i) {
    if (s.casusu == hml_Rec) return s.i >= i ? 0 : -1;
    int d = -1;
    for (const auto& k : s.args) d = std::max(d, rec_depth(k, i));
    const bool modal = s.casusu == hml_Diam || s.casusu == hml_Box || s.casusu == hml_LDiam || s.casusu == hml_LBox;
    return d >= 0 && modal ? d + 1 : d;
}

}  // namespace

std::vector<ResultSet> solve_system_local(const std::vector<System>& next, const LTS& qar) {
    std::unordered_map<size_t, std::vector<std::pair<const std::string*, size_t>>> out;
    std::unordered_map<size_t, std::vector<size_t>> in;
    for (const Rel& r : qar.R) {
        out[r.src].emplace_back(&r.label, r.dst);
        in[r.dst].push_back(r.src);
    }
    size_t n = 0;
    for (size_t q : qar.Q) n = std::max(n, q + 1);
    for (const Rel& r : qar.R) n = std::max(n, std::max(r.src, r.dst) + 1);

    std::vector<ResultSet> repo;
    for (size_t i = 0; i < next.size(); ++i) {
        const bool min = next[i].first == Sol_MIN;
        const hml_formula& body = next[i].second;
        std::vector<char> x(n, 0);
        if (!min)
            for (size_t q : qar.Q) x[q] = 1;
        const Local L{qar, repo, i, x, out};
        const int depth = rec_depth(body, i);
        std::deque<size_t> work(qar.Q.begin(), qar.Q.end());
        std::vector<char> queued(n, 0);
        for (size_t q : qar.Q) queued[q] = 1;
        while (!work.empty()) {
            const size_t q = work.front();
            work.pop_front();
            queued[q] = 0;
            const bool v = L.eval(body, q);
            if (v == static_cast<bool>(x[q])) continue;
            x[q] = v;
            if (depth < 0) continue;  // the body does not depend on the variable
            // the states whose value may depend on q: within `depth` backward steps (q itself at depth 0)
            std::vector<size_t> frontier{q};
            for (int d = 0; d <= depth; ++d) {
                std::vector<size_t> prev;
                for (size_t p : frontier) {
                    if (qar.Q.contains(p) && !queued[p]) {
                        queued[p] = 1;
                        work.push_back(p);
                    }
                    if (d < depth)
                        if (auto it = in.find(p); it != in.end()) prev.insert(prev.end(), it->second.begin(), it->second.end());
                }
                frontier = std::move(prev);
            }
        }
        ResultSet sol;
        for (size_t q : qar.Q)
            if (x[q]) sol.insert(q);
        repo.push_back(std::move(sol));
    }
    return repo;
}
