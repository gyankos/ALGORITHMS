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

#include <algorithm>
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
        case hml_LDiam:
        case hml_LBox: {
            // ∪ over the actions in range of <c>F, ∩ of [c]F (Q if none);
            // F does not depend on c: its semantics is computed once
            const bool box = s.casusu == hml_LBox;
            const auto QS = qar.getstring(s.args_l);
            if (QS.empty()) return box ? qar.Q : ResultSet{};
            const auto v = semantics(s.args.at(0), qar, repo, i, qset);
            ResultSet v1;
            bool isFirst = true;
            for (const std::string& c : QS) {
                auto v2 = box ? qar.boxsem2(c, v) : qar.diasem2(c, v);
                if (isFirst) {
                    v1 = std::move(v2);
                    isFirst = false;
                } else if (box) {
                    ResultSet tmp;
                    std::set_intersection(v1.begin(), v1.end(), v2.begin(), v2.end(), std::inserter(tmp, tmp.begin()));
                    std::swap(tmp, v1);
                } else {
                    v1.insert(v2.begin(), v2.end());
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
        case hml_Atom: {
            ResultSet out;
            for (size_t q : qar.Q)
                if (s.cond(q)) out.insert(q);
            return out;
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

    bool member(const strings& acts, const std::string& a) const { return qar.in_range(acts, a); }

    /// Whether state q satisfies s (pointwise, as semantics(s, …) ∋ q).
    bool eval(const hml_formula& s, size_t q) const {
        switch (s.casusu) {
            case hml_True: return qar.Q.contains(q);
            case hml_False: return false;
            case hml_And: return eval(s.args.at(0), q) && eval(s.args.at(1), q);
            case hml_Or: return eval(s.args.at(0), q) || eval(s.args.at(1), q);
            case hml_Rec: return s.i < i ? repo.at(s.i).contains(q) : static_cast<bool>(x[q]);
            case hml_Atom: return qar.Q.contains(q) && s.cond(q);
            case hml_Diam:
            case hml_Box:
            case hml_LDiam:
            case hml_LBox: {
                if (!qar.Q.contains(q)) return false;
                const bool box = s.casusu == hml_Box || s.casusu == hml_LBox;
                const bool list = s.casusu == hml_LDiam || s.casusu == hml_LBox;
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

// ---------------------------------------------------------------- mutually recursive equations

#include <algorithm>
#include <functional>

namespace {

using Adj = std::unordered_map<size_t, std::vector<std::pair<const std::string*, size_t>>>;

/// Pointwise evaluation with every variable's current approximation.
struct Mutual {
    const LTS& qar;
    const std::vector<std::vector<char>>& x;  // x[j][q]: whether q ∈ X_j
    const Adj& out;

    bool eval(const hml_formula& s, size_t q) const {
        switch (s.casusu) {
            case hml_True: return qar.Q.contains(q);
            case hml_False: return false;
            case hml_And: return eval(s.args.at(0), q) && eval(s.args.at(1), q);
            case hml_Or: return eval(s.args.at(0), q) || eval(s.args.at(1), q);
            case hml_Rec: return x.at(s.i)[q];
            case hml_Atom: return qar.Q.contains(q) && s.cond(q);
            case hml_Diam:
            case hml_Box:
            case hml_LDiam:
            case hml_LBox: {
                if (!qar.Q.contains(q)) return false;
                const bool box = s.casusu == hml_Box || s.casusu == hml_LBox;
                const bool list = s.casusu == hml_LDiam || s.casusu == hml_LBox;
                auto it = out.find(q);
                if (it == out.end()) return box;
                for (const auto& [a, d] : it->second) {
                    if (list ? !qar.in_range(s.args_l, *a) : *a != s.arg) continue;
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

void references(const hml_formula& s, std::set<size_t>& out) {
    if (s.casusu == hml_Rec) out.insert(s.i);
    for (const auto& k : s.args) references(k, out);
}

/// The modal depth of the occurrences of the variables in `vars` in s; -1 if none.
int depth_of(const hml_formula& s, const std::set<size_t>& vars) {
    if (s.casusu == hml_Rec) return vars.contains(s.i) ? 0 : -1;
    int d = -1;
    for (const auto& k : s.args) d = std::max(d, depth_of(k, vars));
    const bool modal = s.casusu == hml_Diam || s.casusu == hml_Box || s.casusu == hml_LDiam || s.casusu == hml_LBox;
    return d >= 0 && modal ? d + 1 : d;
}

struct Frame {
    const LTS& qar;
    const std::vector<System>& eqs;
    Adj out;
    std::unordered_map<size_t, std::vector<size_t>> in;
    size_t n = 0;  // states: 0 … n-1
    std::vector<std::vector<char>> x;

    Frame(const std::vector<System>& e, const LTS& l) : qar(l), eqs(e) {
        for (const Rel& r : qar.R) {
            out[r.src].emplace_back(&r.label, r.dst);
            in[r.dst].push_back(r.src);
            n = std::max(n, std::max(r.src, r.dst) + 1);
        }
        for (size_t q : qar.Q) n = std::max(n, q + 1);
        for (const auto& eq : eqs) {
            std::set<size_t> refs;
            references(eq.second, refs);
            for (size_t j : refs)
                if (j >= eqs.size()) throw std::out_of_range("REC(" + std::to_string(j) + "): no such equation");
        }
        x.assign(eqs.size(), std::vector<char>(n, 0));
    }

    void reset(size_t i) {
        std::fill(x[i].begin(), x[i].end(), 0);
        if (eqs[i].first == Sol_MAX)
            for (size_t q : qar.Q) x[i][q] = 1;
    }

    /// Recompute X_i everywhere; whether it changed.
    bool step(size_t i) {
        const Mutual m{qar, x, out};
        std::vector<char> next(n, 0);
        for (size_t q : qar.Q) next[q] = m.eval(eqs[i].second, q);
        if (next == x[i]) return false;
        x[i] = std::move(next);
        return true;
    }

    /// Nested iteration of the equations `block` (in order) from position k:
    /// the definition of the solution of a hierarchical system.
    void nested(const std::vector<size_t>& block, size_t k) {
        if (k == block.size()) return;
        const size_t i = block[k];
        reset(i);
        for (;;) {
            for (size_t h = k + 1; h < block.size(); ++h) reset(block[h]);
            nested(block, k + 1);
            if (!step(i)) break;
        }
    }

    /// One simultaneous fixpoint for the equations of `block`, all with the
    /// same σ: chaotic iteration, re-evaluating (equation, state) only when a
    /// variable of the block changed within reach.
    void simultaneous(const std::vector<size_t>& block) {
        const std::set<size_t> vars(block.begin(), block.end());
        int depth = -1;
        for (size_t i : block) {
            reset(i);
            depth = std::max(depth, depth_of(eqs[i].second, vars));
        }
        const Mutual m{qar, x, out};
        std::deque<std::pair<size_t, size_t>> work;
        std::vector<std::vector<char>> queued(eqs.size());
        for (size_t i : block) {
            queued[i].assign(n, 0);
            for (size_t q : qar.Q) {
                work.emplace_back(i, q);
                queued[i][q] = 1;
            }
        }
        while (!work.empty()) {
            const auto [i, q] = work.front();
            work.pop_front();
            queued[i][q] = 0;
            const bool v = m.eval(eqs[i].second, q);
            if (v == static_cast<bool>(x[i][q])) continue;
            x[i][q] = v;
            if (depth < 0) continue;
            std::vector<size_t> frontier{q};
            for (int d = 0; d <= depth; ++d) {
                std::vector<size_t> prev;
                for (size_t p : frontier) {
                    if (qar.Q.contains(p))
                        for (size_t k : block)
                            if (!queued[k][p]) {
                                queued[k][p] = 1;
                                work.emplace_back(k, p);
                            }
                    if (d < depth)
                        if (auto it = in.find(p); it != in.end()) prev.insert(prev.end(), it->second.begin(), it->second.end());
                }
                frontier = std::move(prev);
            }
        }
    }

    std::vector<ResultSet> result() const {
        std::vector<ResultSet> out_;
        for (size_t i = 0; i < eqs.size(); ++i) {
            ResultSet s;
            for (size_t q : qar.Q)
                if (x[i][q]) s.insert(q);
            out_.push_back(std::move(s));
        }
        return out_;
    }
};

/// Tarjan's strongly connected components of the dependencies (i → j when
/// φ_i mentions X_j), in the order they complete: every component after the
/// components it depends on.
std::vector<std::vector<size_t>> components(const std::vector<System>& eqs) {
    const size_t m = eqs.size();
    std::vector<std::set<size_t>> dep(m);
    for (size_t i = 0; i < m; ++i) references(eqs[i].second, dep[i]);
    std::vector<long> index(m, -1), low(m, 0);
    std::vector<char> on(m, 0);
    std::vector<size_t> stack;
    std::vector<std::vector<size_t>> out;
    long counter = 0;
    std::function<void(size_t)> visit = [&](size_t v) {
        index[v] = low[v] = counter++;
        stack.push_back(v);
        on[v] = 1;
        for (size_t w : dep[v]) {
            if (index[w] < 0) {
                visit(w);
                low[v] = std::min(low[v], low[w]);
            } else if (on[w]) {
                low[v] = std::min(low[v], index[w]);
            }
        }
        if (low[v] == index[v]) {
            std::vector<size_t> c;
            size_t w;
            do {
                w = stack.back();
                stack.pop_back();
                on[w] = 0;
                c.push_back(w);
            } while (w != v);
            std::sort(c.begin(), c.end());  // the priority order within the component
            out.push_back(std::move(c));
        }
    };
    for (size_t i = 0; i < m; ++i)
        if (index[i] < 0) visit(i);
    return out;
}

}  // namespace

std::vector<ResultSet> solve_equations(const std::vector<System>& eqs, const LTS& qar) {
    Frame f(eqs, qar);
    for (const auto& c : components(eqs)) {
        bool uniform = true;
        for (size_t i : c) uniform = uniform && eqs[i].first == eqs[c.front()].first;
        if (uniform) f.simultaneous(c);
        else f.nested(c, 0);
    }
    return f.result();
}

std::vector<ResultSet> solve_equations_naive(const std::vector<System>& eqs, const LTS& qar) {
    Frame f(eqs, qar);
    std::vector<size_t> all(eqs.size());
    for (size_t i = 0; i < all.size(); ++i) all[i] = i;
    f.nested(all, 0);
    return f.result();
}
