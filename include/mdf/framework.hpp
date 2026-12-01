// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Port of dataflow/framework.ma: the generic monotone framework and its
// iteration (group_of_l, from_of_l, MonotonicFramework, mk_framework,
// state_update, F_step, compute_soft_F, approx_F).
//
// A solution ("state") is a list indexed by label whose elements are pairs
// 〈entry, exit〉 of lists of A, exactly as in Matita.  The only structural
// changes are caches that do not change any result:
//   * the extremal labels E are also kept in an unordered_set for membership;
//   * `preceed_flows F l` is precomputed for every label in an unordered_map,
//     keeping the original order of the predecessors;
//   * approx_F computes the iterates once instead of recomputing each prefix.
#pragma once

#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "mdf/program.hpp"

namespace mdf {

/// 〈entry, exit〉 for one label.
template <class A>
using Entry = std::pair<List<A>, List<A>>;

/// One approximation of the solution: element l is 〈entry(l), exit(l)〉.
template <class A>
using State = List<Entry<A>>;

/// `stm → ℕ → list A` (kill and gen functions).
template <class A>
using KillGen = std::function<List<A>(const Program&, nat)>;

/// `∀A. (A→A→bool) → list (list A) → list A` (Intersect or Union).
template <class A>
using SupFn = List<A> (*)(const Eq<A>&, const List<List<A>>&);

/// `∀A. (list A)×(list A) → list A` (entry or exit projection).
template <class A>
using ProjFn = const List<A>& (*)(const Entry<A>&);

/// `init_entry_exit A` = 〈[], []〉.
template <class A>
Entry<A> init_entry_exit() {
    return {};
}
/// `entry` = fst.
template <class A>
const List<A>& entry(const Entry<A>& g) {
    return g.first;
}
/// `exit` = snd.
template <class A>
const List<A>& exit(const Entry<A>& g) {
    return g.second;
}

/// `make_bot A s`: one 〈[], []〉 per block.
template <class A>
State<A> make_bot(const Program& s) {
    return make_list(init_entry_exit<A>(), s.size());
}

/// `preceed_flows F l`: sources of the edges of F that end in l, in order.
inline List<nat> preceed_flows(const List<Flow>& F, nat l) {
    List<nat> out;
    for (const auto& [a, b] : F)
        if (eqb(b, l)) out.push_back(a);
    return out;
}

/// `nth_list_proj A n proj ll`: proj of the n-th element of ll, or [] if missing.
template <class A>
List<A> nth_list_proj(nat n, ProjFn<A> proj, const State<A>& ll) {
    auto e = nth_opt(n, ll);
    if (!e) return {};
    return proj(e->get());
}

// Direction / lattice selectors (framework.ma).
inline List<nat> E_isForw(bool forw, const Program& g) { return forw ? List<nat>{g.init()} : g.final_(); }
inline const List<Flow>& F_isForw(bool forw, const Program& g) { return forw ? g.flow() : g.flowR(); }
template <class A>
SupFn<A> Sup_isMust(bool must) {
    return must ? &Intersect<A> : &Union<A>;
}
template <class A>
ProjFn<A> projEn_isForw(bool forw) {
    return forw ? &exit<A> : &entry<A>;
}
template <class A>
ProjFn<A> projEx_isForw(bool forw) {
    return projEn_isForw<A>(!forw);
}

/// `record MonotonicFramework (A : Type[0])`.
template <class A>
struct MonotonicFramework {
    List<nat> E;        ///< extremal labels (entry labels if forward, exit labels if backward)
    List<A> i;          ///< extremal value ι
    List<Flow> F;       ///< flow (or reversed flow)
    Eq<A> eq;           ///< equality on A
    SupFn<A> Sup;       ///< ⊔ (Union) or ⊓ (Intersect)
    ProjFn<A> proj;     ///< which component of the previous state to read
    KillGen<A> kill;    ///< kill function
    KillGen<A> gen;     ///< gen function
    bool init = false;  ///< whether ι is joined in at the extremal labels
    bool Fforw = true;  ///< forward analysis?

    // Caches (not in the Matita record; they do not change any result).
    std::unordered_set<nat> E_set;
    std::unordered_map<nat, List<nat>> preds;

    /// Fill E_set and preds from E and F.  mk_framework calls it; call it
    /// yourself if you fill the record by hand.
    void build_caches() {
        E_set = std::unordered_set<nat>(E.begin(), E.end());
        preds.clear();
        for (const auto& [a, b] : F) preds[b].push_back(a);
    }

    const List<nat>& predecessors(nat l) const {
        static const List<nat> none;
        auto it = preds.find(l);
        return it == preds.end() ? none : it->second;
    }

    /// `group_of_l … S l iter`: the join over the predecessors of l (plus ι at extremal labels).
    List<A> group_of_l(const Program& /*S*/, nat l, const State<A>& iter) const {
        List<List<A>> parts;
        const bool extremal = E_set.count(l) != 0 && init;  // andb (memf ℕ eqb E l) init
        const List<nat>& ps = predecessors(l);
        parts.reserve(ps.size() + (extremal ? 1 : 0));
        if (extremal) parts.push_back(i);
        for (nat x : ps) parts.push_back(nth_list_proj<A>(x, proj, iter));
        return Sup(eq, parts);
    }

    /// `from_of_l … S l iter` = (group_of_l … \ kill S l) ∪ gen S l.
    List<A> from_of_l(const Program& S, nat l, const State<A>& iter) const {
        return union_(eq, difference(eq, group_of_l(S, l, iter), kill(S, l)), gen(S, l));
    }

    /// Record field `MFentry` (= eiF = group_of_l).
    List<A> MFentry(const Program& S, nat l, const State<A>& iter) const { return group_of_l(S, l, iter); }
    /// Record field `MFexit` (= xiF = from_of_l).
    List<A> MFexit(const Program& S, nat l, const State<A>& iter) const { return from_of_l(S, l, iter); }
};

/// `mk_framework forw must A i eq kill gen init program`.
template <class A>
MonotonicFramework<A> mk_framework(bool forw, bool must, List<A> i, Eq<A> eq, KillGen<A> kill, KillGen<A> gen,
                                   bool init, const Program& program) {
    MonotonicFramework<A> fm;
    fm.E = E_isForw(forw, program);
    fm.i = std::move(i);
    fm.F = F_isForw(forw, program);
    fm.eq = std::move(eq);
    fm.Sup = Sup_isMust<A>(must);
    fm.proj = projEn_isForw<A>(forw);  // as in the original, MFexit also uses projEn_isForw
    fm.kill = std::move(kill);
    fm.gen = std::move(gen);
    fm.init = init;
    fm.Fforw = forw;
    fm.build_caches();
    return fm;
}

/// `lth_state_update A prog state fm lab`.
template <class A>
Entry<A> lth_state_update(const Program& prog, const State<A>& state, const MonotonicFramework<A>& fm, nat lab) {
    if (fm.Fforw) return {fm.MFentry(prog, lab, state), fm.MFexit(prog, lab, state)};
    return {fm.MFexit(prog, lab, state), fm.MFentry(prog, lab, state)};
}

/// `state_update A prog state frame`: one step for labels 0 … |blocks prog| - 1.
template <class A>
State<A> state_update(const Program& prog, const State<A>& state, const MonotonicFramework<A>& frame) {
    State<A> out;
    for (nat x : make_len_n(minus(prog.size(), 1))) out.push_back(lth_state_update(prog, state, frame, x));
    return out;
}

/// `stm → MonotonicFramework A` (the analysis, e.g. AE, RD, VB, LV).
template <class A>
using FrameworkOf = std::function<MonotonicFramework<A>(const Program&)>;

/// `stm → list ((list A)×(list A))` (the starting point, e.g. AE_top, RD_bot).
template <class A>
using StartOf = std::function<State<A>(const Program&)>;

/// `F_step A s state F`.
template <class A>
State<A> F_step(const Program& s, const State<A>& state, const FrameworkOf<A>& F) {
    return state_update(s, state, F(s));
}

/// `compute_soft_F A start p soft F`: p steps starting from `start soft`.
template <class A>
State<A> compute_soft_F(const StartOf<A>& start, nat p, const Program& soft, const FrameworkOf<A>& F) {
    State<A> st = start(soft);
    if (p == 0) return st;
    const MonotonicFramework<A> fm = F(soft);  // pure: identical at every step
    for (nat k = 0; k < p; ++k) st = state_update(soft, st, fm);
    return st;
}

/// `approx_F A start paces soft F`: the iterates 0, 1, …, paces.
template <class A>
List<State<A>> approx_F(const StartOf<A>& start, nat paces, const Program& soft, const FrameworkOf<A>& F) {
    List<State<A>> out;
    out.reserve(static_cast<std::size_t>(paces) + 1);
    out.push_back(start(soft));
    const MonotonicFramework<A> fm = F(soft);
    for (nat k = 0; k < paces; ++k) out.push_back(state_update(soft, out.back(), fm));
    return out;
}

// ---------------------------------------------------------------------------
// Addition (not in the Matita library): run the iteration to its fixed point.
// ---------------------------------------------------------------------------

template <class A>
struct FixpointResult {
    State<A> state;          ///< the last iterate
    nat iterations = 0;      ///< number of steps applied until a step changed nothing
    bool converged = false;  ///< false if max_steps was reached first
};

/// The naive fixed-point algorithm (Kleene iteration, all labels recomputed
/// from the previous iterate), i.e. approx_F continued until
/// F_step(state) == state.  The steps are exactly those of approx_F, so
/// `fixpoint_F(...).state == approx_F(start, k, …).back()` for k = iterations.
/// Equality is exact list equality (order and duplicates included).
/// Because the original join (meta_funb) is not a lattice join, convergence is
/// not guaranteed in general: the loop stops after max_steps.
template <class A>
FixpointResult<A> fixpoint_F(const StartOf<A>& start, const Program& soft, const FrameworkOf<A>& F,
                             nat max_steps = 10000) {
    FixpointResult<A> r;
    r.state = start(soft);
    const MonotonicFramework<A> fm = F(soft);
    for (nat k = 0; k < max_steps; ++k) {
        State<A> next = state_update(soft, r.state, fm);
        if (next == r.state) {
            r.converged = true;
            return r;
        }
        r.state = std::move(next);
        ++r.iterations;
    }
    return r;
}

}  // namespace mdf
