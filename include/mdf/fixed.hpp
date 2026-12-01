// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// mdf::fixed -- corrected, set-based version of the four analyses.
//
// The faithful port (namespace mdf) reproduces the Matita results, quirks
// included.  This header provides the textbook monotone frameworks
// (Nielson, Nielson & Hankin, "Principles of Program Analysis", ch. 2) on the
// same programs, with the quirks removed:
//
//   * the property lattice is P(D) as a std::set ordered by ⊆ (may) or ⊇ (must),
//     with a real join (∪ / ∩) for any number of operands;
//   * elements are compared with structural equality (Nat n == Nat n, Nat n != Var n);
//   * the iteration starts from ⊥ of the lattice at *every* label
//     (∅ for may-analyses, the whole universe for must-analyses);
//   * kill_RD(x := a) = {(x,?)} ∪ {(x,l') | l' assigns x};
//   * ι_LV = ∅ and AExp also collects sub-expressions under ¬.
//
// The equations are, for each label l (in the direction of the analysis):
//   in(l)  = ι_E(l) ⊔ ⨆ { out(l') | (l', l) ∈ F }     ι_E(l) = ι if l ∈ E else ⊥
//   out(l) = (in(l) \ kill(l)) ∪ gen(l)
// and the least solution is computed either by the naive (Kleene / Jacobi)
// algorithm, as in Matita's approx_F, or by the worklist (MFP) algorithm.
// Both give the same result, since the lattice has finite height and the
// transfer functions are monotone.
#pragma once

#include <set>
#include <vector>

#include "mdf/analyses.hpp"

namespace mdf::fixed {

/// An element of the property lattice P(A).
template <class A>
using Set = std::set<A>;

/// Analysis result at one program point: entry (before the block) and exit (after it).
template <class A>
struct Entry {
    Set<A> entry;
    Set<A> exit;
    friend bool operator==(const Entry&, const Entry&) = default;
};

/// A solution: element l is the result for label l.
template <class A>
using Solution = std::vector<Entry<A>>;

enum class Direction { forward, backward };
enum class Join { may, must };  ///< may: ⊔ = ∪, ⊥ = ∅;  must: ⊔ = ∩, ⊥ = universe

/// A monotone framework instance for one program.
template <class A>
struct Framework {
    Direction direction = Direction::forward;
    Join join = Join::may;
    Set<A> universe;                     ///< the finite domain D (needed for the ⊥ of must-analyses)
    Set<A> iota;                         ///< extremal value ι
    std::set<nat> extremal;              ///< E: {init} (forward) or final (backward)
    std::vector<std::vector<nat>> pred;  ///< pred[l]: labels l' with (l', l) in the analysis flow
    std::vector<Set<A>> kill, gen;       ///< per label

    nat size() const noexcept { return kill.size(); }
    Set<A> bottom() const { return join == Join::may ? Set<A>{} : universe; }

    /// a ⊔ b
    Set<A> lub(const Set<A>& a, const Set<A>& b) const;
    /// a ⊑ b
    bool leq(const Set<A>& a, const Set<A>& b) const;
    /// f_l(x) = (x \ kill(l)) ∪ gen(l)
    Set<A> transfer(nat l, const Set<A>& x) const;

    /// The input / output of label l in the direction of the analysis.
    const Set<A>& in_of(const Entry<A>& e) const { return direction == Direction::forward ? e.entry : e.exit; }
    const Set<A>& out_of(const Entry<A>& e) const { return direction == Direction::forward ? e.exit : e.entry; }
    Entry<A> make_entry(Set<A> in, Set<A> out) const {
        return direction == Direction::forward ? Entry<A>{std::move(in), std::move(out)}
                                               : Entry<A>{std::move(out), std::move(in)};
    }

    /// ⊥ at every label (entry and exit).
    Solution<A> start() const { return Solution<A>(size(), Entry<A>{bottom(), bottom()}); }

    /// One step of the naive algorithm: every label recomputed from `s`.
    Solution<A> step(const Solution<A>& s) const;
};

template <class A>
struct Result {
    Solution<A> solution;
    nat iterations = 0;  ///< naive: steps until nothing changed; worklist: number of edge updates
};

/// The iterates 0, 1, …, n of the naive algorithm (counterpart of approx_F).
template <class A>
std::vector<Solution<A>> approx(const Framework<A>& fw, nat n);
/// Naive (Kleene) iteration from ⊥ to the least fixed point.
template <class A>
Result<A> solve_naive(const Framework<A>& fw);
/// Worklist (MFP) algorithm.
template <class A>
Result<A> solve_worklist(const Framework<A>& fw);

// --------------------------------------------------------------------------- program helpers

Set<nat> fv(const Expr& e);
Set<nat> fv(const BExpr& b);
Set<nat> fv(const Program& p);      ///< Var∗
Set<Expr> aexp(const Expr& e);      ///< non-trivial arithmetic sub-expressions
Set<Expr> aexp(const BExpr& b);     ///< … including those under ¬
Set<Expr> aexp(const Program& p);   ///< AExp∗

// --------------------------------------------------------------------------- the four analyses

Framework<Expr> AE(const Program& p);  ///< forward, must, ι = ∅
Framework<RDef> RD(const Program& p);  ///< forward, may,  ι = {(x,?) | x ∈ Var∗}
Framework<Expr> VB(const Program& p);  ///< backward, must, ι = ∅
Framework<nat> LV(const Program& p);   ///< backward, may,  ι = ∅

Result<Expr> solve_AE(const Program& p);  ///< worklist
Result<RDef> solve_RD(const Program& p);
Result<Expr> solve_VB(const Program& p);
Result<nat> solve_LV(const Program& p);

// =========================================================================== implementation

template <class A>
Set<A> Framework<A>::lub(const Set<A>& a, const Set<A>& b) const {
    Set<A> out;
    if (join == Join::may) {
        out = a;
        out.insert(b.begin(), b.end());
    } else {
        for (const A& x : a)
            if (b.count(x)) out.insert(x);
    }
    return out;
}

template <class A>
bool Framework<A>::leq(const Set<A>& a, const Set<A>& b) const {
    const Set<A>& small = join == Join::may ? a : b;
    const Set<A>& large = join == Join::may ? b : a;
    for (const A& x : small)
        if (!large.count(x)) return false;
    return true;
}

template <class A>
Set<A> Framework<A>::transfer(nat l, const Set<A>& x) const {
    Set<A> out;
    for (const A& v : x)
        if (!kill[l].count(v)) out.insert(v);
    out.insert(gen[l].begin(), gen[l].end());
    return out;
}

template <class A>
Solution<A> Framework<A>::step(const Solution<A>& s) const {
    Solution<A> next;
    next.reserve(size());
    for (nat l = 0; l < size(); ++l) {
        Set<A> in = extremal.count(l) ? iota : bottom();
        for (nat p : pred[l]) in = lub(in, out_of(s[p]));
        Set<A> out = transfer(l, in);
        next.push_back(make_entry(std::move(in), std::move(out)));
    }
    return next;
}

template <class A>
std::vector<Solution<A>> approx(const Framework<A>& fw, nat n) {
    std::vector<Solution<A>> out{fw.start()};
    for (nat k = 0; k < n; ++k) out.push_back(fw.step(out.back()));
    return out;
}

template <class A>
Result<A> solve_naive(const Framework<A>& fw) {
    Result<A> r{fw.start(), 0};
    for (;;) {  // terminates: monotone functions on a finite-height lattice, starting from ⊥
        Solution<A> next = fw.step(r.solution);
        if (next == r.solution) return r;
        r.solution = std::move(next);
        ++r.iterations;
    }
}

template <class A>
Result<A> solve_worklist(const Framework<A>& fw) {
    const nat n = fw.size();
    // succ[l]: labels l' with (l, l') in the analysis flow.
    std::vector<std::vector<nat>> succ(n);
    std::vector<std::pair<nat, nat>> work;
    for (nat l = 0; l < n; ++l)
        for (nat p : fw.pred[l]) {
            succ[p].push_back(l);
            work.emplace_back(p, l);
        }
    std::vector<Set<A>> analysis(n);
    for (nat l = 0; l < n; ++l) analysis[l] = fw.extremal.count(l) ? fw.iota : fw.bottom();

    Result<A> r;
    while (!work.empty()) {
        auto [l, l2] = work.back();
        work.pop_back();
        Set<A> f = fw.transfer(l, analysis[l]);
        if (!fw.leq(f, analysis[l2])) {
            analysis[l2] = fw.lub(analysis[l2], f);
            ++r.iterations;
            for (nat l3 : succ[l2]) work.emplace_back(l2, l3);
        }
    }
    r.solution.reserve(n);
    for (nat l = 0; l < n; ++l) r.solution.push_back(fw.make_entry(analysis[l], fw.transfer(l, analysis[l])));
    return r;
}

}  // namespace mdf::fixed
