// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// The four classic analyses:
//   AEan.ma  - Available Expressions   (forward,  must)
//   RDan.ma  - Reaching Definitions    (forward,  may)
//   VBEan.ma - Very Busy Expressions   (backward, must)
//   LVan.ma  - Live Variables          (backward, may)
// CPan.ma only includes LVan.ma; "mdf/mdf.hpp" plays its role.
#pragma once

#include <compare>
#include <functional>
#include <utility>

#include "mdf/framework.hpp"

namespace mdf {

// =========================================================================== AE

List<Expr> killAE(const Program& S, nat l);
List<Expr> genAE(const Program& S, nat l);
/// `AE_top S`: |blocks S| - 1 copies of 〈AExp∗, AExp∗〉 (one fewer than the labels, as in the original).
State<Expr> AE_top(const Program& S);
/// `AE S` = mk_framework true true expr [] expr_e killAE genAE false S.
MonotonicFramework<Expr> AE(const Program& S);
State<Expr> AE_step(const Program& s, const State<Expr>& state);
List<State<Expr>> approx_AE(nat n, const Program& soft);

// =========================================================================== RD

/// `inductive LabelExt ≝ lnat : nat → LabelExt | wat : LabelExt` (wat is the "?" label).
struct LabelExt {
    bool is_wat = true;
    nat label = 0;

    static LabelExt lnat(nat n) { return {false, n}; }
    static LabelExt wat() { return {true, 0}; }

    friend bool operator==(const LabelExt&, const LabelExt&) = default;
    friend std::strong_ordering operator<=>(const LabelExt& a, const LabelExt& b) {
        // wat < lnat 0 < lnat 1 < ...
        if (a.is_wat != b.is_wat) return a.is_wat ? std::strong_ordering::less : std::strong_ordering::greater;
        return a.is_wat ? std::strong_ordering::equal : a.label <=> b.label;
    }
};

/// A reaching definition 〈variable, label〉 (Matita `ℕ×LabelExt`).
using RDef = std::pair<nat, LabelExt>;

/// `cp_e`.
bool cp_e(const RDef& x, const RDef& y);

List<RDef> killRD(const Program& S, nat l);
List<RDef> genRD(const Program& S, nat l);
/// `iRD S` = [〈x, ?〉 | x ∈ FV (stmc S)].
List<RDef> iRD(const Program& S);
/// `RD S` = mk_framework true false (ℕ×LabelExt) (iRD S) cp_e killRD genRD true S.
MonotonicFramework<RDef> RD(const Program& S);
State<RDef> RD_bot(const Program& S);
State<RDef> RD_step(const Program& s, const State<RDef>& state);
List<State<RDef>> approx_RD(nat n, const Program& soft);

// =========================================================================== VB

List<Expr> killVB(const Program& S, nat l);  ///< = killAE
List<Expr> genVB(const Program& S, nat l);
State<Expr> VB_top(const Program& S);         ///< = AE_top
/// `VB S` = mk_framework false true expr [] expr_e killVB genVB false S.
MonotonicFramework<Expr> VB(const Program& S);
State<Expr> VB_step(const Program& s, const State<Expr>& state);
List<State<Expr>> approx_VB(nat n, const Program& soft);

// =========================================================================== LV

List<nat> killLV(const Program& S, nat l);
List<nat> genLV(const Program& S, nat l);
/// `LV S` = mk_framework false false ℕ (FV (stmc S)) eqb killLV genLV true S.
MonotonicFramework<nat> LV(const Program& S);
State<nat> LV_bot(const Program& S);
State<nat> LV_step(const Program& s, const State<nat>& state);
List<State<nat>> approx_LV(nat n, const Program& soft);

// =========================================================================== fixed points (addition)

/// Iterate each analysis from its original starting point until it stabilises (see fixpoint_F).
FixpointResult<Expr> solve_AE(const Program& soft, nat max_steps = 10000);
FixpointResult<RDef> solve_RD(const Program& soft, nat max_steps = 10000);
FixpointResult<Expr> solve_VB(const Program& soft, nat max_steps = 10000);
FixpointResult<nat> solve_LV(const Program& soft, nat max_steps = 10000);

}  // namespace mdf

template <> struct std::hash<mdf::LabelExt> {
    std::size_t operator()(const mdf::LabelExt& l) const noexcept {
        return l.is_wat ? 0x5bd1e995u : std::hash<mdf::nat>{}(l.label + 1);
    }
};
template <> struct std::hash<mdf::RDef> {
    std::size_t operator()(const mdf::RDef& d) const noexcept {
        return mdf::detail::hash_mix(std::hash<mdf::nat>{}(d.first), std::hash<mdf::LabelExt>{}(d.second));
    }
};
