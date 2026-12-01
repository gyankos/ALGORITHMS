// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
#include "mdf/analyses.hpp"

namespace mdf {

namespace {

const auto nat_eq = [](nat a, nat b) { return eqb(a, b); };

template <class A, class P>
List<A> filter(const List<A>& l, P p) {
    List<A> out;
    for (const A& a : l)
        if (p(a)) out.push_back(a);
    return out;
}

Eq<Expr> expr_equality() { return [](const Expr& a, const Expr& b) { return expr_e(a, b); }; }

}  // namespace

// =========================================================================== AE

List<Expr> killAE(const Program& S, nat l) {
    if (auto p = std::get_if<AAssign>(&S.get_lth(l))) {
        const nat var = p->var;
        return filter(S.AExp(), [var](const Expr& y) { return memf(nat_eq, FVe(y), var); });
    }
    return {};
}

List<Expr> genAE(const Program& S, nat l) {
    const Block& b = S.get_lth(l);
    if (auto p = std::get_if<AAssign>(&b)) {
        const nat x = p->var;
        return filter(AExp_a(p->value), [x](const Expr& y) { return !memf(nat_eq, FVe(y), x); });
    }
    if (auto p = std::get_if<ABVal>(&b)) return AExp_b(p->cond);
    return {};
}

State<Expr> AE_top(const Program& S) { return make_list(Entry<Expr>{S.AExp(), S.AExp()}, minus(S.size(), 1)); }

MonotonicFramework<Expr> AE(const Program& S) {
    return mk_framework<Expr>(true, true, {}, expr_equality(), killAE, genAE, false, S);
}

State<Expr> AE_step(const Program& s, const State<Expr>& state) { return F_step<Expr>(s, state, AE); }
List<State<Expr>> approx_AE(nat n, const Program& soft) { return approx_F<Expr>(AE_top, n, soft, AE); }

// =========================================================================== RD

bool cp_e(const RDef& x, const RDef& y) {
    if (!eqb(x.first, y.first)) return false;
    const LabelExt& b = x.second;
    const LabelExt& d = y.second;
    if (!b.is_wat) return !d.is_wat && eqb(b.label, d.label);
    return d.is_wat;
}

List<RDef> killRD(const Program& S, nat l) {
    if (auto p = std::get_if<AAssign>(&S.get_lth(l))) {
        // 〈var,?〉 :: map (λx. 〈var, lnat (label x)〉) (filter isAAssign (blocks S))
        // NB: as in the original, *every* assignment label is paired with var.
        List<RDef> out{{p->var, LabelExt::wat()}};
        for (const Block& b : S.blocks())
            if (isAAssign(b)) out.emplace_back(p->var, LabelExt::lnat(get_label_of_asset(b)));
        return out;
    }
    return {};
}

List<RDef> genRD(const Program& S, nat l) {
    if (auto p = std::get_if<AAssign>(&S.get_lth(l))) return {{p->var, LabelExt::lnat(p->label)}};
    return {};
}

List<RDef> iRD(const Program& S) {
    List<RDef> out;
    for (nat x : S.FV()) out.emplace_back(x, LabelExt::wat());
    return out;
}

MonotonicFramework<RDef> RD(const Program& S) {
    return mk_framework<RDef>(true, false, iRD(S), cp_e, killRD, genRD, true, S);
}

State<RDef> RD_bot(const Program& S) { return make_bot<RDef>(S); }
State<RDef> RD_step(const Program& s, const State<RDef>& state) { return F_step<RDef>(s, state, RD); }
List<State<RDef>> approx_RD(nat n, const Program& soft) { return approx_F<RDef>(RD_bot, n, soft, RD); }

// =========================================================================== VB

List<Expr> killVB(const Program& S, nat l) { return killAE(S, l); }

List<Expr> genVB(const Program& S, nat l) {
    const Block& b = S.get_lth(l);
    if (auto p = std::get_if<AAssign>(&b)) return AExp_a(p->value);
    if (auto p = std::get_if<ABVal>(&b)) return AExp_b(p->cond);
    return {};
}

State<Expr> VB_top(const Program& S) { return AE_top(S); }

MonotonicFramework<Expr> VB(const Program& S) {
    return mk_framework<Expr>(false, true, {}, expr_equality(), killVB, genVB, false, S);
}

State<Expr> VB_step(const Program& s, const State<Expr>& state) { return F_step<Expr>(s, state, VB); }
List<State<Expr>> approx_VB(nat n, const Program& soft) { return approx_F<Expr>(VB_top, n, soft, VB); }

// =========================================================================== LV

List<nat> killLV(const Program& S, nat l) {
    if (auto p = std::get_if<AAssign>(&S.get_lth(l))) return {p->var};
    return {};
}

List<nat> genLV(const Program& S, nat l) {
    const Block& b = S.get_lth(l);
    if (auto p = std::get_if<AAssign>(&b)) return FVe(p->value);
    if (auto p = std::get_if<ABVal>(&b)) return FVb(p->cond);
    return {};
}

MonotonicFramework<nat> LV(const Program& S) {
    return mk_framework<nat>(false, false, S.FV(), nat_eq, killLV, genLV, true, S);
}

State<nat> LV_bot(const Program& S) { return make_bot<nat>(S); }
State<nat> LV_step(const Program& s, const State<nat>& state) { return F_step<nat>(s, state, LV); }
List<State<nat>> approx_LV(nat n, const Program& soft) { return approx_F<nat>(LV_bot, n, soft, LV); }

// =========================================================================== fixed points (addition)

FixpointResult<Expr> solve_AE(const Program& s, nat m) { return fixpoint_F<Expr>(AE_top, s, AE, m); }
FixpointResult<RDef> solve_RD(const Program& s, nat m) { return fixpoint_F<RDef>(RD_bot, s, RD, m); }
FixpointResult<Expr> solve_VB(const Program& s, nat m) { return fixpoint_F<Expr>(VB_top, s, VB, m); }
FixpointResult<nat> solve_LV(const Program& s, nat m) { return fixpoint_F<nat>(LV_bot, s, LV, m); }

}  // namespace mdf
