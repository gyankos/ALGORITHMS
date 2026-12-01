// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
#include "mdf/fixed.hpp"

#include <stdexcept>

namespace mdf::fixed {

// --------------------------------------------------------------------------- program helpers

Set<nat> fv(const Expr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) return {p->id};
    Set<nat> out;
    if (auto a = std::get_if<Expr::App>(&n))
        for (const Expr& x : a->args) out.merge(fv(x));
    if (auto v = std::get_if<Expr::Val>(&n)) {
        out = fv(v->lhs);
        out.merge(fv(v->rhs));
    }
    return out;  // Nat, Num, Const: no variables
}

Set<nat> fv(const BExpr& b) {
    const auto& n = b.node();
    if (auto p = std::get_if<BExpr::Not>(&n)) return fv(p->arg);
    Set<nat> out;
    if (auto p = std::get_if<BExpr::BVal>(&n)) {
        out = fv(p->lhs);
        out.merge(fv(p->rhs));
    } else if (auto p = std::get_if<BExpr::AVal>(&n)) {
        out = fv(p->lhs);
        out.merge(fv(p->rhs));
    }
    return out;
}

Set<nat> fv(const Program& p) {
    Set<nat> out;
    for (const Block& b : p.blocks()) {
        if (auto a = std::get_if<AAssign>(&b)) {
            out.insert(a->var);
            out.merge(fv(a->value));
        } else if (auto t = std::get_if<ABVal>(&b)) {
            out.merge(fv(t->cond));
        }
    }
    return out;
}

Set<Expr> aexp(const Expr& e) {
    if (const auto* a = std::get_if<Expr::App>(&e.node())) {
        Set<Expr> out{e};
        for (const Expr& x : a->args) out.merge(aexp(x));
        return out;
    }
    const auto* v = std::get_if<Expr::Val>(&e.node());
    if (!v) return {};
    Set<Expr> out{e};
    out.merge(aexp(v->lhs));
    out.merge(aexp(v->rhs));
    return out;
}

Set<Expr> aexp(const BExpr& b) {
    const auto& n = b.node();
    if (auto p = std::get_if<BExpr::Not>(&n)) return aexp(p->arg);
    Set<Expr> out;
    if (auto p = std::get_if<BExpr::BVal>(&n)) {
        out = aexp(p->lhs);
        out.merge(aexp(p->rhs));
    } else if (auto p = std::get_if<BExpr::AVal>(&n)) {
        out = aexp(p->lhs);
        out.merge(aexp(p->rhs));
    }
    return out;
}

Set<Expr> aexp(const Program& p) {
    Set<Expr> out;
    for (const Block& b : p.blocks()) {
        if (auto a = std::get_if<AAssign>(&b)) out.merge(aexp(a->value));
        else if (auto t = std::get_if<ABVal>(&b)) out.merge(aexp(t->cond));
    }
    return out;
}

// --------------------------------------------------------------------------- framework skeleton

namespace {

/// Direction, extremal labels and the (deduplicated) flow in the direction of the analysis.
template <class A>
Framework<A> skeleton(const Program& p, Direction dir, Join join) {
    const nat n = p.size();
    for (nat l = 0; l < n; ++l)
        if (get_label_of_asset(p.get_lth(l)) != l) throw std::logic_error("labels are not 0..n-1");

    Framework<A> fw;
    fw.direction = dir;
    fw.join = join;
    if (dir == Direction::forward)
        fw.extremal = {p.init()};
    else
        fw.extremal = std::set<nat>(p.final_().begin(), p.final_().end());

    std::set<Flow> edges;
    for (const auto& [a, b] : p.flow()) edges.emplace(dir == Direction::forward ? Flow{a, b} : Flow{b, a});
    fw.pred.assign(n, {});
    for (const auto& [a, b] : edges) fw.pred[b].push_back(a);
    fw.kill.assign(n, {});
    fw.gen.assign(n, {});
    return fw;
}

}  // namespace

// --------------------------------------------------------------------------- AE

Framework<Expr> AE(const Program& p) {
    auto fw = skeleton<Expr>(p, Direction::forward, Join::must);
    fw.universe = aexp(p);
    for (nat l = 0; l < fw.size(); ++l) {
        const Block& b = p.get_lth(l);
        if (auto a = std::get_if<AAssign>(&b)) {
            for (const Expr& e : fw.universe)
                if (fv(e).count(a->var)) fw.kill[l].insert(e);
            for (const Expr& e : aexp(a->value))
                if (!fv(e).count(a->var)) fw.gen[l].insert(e);
        } else if (auto t = std::get_if<ABVal>(&b)) {
            fw.gen[l] = aexp(t->cond);
        }
    }
    return fw;  // ι = ∅
}

// --------------------------------------------------------------------------- RD

Framework<RDef> RD(const Program& p) {
    auto fw = skeleton<RDef>(p, Direction::forward, Join::may);
    for (nat x : fv(p)) fw.iota.emplace(x, LabelExt::wat());
    for (nat l = 0; l < fw.size(); ++l) {
        const auto* a = std::get_if<AAssign>(&p.get_lth(l));
        if (!a) continue;
        fw.kill[l].emplace(a->var, LabelExt::wat());
        for (const Block& b : p.blocks())
            if (auto other = std::get_if<AAssign>(&b); other && other->var == a->var)
                fw.kill[l].emplace(a->var, LabelExt::lnat(other->label));
        fw.gen[l].emplace(a->var, LabelExt::lnat(l));
    }
    for (const auto& k : fw.kill) fw.universe.insert(k.begin(), k.end());
    fw.universe.insert(fw.iota.begin(), fw.iota.end());
    return fw;
}

// --------------------------------------------------------------------------- VB

Framework<Expr> VB(const Program& p) {
    auto fw = skeleton<Expr>(p, Direction::backward, Join::must);
    fw.universe = aexp(p);
    for (nat l = 0; l < fw.size(); ++l) {
        const Block& b = p.get_lth(l);
        if (auto a = std::get_if<AAssign>(&b)) {
            for (const Expr& e : fw.universe)
                if (fv(e).count(a->var)) fw.kill[l].insert(e);
            fw.gen[l] = aexp(a->value);
        } else if (auto t = std::get_if<ABVal>(&b)) {
            fw.gen[l] = aexp(t->cond);
        }
    }
    return fw;  // ι = ∅
}

// --------------------------------------------------------------------------- LV

Framework<nat> LV(const Program& p) {
    auto fw = skeleton<nat>(p, Direction::backward, Join::may);
    fw.universe = fv(p);
    for (nat l = 0; l < fw.size(); ++l) {
        const Block& b = p.get_lth(l);
        if (auto a = std::get_if<AAssign>(&b)) {
            fw.kill[l] = {a->var};
            fw.gen[l] = fv(a->value);
        } else if (auto t = std::get_if<ABVal>(&b)) {
            fw.gen[l] = fv(t->cond);
        }
    }
    return fw;  // ι = ∅
}

Result<Expr> solve_AE(const Program& p) { return solve_worklist(fixed::AE(p)); }
Result<RDef> solve_RD(const Program& p) { return solve_worklist(fixed::RD(p)); }
Result<Expr> solve_VB(const Program& p) { return solve_worklist(fixed::VB(p)); }
Result<nat> solve_LV(const Program& p) { return solve_worklist(fixed::LV(p)); }

}  // namespace mdf::fixed
