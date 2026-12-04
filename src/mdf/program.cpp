// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
#include "mdf/program.hpp"

namespace mdf {

namespace {

const auto nat_eq = [](nat a, nat b) { return eqb(a, b); };
const auto expr_eq = [](const Expr& a, const Expr& b) { return expr_e(a, b); };
const auto asset_eq = [](const Block& a, const Block& b) { return asset_e(a, b); };

template <class A>
List<A> append(List<A> a, const List<A>& b) {
    a.insert(a.end(), b.begin(), b.end());
    return a;
}

}  // namespace

// --------------------------------------------------------------------------- labelling

nat depth(const Stm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<Stm::Concat>(&n)) return 1 + depth(p->first) + depth(p->second);
    if (auto p = std::get_if<Stm::Ifte>(&n)) return 2 + depth(p->then_branch) + depth(p->else_branch);
    if (auto p = std::get_if<Stm::While>(&n)) return 1 + depth(p->body);
    return 0;  // assign, dskip
}

IdxStm stm_to_idx_list(nat n, const Stm& s) {
    const auto& node = s.node();
    if (auto p = std::get_if<Stm::Assign>(&node)) return IdxStm(IdxStm::Assign{n, p->var, p->value});
    if (std::holds_alternative<Stm::Skip>(node)) return IdxStm(IdxStm::Skip{n});
    if (auto p = std::get_if<Stm::Concat>(&node))
        return IdxStm(IdxStm::Concat{stm_to_idx_list(n, p->first),
                                     stm_to_idx_list((depth(p->first) + 1) + n, p->second)});
    if (auto p = std::get_if<Stm::Ifte>(&node))
        return IdxStm(IdxStm::Ifte{n, p->cond, stm_to_idx_list(n + 1, p->then_branch),
                                   stm_to_idx_list((depth(p->then_branch) + 2) + n, p->else_branch)});
    const auto& w = std::get<Stm::While>(node);
    return IdxStm(IdxStm::While{n, w.cond, stm_to_idx_list(n + 1, w.body)});
}

IdxStm stmc(const Stm& s) { return stm_to_idx_list(0, s); }

// --------------------------------------------------------------------------- init / final / blocks

nat iinit(const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) return p->label;
    if (auto p = std::get_if<IdxStm::Skip>(&n)) return p->label;
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return iinit(p->first);
    if (auto p = std::get_if<IdxStm::Ifte>(&n)) return p->label;
    return std::get<IdxStm::While>(n).label;
}

nat init(const Stm& s) { return iinit(stmc(s)); }

List<nat> ffinal(const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) return {p->label};
    if (auto p = std::get_if<IdxStm::Skip>(&n)) return {p->label};
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return ffinal(p->second);
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return union_(nat_eq, ffinal(p->then_branch), ffinal(p->else_branch));
    return {std::get<IdxStm::While>(n).label};
}

List<nat> final_(const Stm& s) { return ffinal(stmc(s)); }

List<Block> bblocks(const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) return {AAssign{p->label, p->var, p->value}};
    if (auto p = std::get_if<IdxStm::Skip>(&n)) return {ASkip{p->label}};
    if (auto p = std::get_if<IdxStm::Concat>(&n))
        return union_(asset_eq, bblocks(p->first), bblocks(p->second));
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return union_(asset_eq, List<Block>{ABVal{p->label, p->cond}},
                      union_(asset_eq, bblocks(p->then_branch), bblocks(p->else_branch)));
    const auto& w = std::get<IdxStm::While>(n);
    return union_(asset_eq, List<Block>{ABVal{w.label, w.cond}}, bblocks(w.body));
}

List<Block> blocks(const Stm& s) { return bblocks(stmc(s)); }

Block get_lth_of_list(const List<Block>& ls, nat l) {
    for (const Block& b : ls)
        if (eqb(get_label_of_asset(b), l)) return b;
    return ASkip{99};
}

Block get_lth(const Stm& s, nat l) { return get_lth_of_list(blocks(s), l); }
Block get_blth(const IdxStm& s, nat l) { return get_lth_of_list(bblocks(s), l); }

List<nat> llabels(const List<Block>& bs) {
    List<nat> out;
    out.reserve(bs.size());
    for (const Block& b : bs) out.push_back(get_label_of_asset(b));
    return out;
}

List<nat> labels(const Stm& s) { return llabels(blocks(s)); }

// --------------------------------------------------------------------------- flow

List<Flow> fflow(const IdxStm& s) {
    const auto& n = s.node();
    if (std::holds_alternative<IdxStm::Assign>(n) || std::holds_alternative<IdxStm::Skip>(n)) return {};
    if (auto p = std::get_if<IdxStm::Concat>(&n)) {
        // (fflow a) @ (fflow b) @ (map (λx. 〈x, iinit b〉) (ffinal a))
        List<Flow> out = append(fflow(p->first), fflow(p->second));
        const nat ib = iinit(p->second);
        for (nat x : ffinal(p->first)) out.emplace_back(x, ib);
        return out;
    }
    if (auto p = std::get_if<IdxStm::Ifte>(&n)) {
        // (fflow b) @ (fflow c) @ [〈n, iinit b〉; 〈n, iinit c〉]
        List<Flow> out = append(fflow(p->then_branch), fflow(p->else_branch));
        out.emplace_back(p->label, iinit(p->then_branch));
        out.emplace_back(p->label, iinit(p->else_branch));
        return out;
    }
    // (fflow b) @ [〈n, iinit b〉] @ (map (λx. 〈x, n〉) (ffinal b))
    const auto& w = std::get<IdxStm::While>(n);
    List<Flow> out = fflow(w.body);
    out.emplace_back(w.label, iinit(w.body));
    for (nat x : ffinal(w.body)) out.emplace_back(x, w.label);
    return out;
}

List<Flow> flow(const Stm& s) { return fflow(stmc(s)); }

List<Flow> fflowR(const Stm& s) {
    List<Flow> out;
    for (const auto& [a, b] : flow(s)) out.emplace_back(b, a);
    return out;
}

// --------------------------------------------------------------------------- variables & expressions

List<nat> FVe(const Expr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) return {p->id};
    if (auto a = std::get_if<Expr::App>(&n)) {  // extension: like Val, folded over the arguments
        if (a->args.empty()) return {};  // (a constant: a constructor with no field, the unit)
        List<nat> acc = FVe(a->args.front());
        for (std::size_t k = 1; k < a->args.size(); ++k) acc = union_(nat_eq, acc, FVe(a->args[k]));
        return acc;
    }
    if (auto v = std::get_if<Expr::Val>(&n)) return union_(nat_eq, FVe(v->lhs), FVe(v->rhs));
    return {};  // Nat, and the extension literals Num, Const
}

List<nat> FVb(const BExpr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<BExpr::Not>(&n)) return FVb(p->arg);
    if (auto p = std::get_if<BExpr::BVal>(&n)) return union_(nat_eq, FVb(p->lhs), FVb(p->rhs));
    if (auto p = std::get_if<BExpr::AVal>(&n)) return union_(nat_eq, FVe(p->lhs), FVe(p->rhs));
    return {};  // tt, ff
}

List<nat> FV(const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) return union_(nat_eq, List<nat>{p->var}, FVe(p->value));
    if (std::holds_alternative<IdxStm::Skip>(n)) return {};
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return union_(nat_eq, FV(p->first), FV(p->second));
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return union_(nat_eq, FVb(p->cond), union_(nat_eq, FV(p->then_branch), FV(p->else_branch)));
    const auto& w = std::get<IdxStm::While>(n);
    return union_(nat_eq, FVb(w.cond), FV(w.body));
}

List<Expr> AExp_a(const Expr& e) {
    if (const auto* a = std::get_if<Expr::App>(&e.node())) {  // extension: a non-trivial expression, like Val
        if (a->args.empty()) return {};  // (a constant)
        List<Expr> acc = AExp_a(a->args.front());
        for (std::size_t k = 1; k < a->args.size(); ++k) acc = union_(expr_eq, acc, AExp_a(a->args[k]));
        return union_(expr_eq, List<Expr>{e}, acc);
    }
    const auto* v = std::get_if<Expr::Val>(&e.node());
    if (!v) return {};
    return union_(expr_eq, List<Expr>{e}, union_(expr_eq, AExp_a(v->lhs), AExp_a(v->rhs)));
}

List<Expr> AExp_b(const BExpr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<BExpr::BVal>(&n)) return union_(expr_eq, AExp_b(p->lhs), AExp_b(p->rhs));
    if (auto p = std::get_if<BExpr::AVal>(&n)) return union_(expr_eq, AExp_a(p->lhs), AExp_a(p->rhs));
    return {};  // tt, ff, Not (the original does not descend under Not)
}

List<Expr> AExp(const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) return AExp_a(p->value);
    if (std::holds_alternative<IdxStm::Skip>(n)) return {};
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return union_(expr_eq, AExp(p->first), AExp(p->second));
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return union_(expr_eq, AExp_b(p->cond), union_(expr_eq, AExp(p->then_branch), AExp(p->else_branch)));
    const auto& w = std::get<IdxStm::While>(n);
    return union_(expr_eq, AExp_b(w.cond), AExp(w.body));
}

List<Expr> AExpA(const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) return AExp_a(p->value);
    if (std::holds_alternative<IdxStm::Skip>(n)) return {};
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return union_(expr_eq, AExpA(p->first), AExpA(p->second));
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return union_(expr_eq, AExpA(p->then_branch), AExpA(p->else_branch));
    return AExpA(std::get<IdxStm::While>(n).body);
}

List<Expr> AExpB(const IdxStm& s) {
    const auto& n = s.node();
    if (std::holds_alternative<IdxStm::Assign>(n) || std::holds_alternative<IdxStm::Skip>(n)) return {};
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return union_(expr_eq, AExpB(p->first), AExpB(p->second));
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return union_(expr_eq, AExp_b(p->cond), union_(expr_eq, AExpB(p->then_branch), AExpB(p->else_branch)));
    const auto& w = std::get<IdxStm::While>(n);
    return union_(expr_eq, AExp_b(w.cond), AExpB(w.body));
}

// --------------------------------------------------------------------------- Program

Program::Program(Stm s)
    : source_(std::move(s)),
      labelled_(stmc(source_)),
      blocks_(bblocks(labelled_)),
      labels_(llabels(blocks_)),
      flow_(fflow(labelled_)),
      fv_(mdf::FV(labelled_)),
      aexp_(mdf::AExp(labelled_)),
      init_(iinit(labelled_)),
      final_labels_(ffinal(labelled_)) {
    for (const auto& [a, b] : flow_) flowR_.emplace_back(b, a);
    for (std::size_t k = 0; k < blocks_.size(); ++k)
        block_by_label_.emplace(get_label_of_asset(blocks_[k]), k);  // keeps the first occurrence
}

const Block& Program::get_lth(nat l) const {
    auto it = block_by_label_.find(l);
    return it == block_by_label_.end() ? missing_ : blocks_[it->second];
}

}  // namespace mdf
