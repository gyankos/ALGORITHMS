// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
#include "mdf/print.hpp"

namespace mdf {

std::ostream& operator<<(std::ostream& os, Aop op) {
    switch (op) {
        case Aop::sum: return os << '+';
        case Aop::dif: return os << '-';
        case Aop::tim: return os << '*';
    }
    return os;
}

std::ostream& operator<<(std::ostream& os, Bop op) { return os << (op == Bop::aand ? "∧" : "∨"); }
std::ostream& operator<<(std::ostream& os, Rop op) { return os << (op == Rop::Ge ? "≥" : "≤"); }

std::ostream& operator<<(std::ostream& os, const Expr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) return os << "Var " << p->id;
    if (auto p = std::get_if<Expr::Nat>(&n)) return os << "Nat " << p->value;
    const auto& v = std::get<Expr::Val>(n);
    return os << '(' << v.lhs << ' ' << v.op << ' ' << v.rhs << ')';
}

std::ostream& operator<<(std::ostream& os, const BExpr& b) {
    const auto& n = b.node();
    if (std::holds_alternative<BExpr::TT>(n)) return os << "⊤";
    if (std::holds_alternative<BExpr::FF>(n)) return os << "⊥";
    if (auto p = std::get_if<BExpr::Not>(&n)) return os << "¬" << p->arg;
    if (auto p = std::get_if<BExpr::BVal>(&n)) return os << '(' << p->lhs << ' ' << p->op << ' ' << p->rhs << ')';
    const auto& a = std::get<BExpr::AVal>(n);
    return os << '(' << a.lhs << ' ' << a.op << ' ' << a.rhs << ')';
}

std::ostream& operator<<(std::ostream& os, const Stm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<Stm::Assign>(&n)) return os << p->var << " <- " << p->value;
    if (std::holds_alternative<Stm::Skip>(n)) return os << "skip";
    if (auto p = std::get_if<Stm::Concat>(&n)) return os << '(' << p->first << "; " << p->second << ')';
    if (auto p = std::get_if<Stm::Ifte>(&n))
        return os << "(se " << p->cond << " allora " << p->then_branch << " altri " << p->else_branch << ')';
    const auto& w = std::get<Stm::While>(n);
    return os << "(While " << w.cond << " do " << w.body << " done)";
}

std::ostream& operator<<(std::ostream& os, const IdxStm& s) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n))
        return os << "⌊" << p->var << " <- " << p->value << "⌋^" << p->label;
    if (auto p = std::get_if<IdxStm::Skip>(&n)) return os << "⌊skip⌋^" << p->label;
    if (auto p = std::get_if<IdxStm::Concat>(&n)) return os << '(' << p->first << " ;; " << p->second << ')';
    if (auto p = std::get_if<IdxStm::Ifte>(&n))
        return os << "(se ⌊" << p->cond << "⌋^" << p->label << " allora " << p->then_branch << " altri "
                  << p->else_branch << ')';
    const auto& w = std::get<IdxStm::While>(n);
    return os << "(While ⌊" << w.cond << "⌋^" << w.label << " do " << w.body << " done)";
}

std::ostream& operator<<(std::ostream& os, const Block& b) {
    if (auto p = std::get_if<AAssign>(&b))
        return os << "⌈" << p->var << " <- " << p->value << "⌉^" << p->label;
    if (auto p = std::get_if<ABVal>(&b)) return os << "⌈" << p->cond << "⌉^" << p->label;
    return os << "⌈skip⌉^" << std::get<ASkip>(b).label;
}

std::ostream& operator<<(std::ostream& os, const LabelExt& l) {
    if (l.is_wat) return os << '?';
    return os << l.label;
}

}  // namespace mdf
