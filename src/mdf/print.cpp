// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
#include "mdf/print.hpp"

#include <sstream>

#include "mdf/data.hpp"

namespace mdf {

// --------------------------------------------------------------------------- rendering

namespace {

const char* op_string(Aop op) {
    switch (op) {
        case Aop::sum: return "+";
        case Aop::dif: return "-";
        case Aop::tim: return "*";
    }
    return "?";
}

bool needs_parens(const Expr& e) {
    if (e.is_val()) return true;
    if (auto a = std::get_if<Expr::App>(&e.node())) return !a->ext && (a->fn == Fn::div || a->fn == Fn::pow || a->fn == Fn::neg);
    if (auto n = std::get_if<Expr::Num>(&e.node())) return n->value.sign() < 0 || n->value.kind() == Number::Kind::Rat;
    return false;
}

std::string operand(const Expr& e) { return needs_parens(e) ? "(" + to_source(e) + ")" : to_source(e); }

std::string b_operand(const BExpr& b) {
    return std::holds_alternative<BExpr::BVal>(b.node()) ? "(" + to_source(b) + ")" : to_source(b);
}

}  // namespace

std::string to_source(const Expr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) return "x" + std::to_string(p->id);
    if (auto p = std::get_if<Expr::Nat>(&n)) return std::to_string(p->value);
    if (auto p = std::get_if<Expr::Num>(&n)) return p->value.to_string();
    if (auto p = std::get_if<Expr::Const>(&n)) return p->c == Constant::pi ? "pi" : "e";
    if (auto p = std::get_if<Expr::App>(&n)) {
        if (p->ext) {
            if (p->ext->builtin != Extern::Builtin::none) {
                std::vector<std::string> as;
                for (const auto& a : p->args) as.push_back(to_source(a));
                return data::show(*p->ext, as);
            }
            std::string s = p->ext->name + "(";
            for (std::size_t k = 0; k < p->args.size(); ++k) s += (k ? "," : "") + to_source(p->args[k]);
            return s + ")";
        }
        if (p->fn == Fn::div) return operand(p->args[0]) + "/" + operand(p->args[1]);
        if (p->fn == Fn::pow) return operand(p->args[0]) + "^" + operand(p->args[1]);
        if (p->fn == Fn::neg) return "-" + operand(p->args[0]);
        std::string s = std::string(fn_name(p->fn)) + "(";
        for (std::size_t k = 0; k < p->args.size(); ++k) s += (k ? "," : "") + to_source(p->args[k]);
        return s + ")";
    }
    const auto& v = std::get<Expr::Val>(n);
    return operand(v.lhs) + op_string(v.op) + operand(v.rhs);
}

std::string to_source(const BExpr& b) {
    const auto& n = b.node();
    if (std::holds_alternative<BExpr::TT>(n)) return "true";
    if (std::holds_alternative<BExpr::FF>(n)) return "false";
    if (auto p = std::get_if<BExpr::Not>(&n)) return "!(" + to_source(p->arg) + ")";
    if (auto p = std::get_if<BExpr::BVal>(&n))
        return b_operand(p->lhs) + (p->op == Bop::aand ? "&&" : "||") + b_operand(p->rhs);
    const auto& a = std::get<BExpr::AVal>(n);
    return to_source(a.lhs) + rop_source(a.op) + to_source(a.rhs);
}


std::ostream& operator<<(std::ostream& os, Aop op) {
    switch (op) {
        case Aop::sum: return os << '+';
        case Aop::dif: return os << '-';
        case Aop::tim: return os << '*';
    }
    return os;
}

std::ostream& operator<<(std::ostream& os, Bop op) { return os << (op == Bop::aand ? "∧" : "∨"); }
std::ostream& operator<<(std::ostream& os, Rop op) {
    switch (op) {
        case Rop::Ge: return os << "\u2265";
        case Rop::Le: return os << "\u2264";
        case Rop::Lt: return os << '<';
        case Rop::Gt: return os << '>';
        case Rop::Eq: return os << '=';
        case Rop::Ne: return os << "\u2260";
    }
    return os;
}

const char* rop_source(Rop op) noexcept {
    switch (op) {
        case Rop::Ge: return ">=";
        case Rop::Le: return "<=";
        case Rop::Lt: return "<";
        case Rop::Gt: return ">";
        case Rop::Eq: return "==";
        case Rop::Ne: return "!=";
    }
    return "?";
}

std::ostream& operator<<(std::ostream& os, const Expr& e) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) return os << "Var " << p->id;
    if (auto p = std::get_if<Expr::Nat>(&n)) return os << "Nat " << p->value;
    if (auto p = std::get_if<Expr::Num>(&n)) return os << kind_name(p->value.kind()) << ' ' << p->value.to_string();
    if (auto p = std::get_if<Expr::Const>(&n)) return os << (p->c == Constant::pi ? "\u03c0" : "e");
    if (auto p = std::get_if<Expr::App>(&n)) {
        if (p->ext) {
            if (p->ext->builtin != Extern::Builtin::none) {
                std::vector<std::string> as;
                for (const auto& a : p->args) {
                    std::ostringstream x;
                    x << a;
                    as.push_back(x.str());
                }
                return os << data::show(*p->ext, as);
            }
            os << p->ext->name << '(';
            for (std::size_t k = 0; k < p->args.size(); ++k) os << (k ? ", " : "") << p->args[k];
            return os << ')';
        }
        if (p->fn == Fn::div) return os << '(' << p->args[0] << " / " << p->args[1] << ')';
        os << fn_name(p->fn) << '(';
        for (std::size_t k = 0; k < p->args.size(); ++k) os << (k ? ", " : "") << p->args[k];
        return os << ')';
    }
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
