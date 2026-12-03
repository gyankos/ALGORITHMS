// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
#include "mdf/syntax.hpp"

#include <algorithm>
#include <stdexcept>
#include <string>
#include <type_traits>

namespace mdf {

namespace {

using detail::hash_mix;

std::size_t h_nat(nat n) noexcept { return std::hash<nat>{}(n); }
template <class E>
std::size_t h_enum(E e) noexcept {
    return std::hash<int>{}(static_cast<int>(e));
}

// Compare two variants: first by alternative index, then by payload.
template <class V, class F>
std::strong_ordering compare_variant(const V& a, const V& b, F&& same_kind) {
    if (a.index() != b.index()) return a.index() <=> b.index();
    return same_kind();
}

template <class T>
std::strong_ordering cmp(const T& a, const T& b) {
    if constexpr (std::is_enum_v<T>)
        return static_cast<int>(a) <=> static_cast<int>(b);
    else
        return a <=> b;
}

}  // namespace

// ----------------------------------------------------------------------------- Expr

Expr::Expr(Var v) : node_(std::make_shared<const Node>(v)), hash_(hash_mix(1, h_nat(v.id))) {}
Expr::Expr(Nat n) : node_(std::make_shared<const Node>(n)), hash_(hash_mix(2, h_nat(n.value))) {}
Expr::Expr(Val v)
    : hash_(hash_mix(hash_mix(hash_mix(3, v.lhs.hash()), h_enum(v.op)), v.rhs.hash())) {
    node_ = std::make_shared<const Node>(std::move(v));
}

Expr::Expr(Num n) : hash_(hash_mix(4, n.value.hash())) { node_ = std::make_shared<const Node>(std::move(n)); }
Expr::Expr(Const c) : node_(std::make_shared<const Node>(c)), hash_(hash_mix(5, h_enum(c.c))) {}
Expr::Expr(App a) {
    if (a.ext ? a.args.size() != a.ext->arity : static_cast<int>(a.args.size()) != fn_arity(a.fn))
        throw std::invalid_argument("wrong number of arguments for " + (a.ext ? a.ext->name : std::string(fn_name(a.fn))));
    std::size_t h = a.ext ? hash_mix(7, std::hash<std::string>{}(a.ext->name)) : hash_mix(6, h_enum(a.fn));
    for (const Expr& x : a.args) h = hash_mix(h, x.hash());
    hash_ = h;
    node_ = std::make_shared<const Node>(std::move(a));
}

bool Expr::is_app() const noexcept { return std::holds_alternative<App>(*node_); }
bool Expr::is_var() const noexcept { return std::holds_alternative<Var>(*node_); }
bool Expr::is_nat() const noexcept { return std::holds_alternative<Nat>(*node_); }
bool Expr::is_val() const noexcept { return std::holds_alternative<Val>(*node_); }

bool operator==(const Expr& a, const Expr& b) {
    if (a.node_ == b.node_) return true;
    if (a.hash_ != b.hash_) return false;
    return (a <=> b) == 0;
}

std::strong_ordering operator<=>(const Expr& a, const Expr& b) {
    if (a.node_ == b.node_) return std::strong_ordering::equal;
    const auto& x = *a.node_;
    const auto& y = *b.node_;
    return compare_variant(x, y, [&]() -> std::strong_ordering {
        if (auto p = std::get_if<Expr::Var>(&x)) return p->id <=> std::get<Expr::Var>(y).id;
        if (auto p = std::get_if<Expr::Nat>(&x)) return p->value <=> std::get<Expr::Nat>(y).value;
        if (auto p = std::get_if<Expr::Num>(&x)) return p->value <=> std::get<Expr::Num>(y).value;
        if (auto p = std::get_if<Expr::Const>(&x)) return cmp(p->c, std::get<Expr::Const>(y).c);
        if (auto p = std::get_if<Expr::App>(&x)) {
            const auto& q = std::get<Expr::App>(y);
            if (p->ext || q.ext) {
                if (!p->ext) return std::strong_ordering::less;
                if (!q.ext) return std::strong_ordering::greater;
                if (auto c = p->ext->name <=> q.ext->name; c != 0) return c;
            } else if (auto c = cmp(p->fn, q.fn); c != 0) return c;
            for (std::size_t k = 0; k < p->args.size() && k < q.args.size(); ++k)
                if (auto c = p->args[k] <=> q.args[k]; c != 0) return c;
            return p->args.size() <=> q.args.size();
        }
        const auto& u = std::get<Expr::Val>(x);
        const auto& v = std::get<Expr::Val>(y);
        if (auto c = u.lhs <=> v.lhs; c != 0) return c;
        if (auto c = cmp(u.op, v.op); c != 0) return c;
        return u.rhs <=> v.rhs;
    });
}

// ----------------------------------------------------------------------------- BExpr

BExpr::BExpr(TT) : node_(std::make_shared<const Node>(TT{})), hash_(11) {}
BExpr::BExpr(FF) : node_(std::make_shared<const Node>(FF{})), hash_(12) {}
BExpr::BExpr(Not n) : hash_(hash_mix(13, n.arg.hash())) { node_ = std::make_shared<const Node>(std::move(n)); }
BExpr::BExpr(BVal b) : hash_(hash_mix(hash_mix(hash_mix(14, b.lhs.hash()), h_enum(b.op)), b.rhs.hash())) {
    node_ = std::make_shared<const Node>(std::move(b));
}
BExpr::BExpr(AVal a) : hash_(hash_mix(hash_mix(hash_mix(15, a.lhs.hash()), h_enum(a.op)), a.rhs.hash())) {
    node_ = std::make_shared<const Node>(std::move(a));
}

bool operator==(const BExpr& a, const BExpr& b) {
    if (a.node_ == b.node_) return true;
    if (a.hash_ != b.hash_) return false;
    return (a <=> b) == 0;
}

std::strong_ordering operator<=>(const BExpr& a, const BExpr& b) {
    if (a.node_ == b.node_) return std::strong_ordering::equal;
    const auto& x = *a.node_;
    const auto& y = *b.node_;
    return compare_variant(x, y, [&]() -> std::strong_ordering {
        if (auto p = std::get_if<BExpr::Not>(&x)) return p->arg <=> std::get<BExpr::Not>(y).arg;
        if (auto p = std::get_if<BExpr::BVal>(&x)) {
            const auto& q = std::get<BExpr::BVal>(y);
            if (auto c = p->lhs <=> q.lhs; c != 0) return c;
            if (auto c = cmp(p->op, q.op); c != 0) return c;
            return p->rhs <=> q.rhs;
        }
        if (auto p = std::get_if<BExpr::AVal>(&x)) {
            const auto& q = std::get<BExpr::AVal>(y);
            if (auto c = p->lhs <=> q.lhs; c != 0) return c;
            if (auto c = cmp(p->op, q.op); c != 0) return c;
            return p->rhs <=> q.rhs;
        }
        return std::strong_ordering::equal;  // TT / FF
    });
}

// ----------------------------------------------------------------------------- Stm

Stm::Stm(Assign a) : hash_(hash_mix(hash_mix(21, h_nat(a.var)), a.value.hash())) {
    node_ = std::make_shared<const Node>(std::move(a));
}
Stm::Stm(Skip) : node_(std::make_shared<const Node>(Skip{})), hash_(22) {}
Stm::Stm(Concat c) : hash_(hash_mix(hash_mix(23, c.first.hash()), c.second.hash())) {
    node_ = std::make_shared<const Node>(std::move(c));
}
Stm::Stm(Ifte i)
    : hash_(hash_mix(hash_mix(hash_mix(24, i.cond.hash()), i.then_branch.hash()), i.else_branch.hash())) {
    node_ = std::make_shared<const Node>(std::move(i));
}
Stm::Stm(While w) : hash_(hash_mix(hash_mix(25, w.cond.hash()), w.body.hash())) {
    node_ = std::make_shared<const Node>(std::move(w));
}

bool operator==(const Stm& a, const Stm& b) {
    if (a.node_ == b.node_) return true;
    if (a.hash_ != b.hash_) return false;
    const auto& x = *a.node_;
    const auto& y = *b.node_;
    if (x.index() != y.index()) return false;
    if (auto p = std::get_if<Stm::Assign>(&x)) {
        const auto& q = std::get<Stm::Assign>(y);
        return p->var == q.var && p->value == q.value;
    }
    if (auto p = std::get_if<Stm::Concat>(&x)) {
        const auto& q = std::get<Stm::Concat>(y);
        return p->first == q.first && p->second == q.second;
    }
    if (auto p = std::get_if<Stm::Ifte>(&x)) {
        const auto& q = std::get<Stm::Ifte>(y);
        return p->cond == q.cond && p->then_branch == q.then_branch && p->else_branch == q.else_branch;
    }
    if (auto p = std::get_if<Stm::While>(&x)) {
        const auto& q = std::get<Stm::While>(y);
        return p->cond == q.cond && p->body == q.body;
    }
    return true;  // Skip
}

// ----------------------------------------------------------------------------- IdxStm

IdxStm::IdxStm(Assign a) : hash_(hash_mix(hash_mix(hash_mix(31, h_nat(a.label)), h_nat(a.var)), a.value.hash())) {
    node_ = std::make_shared<const Node>(std::move(a));
}
IdxStm::IdxStm(Skip s) : node_(std::make_shared<const Node>(s)), hash_(hash_mix(32, h_nat(s.label))) {}
IdxStm::IdxStm(Concat c) : hash_(hash_mix(hash_mix(33, c.first.hash()), c.second.hash())) {
    node_ = std::make_shared<const Node>(std::move(c));
}
IdxStm::IdxStm(Ifte i)
    : hash_(hash_mix(hash_mix(hash_mix(hash_mix(34, h_nat(i.label)), i.cond.hash()), i.then_branch.hash()),
                     i.else_branch.hash())) {
    node_ = std::make_shared<const Node>(std::move(i));
}
IdxStm::IdxStm(While w) : hash_(hash_mix(hash_mix(hash_mix(35, h_nat(w.label)), w.cond.hash()), w.body.hash())) {
    node_ = std::make_shared<const Node>(std::move(w));
}

bool operator==(const IdxStm& a, const IdxStm& b) {
    if (a.node_ == b.node_) return true;
    if (a.hash_ != b.hash_) return false;
    const auto& x = *a.node_;
    const auto& y = *b.node_;
    if (x.index() != y.index()) return false;
    if (auto p = std::get_if<IdxStm::Assign>(&x)) {
        const auto& q = std::get<IdxStm::Assign>(y);
        return p->label == q.label && p->var == q.var && p->value == q.value;
    }
    if (auto p = std::get_if<IdxStm::Skip>(&x)) return p->label == std::get<IdxStm::Skip>(y).label;
    if (auto p = std::get_if<IdxStm::Concat>(&x)) {
        const auto& q = std::get<IdxStm::Concat>(y);
        return p->first == q.first && p->second == q.second;
    }
    if (auto p = std::get_if<IdxStm::Ifte>(&x)) {
        const auto& q = std::get<IdxStm::Ifte>(y);
        return p->label == q.label && p->cond == q.cond && p->then_branch == q.then_branch &&
               p->else_branch == q.else_branch;
    }
    const auto& p = std::get<IdxStm::While>(x);
    const auto& q = std::get<IdxStm::While>(y);
    return p.label == q.label && p.cond == q.cond && p.body == q.body;
}

// ----------------------------------------------------------------------------- Block

nat get_label_of_asset(const Block& b) noexcept {
    return std::visit([](const auto& x) { return x.label; }, b);
}

// ----------------------------------------------------------------------------- Matita equalities

bool expr_e(const Expr& x, const Expr& y) {
    const auto& a = x.node();
    const auto& b = y.node();
    if (auto p = std::get_if<Expr::Var>(&a)) {
        auto q = std::get_if<Expr::Var>(&b);
        return q && eqb(p->id, q->id);
    }
    if (auto p = std::get_if<Expr::Nat>(&a)) {
        // Original: `Nat a ⇒ match y with [ Var c ⇒ eqb a c | _ ⇒ false]`.
        auto q = std::get_if<Expr::Var>(&b);
        return q && eqb(p->value, q->id);
    }
    // Extension constructors: structural.
    if (auto p = std::get_if<Expr::Num>(&a)) {
        auto q = std::get_if<Expr::Num>(&b);
        return q && p->value == q->value;
    }
    if (auto p = std::get_if<Expr::Const>(&a)) {
        auto q = std::get_if<Expr::Const>(&b);
        return q && p->c == q->c;
    }
    if (auto p = std::get_if<Expr::App>(&a)) {
        auto q = std::get_if<Expr::App>(&b);
        if (!q || !p->ext != !q->ext || p->args.size() != q->args.size()) return false;
        if (p->ext ? p->ext->name != q->ext->name : p->fn != q->fn) return false;
        for (std::size_t k = 0; k < p->args.size(); ++k)
            if (!expr_e(p->args[k], q->args[k])) return false;
        return true;
    }
    const auto& u = std::get<Expr::Val>(a);
    auto v = std::get_if<Expr::Val>(&b);
    if (!v) return false;
    return expr_e(u.lhs, v->lhs) && expr_e(u.rhs, v->rhs) && aop_e(u.op, v->op);
}

bool bexpr_e(const BExpr& x, const BExpr& y) {
    const auto& a = x.node();
    const auto& b = y.node();
    if (std::holds_alternative<BExpr::TT>(a)) return std::holds_alternative<BExpr::TT>(b);
    if (std::holds_alternative<BExpr::FF>(a)) return std::holds_alternative<BExpr::FF>(b);
    if (auto p = std::get_if<BExpr::Not>(&a)) {
        auto q = std::get_if<BExpr::Not>(&b);
        return q && bexpr_e(p->arg, q->arg);
    }
    if (auto p = std::get_if<BExpr::BVal>(&a)) {
        auto q = std::get_if<BExpr::BVal>(&b);
        return q && bexpr_e(p->lhs, q->lhs) && bop_e(p->op, q->op) && bexpr_e(p->rhs, q->rhs);
    }
    const auto& p = std::get<BExpr::AVal>(a);
    auto q = std::get_if<BExpr::AVal>(&b);
    return q && expr_e(p.lhs, q->lhs) && rop_e(p.op, q->op) && expr_e(p.rhs, q->rhs);
}

bool asset_e(const Block& a, const Block& b) {
    if (auto p = std::get_if<AAssign>(&a)) {
        auto q = std::get_if<AAssign>(&b);
        return q && eqb(p->label, q->label) && eqb(p->var, q->var) && expr_e(p->value, q->value);
    }
    if (auto p = std::get_if<ABVal>(&a)) {
        auto q = std::get_if<ABVal>(&b);
        return q && eqb(p->label, q->label) && bexpr_e(p->cond, q->cond);
    }
    auto q = std::get_if<ASkip>(&b);
    return q && eqb(std::get<ASkip>(a).label, q->label);
}

// ----------------------------------------------------------------------------- list helpers

List<nat> make_len_n(nat n) {
    List<nat> out;
    out.reserve(static_cast<std::size_t>(n) + 1);
    for (nat k = 0; k <= n; ++k) out.push_back(k);
    return out;
}

}  // namespace mdf
