// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Inductive types of dataflow/dataflow.ma:
//   rop, aop, bop        -> enum classes
//   expr, bexpr          -> immutable trees (Expr, BExpr) over std::variant
//   stm, idxstm          -> immutable trees (Stm, IdxStm) over std::variant
//   asset                -> Block (non-recursive std::variant)
//
// Every type gets structural equality (==), a total order (<=>) and a
// std::hash specialisation, so it can be stored in std::set / std::unordered_set.
// The *Matita* equality functions (rop_e, aop_e, bop_e, expr_e, bexpr_e,
// asset_e) are provided separately and are what the analyses use: expr_e in
// particular is NOT structural equality (see its comment).
#pragma once

#include <compare>
#include <cstddef>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <variant>

#include "mdf/list_ops.hpp"
#include "mdf/numeric.hpp"
#include "mdf/safe_math.hpp"

namespace mdf {

// ---------------------------------------------------------------------------
// Operators
// ---------------------------------------------------------------------------

/// `inductive rop`: relational operators.  Ge and Le are the original ones;
/// Lt, Gt, Eq, Ne are an extension.  All six are decided from one three-way
/// comparison (with floating-point tolerance when a Real is involved, see
/// compare_tolerant in mdf/safe_math.hpp), so !(a < b) is exactly a >= b.
enum class Rop { Ge, Le, Lt, Gt, Eq, Ne };

/// Whether `op` holds for a three-way comparison result c (-1, 0, 1).
constexpr bool rop_holds(Rop op, int c) noexcept {
    switch (op) {
        case Rop::Ge: return c >= 0;
        case Rop::Le: return c <= 0;
        case Rop::Lt: return c < 0;
        case Rop::Gt: return c > 0;
        case Rop::Eq: return c == 0;
        case Rop::Ne: return c != 0;
    }
    return false;
}
/// The relation that holds exactly when `op` does not.
constexpr Rop rop_negate(Rop op) noexcept {
    switch (op) {
        case Rop::Ge: return Rop::Lt;
        case Rop::Le: return Rop::Gt;
        case Rop::Lt: return Rop::Ge;
        case Rop::Gt: return Rop::Le;
        case Rop::Eq: return Rop::Ne;
        case Rop::Ne: return Rop::Eq;
    }
    return op;
}
/// The relation with its operands swapped: a op b  ⇔  b (rop_swap op) a.
constexpr Rop rop_swap(Rop op) noexcept {
    switch (op) {
        case Rop::Ge: return Rop::Le;
        case Rop::Le: return Rop::Ge;
        case Rop::Lt: return Rop::Gt;
        case Rop::Gt: return Rop::Lt;
        default: return op;
    }
}
/// `inductive aop`: arithmetic operators.
enum class Aop { sum, dif, tim };
/// `inductive bop`: boolean connectives.
enum class Bop { aand, oor };

constexpr bool rop_e(Rop x, Rop y) noexcept { return x == y; }
constexpr bool aop_e(Aop x, Aop y) noexcept { return x == y; }
constexpr bool bop_e(Bop x, Bop y) noexcept { return x == y; }

namespace detail {
inline std::size_t hash_mix(std::size_t seed, std::size_t v) noexcept {
    return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}
}  // namespace detail

// ---------------------------------------------------------------------------
// expr
// ---------------------------------------------------------------------------

/// The named constants of the extended language.
enum class Constant { pi, e };

/// `inductive expr ≝ Var : nat → expr | Nat : nat → expr | Val : expr → aop → expr → expr`,
/// extended (not in the Matita original) with
///   Num    a literal of the numeric tower (integer, rational or real),
///   Const  π or e,
///   App    a function applied to its arguments (division, powers, sqrt, log, sin, …).
class Expr {
public:
    struct Var { nat id; };
    struct Nat { nat value; };
    struct Val;
    struct Num { Number value; };
    struct Const { Constant c; };
    struct App;
    using Node = std::variant<Var, Nat, Val, Num, Const, App>;

    Expr(Var v);
    Expr(Nat n);
    Expr(Val v);
    Expr(Num n);
    Expr(Const c);
    Expr(App a);  ///< throws std::invalid_argument if the number of arguments is not fn_arity

    const Node& node() const noexcept;
    bool is_var() const noexcept;
    bool is_nat() const noexcept;
    bool is_val() const noexcept;
    bool is_app() const noexcept;

    friend bool operator==(const Expr& a, const Expr& b);
    friend std::strong_ordering operator<=>(const Expr& a, const Expr& b);
    std::size_t hash() const noexcept { return hash_; }

private:
    std::shared_ptr<const Node> node_;
    std::size_t hash_ = 0;
};

struct Expr::Val {
    Expr lhs;
    Aop op;
    Expr rhs;
};

/// An external function, not of the language: a verified private function (a Christine function
/// compiled into a service), applied in one step to its arguments.  Its cost is not the step's: it is
/// certified apart (the statement carries it).
struct Extern {
    std::string name;
    std::size_t arity = 0;
    std::function<Safe(const std::vector<Number>&)> apply;
    bool natural = true;  ///< its results are naturals (abstractly, [0, +inf))
    /// its results lie in [lo, hi] (abstractly; nullopt: by `natural`) -- a Christine function's
    /// Peano result is a 64-bit word, [0, 2^63 - 1]
    std::optional<std::pair<Rational, Rational>> range;
    /// the cost of a call on these arguments (the steps of its own machine), added to the step's
    std::function<std::size_t(const std::vector<Number>&)> cost;
    /// The operations on structured values (mdf/data.hpp) are externs too, of one step each:
    /// construct Type.Ctor(…) or a tuple (…), project e.i, test e is Type.Ctor, trap (unreachable)
    /// checked(f(…)), defined(f(…)): the two results of `x, ok := f(…)` for a partial f -- its
    /// value (the safe value outside its domain) and whether it was defined (1) or not (0); both
    /// admissible: the inadmissibility is ok's to report, and the program's to test
    enum class Builtin { none, construct, project, test, trap, checked, defined };
    Builtin builtin = Builtin::none;
    std::string tag;        ///< construct, test: "Type.Ctor" ("" a tuple)
    std::size_t index = 0;  ///< project
};

struct Expr::App {
    Fn fn;
    std::vector<Expr> args;
    std::shared_ptr<const Extern> ext;  ///< set: the external function applied (fn is ignored)
};

inline const Expr::Node& Expr::node() const noexcept { return *node_; }

// ---------------------------------------------------------------------------
// bexpr
// ---------------------------------------------------------------------------

/// `inductive bexpr ≝ tt | ff | Not | BVal : bexpr → bop → bexpr → bexpr | AVal : expr → rop → expr → bexpr`.
class BExpr {
public:
    struct TT {};
    struct FF {};
    struct Not;
    struct BVal;
    struct AVal;
    using Node = std::variant<TT, FF, Not, BVal, AVal>;

    BExpr(TT);
    BExpr(FF);
    BExpr(Not n);
    BExpr(BVal b);
    BExpr(AVal a);

    const Node& node() const noexcept;

    friend bool operator==(const BExpr& a, const BExpr& b);
    friend std::strong_ordering operator<=>(const BExpr& a, const BExpr& b);
    std::size_t hash() const noexcept { return hash_; }

private:
    std::shared_ptr<const Node> node_;
    std::size_t hash_ = 0;
};

struct BExpr::Not { BExpr arg; };
struct BExpr::BVal { BExpr lhs; Bop op; BExpr rhs; };
struct BExpr::AVal { Expr lhs; Rop op; Expr rhs; };

inline const BExpr::Node& BExpr::node() const noexcept { return *node_; }

// ---------------------------------------------------------------------------
// stm
// ---------------------------------------------------------------------------

/// `inductive stm ≝ assign | dskip | concat | ifte | while`.
class Stm {
public:
    struct Assign { nat var; Expr value; };
    struct Skip {};
    struct Concat;
    struct Ifte;
    struct While;
    using Node = std::variant<Assign, Skip, Concat, Ifte, While>;

    Stm(Assign a);
    Stm(Skip);
    Stm(Concat c);
    Stm(Ifte i);
    Stm(While w);

    const Node& node() const noexcept;

    friend bool operator==(const Stm& a, const Stm& b);
    std::size_t hash() const noexcept { return hash_; }

private:
    std::shared_ptr<const Node> node_;
    std::size_t hash_ = 0;
};

struct Stm::Concat { Stm first; Stm second; };
struct Stm::Ifte { BExpr cond; Stm then_branch; Stm else_branch; };
struct Stm::While { BExpr cond; Stm body; };

inline const Stm::Node& Stm::node() const noexcept { return *node_; }

// ---------------------------------------------------------------------------
// idxstm (labelled statements)
// ---------------------------------------------------------------------------

/// `inductive idxstm ≝ iassign | idskip | iconcat | iifte | iwhile` (labelled statements).
class IdxStm {
public:
    struct Assign { nat label; nat var; Expr value; };
    struct Skip { nat label; };
    struct Concat;
    struct Ifte;
    struct While;
    using Node = std::variant<Assign, Skip, Concat, Ifte, While>;

    IdxStm(Assign a);
    IdxStm(Skip s);
    IdxStm(Concat c);
    IdxStm(Ifte i);
    IdxStm(While w);

    const Node& node() const noexcept;

    friend bool operator==(const IdxStm& a, const IdxStm& b);
    std::size_t hash() const noexcept { return hash_; }

private:
    std::shared_ptr<const Node> node_;
    std::size_t hash_ = 0;
};

struct IdxStm::Concat { IdxStm first; IdxStm second; };
struct IdxStm::Ifte { nat label; BExpr cond; IdxStm then_branch; IdxStm else_branch; };
struct IdxStm::While { nat label; BExpr cond; IdxStm body; };

inline const IdxStm::Node& IdxStm::node() const noexcept { return *node_; }

// ---------------------------------------------------------------------------
// asset (elementary blocks)
// ---------------------------------------------------------------------------

/// `inductive asset ≝ aassign : nat → nat → expr → asset | abval : nat → bexpr → asset | askip : nat → asset`.
struct AAssign {
    nat label;
    nat var;
    Expr value;
    friend bool operator==(const AAssign&, const AAssign&) = default;
    friend std::strong_ordering operator<=>(const AAssign&, const AAssign&) = default;
};
struct ABVal {
    nat label;
    BExpr cond;
    friend bool operator==(const ABVal&, const ABVal&) = default;
    friend std::strong_ordering operator<=>(const ABVal&, const ABVal&) = default;
};
struct ASkip {
    nat label;
    friend bool operator==(const ASkip&, const ASkip&) = default;
    friend std::strong_ordering operator<=>(const ASkip&, const ASkip&) = default;
};
using Block = std::variant<AAssign, ABVal, ASkip>;

/// `get_label_of_asset`.
nat get_label_of_asset(const Block& b) noexcept;

/// `isAAssign` (RDan.ma).
inline bool isAAssign(const Block& b) noexcept { return std::holds_alternative<AAssign>(b); }

// ---------------------------------------------------------------------------
// Matita equality functions (used by the analyses)
// ---------------------------------------------------------------------------

/// `expr_e`, reproduced literally.  Note the original definition:
///   Var a   vs Var c   ⇒ a = c
///   Nat a   vs Var c   ⇒ a = c      (!)
///   Nat a   vs Nat c   ⇒ false      (!)
///   Val ... vs Val ... ⇒ componentwise
/// so it is neither reflexive on Nat nor symmetric.  Use operator== for real
/// structural equality.  The extension constructors are compared structurally:
/// Num vs Num by value (kind included), Const vs Const, App vs App by function and
/// argument-wise expr_e (like Val).
bool expr_e(const Expr& x, const Expr& y);
/// `bexpr_e`.
bool bexpr_e(const BExpr& x, const BExpr& y);
/// `asset_e`.
bool asset_e(const Block& a, const Block& b);

// ---------------------------------------------------------------------------
// Builders and the notation of dataflow.ma
// ---------------------------------------------------------------------------

inline Expr Var(nat n) { return Expr(Expr::Var{n}); }
inline Expr Nat(nat n) { return Expr(Expr::Nat{n}); }
inline Expr Val(Expr a, Aop op, Expr b) { return Expr(Expr::Val{std::move(a), op, std::move(b)}); }

// Extension: numeric literals, constants and functions.
inline Expr Num(Number n) { return Expr(Expr::Num{std::move(n)}); }
inline Expr Int(long long n) { return Num(Number(n)); }
/// The exact rational n/d (throws std::domain_error if d == 0).
inline Expr Rat(long long n, long long d) { return Num(Number(Rational(BigInt(n), BigInt(d)))); }
/// An inexact real literal (throws std::domain_error if not finite).
inline Expr Real(double d) { return Num(Number::real(d)); }
inline Expr Pi() { return Expr(Expr::Const{Constant::pi}); }
inline Expr E() { return Expr(Expr::Const{Constant::e}); }
inline Expr call(Fn f, std::vector<Expr> args) { return Expr(Expr::App{f, std::move(args)}); }
inline Expr call(std::shared_ptr<const Extern> f, std::vector<Expr> args) { return Expr(Expr::App{Fn::add, std::move(args), std::move(f)}); }
inline Expr call(Fn f, Expr x) { return call(f, std::vector<Expr>{std::move(x)}); }
inline Expr call(Fn f, Expr x, Expr y) { return call(f, std::vector<Expr>{std::move(x), std::move(y)}); }

inline Expr operator/(Expr a, Expr b) { return call(Fn::div, std::move(a), std::move(b)); }
inline Expr operator-(Expr a) { return call(Fn::neg, std::move(a)); }
inline Expr idiv(Expr a, Expr b) { return call(Fn::idiv, std::move(a), std::move(b)); }
inline Expr mod(Expr a, Expr b) { return call(Fn::mod, std::move(a), std::move(b)); }
inline Expr pow(Expr a, Expr b) { return call(Fn::pow, std::move(a), std::move(b)); }
inline Expr abs(Expr a) { return call(Fn::abs, std::move(a)); }
inline Expr sign(Expr a) { return call(Fn::sign, std::move(a)); }
inline Expr floor(Expr a) { return call(Fn::floor, std::move(a)); }
inline Expr ceil(Expr a) { return call(Fn::ceil, std::move(a)); }
inline Expr round(Expr a) { return call(Fn::round, std::move(a)); }
inline Expr trunc(Expr a) { return call(Fn::trunc, std::move(a)); }
inline Expr min(Expr a, Expr b) { return call(Fn::min, std::move(a), std::move(b)); }
inline Expr max(Expr a, Expr b) { return call(Fn::max, std::move(a), std::move(b)); }
inline Expr sqrt(Expr a) { return call(Fn::sqrt, std::move(a)); }
inline Expr root(Expr a, Expr n) { return call(Fn::root, std::move(a), std::move(n)); }
inline Expr exp(Expr a) { return call(Fn::exp, std::move(a)); }
inline Expr log(Expr a) { return call(Fn::log, std::move(a)); }
inline Expr log2(Expr a) { return call(Fn::log2, std::move(a)); }
inline Expr log10(Expr a) { return call(Fn::log10, std::move(a)); }
inline Expr logb(Expr a, Expr base) { return call(Fn::logb, std::move(a), std::move(base)); }
inline Expr sin(Expr a) { return call(Fn::sin, std::move(a)); }
inline Expr cos(Expr a) { return call(Fn::cos, std::move(a)); }
inline Expr tan(Expr a) { return call(Fn::tan, std::move(a)); }
inline Expr cot(Expr a) { return call(Fn::cot, std::move(a)); }
inline Expr sec(Expr a) { return call(Fn::sec, std::move(a)); }
inline Expr csc(Expr a) { return call(Fn::csc, std::move(a)); }
inline Expr asin(Expr a) { return call(Fn::asin, std::move(a)); }
inline Expr acos(Expr a) { return call(Fn::acos, std::move(a)); }
inline Expr atan(Expr a) { return call(Fn::atan, std::move(a)); }
inline Expr atan2(Expr y, Expr x) { return call(Fn::atan2, std::move(y), std::move(x)); }
inline Expr sinh(Expr a) { return call(Fn::sinh, std::move(a)); }
inline Expr cosh(Expr a) { return call(Fn::cosh, std::move(a)); }
inline Expr tanh(Expr a) { return call(Fn::tanh, std::move(a)); }
inline Expr asinh(Expr a) { return call(Fn::asinh, std::move(a)); }
inline Expr acosh(Expr a) { return call(Fn::acosh, std::move(a)); }
inline Expr atanh(Expr a) { return call(Fn::atanh, std::move(a)); }
inline Expr hypot(Expr a, Expr b) { return call(Fn::hypot, std::move(a), std::move(b)); }
inline Expr gamma(Expr a) { return call(Fn::gamma, std::move(a)); }
inline Expr fact(Expr a) { return call(Fn::fact, std::move(a)); }

inline BExpr tt() { return BExpr(BExpr::TT{}); }  ///< ⊤
inline BExpr ff() { return BExpr(BExpr::FF{}); }  ///< ⊥
inline BExpr Not(BExpr b) { return BExpr(BExpr::Not{std::move(b)}); }
inline BExpr BVal(BExpr a, Bop op, BExpr b) { return BExpr(BExpr::BVal{std::move(a), op, std::move(b)}); }
inline BExpr AVal(Expr a, Rop op, Expr b) { return BExpr(BExpr::AVal{std::move(a), op, std::move(b)}); }

/// interpretation "Aexp plus/minus/times": x + y = Val x sum y, etc.
inline Expr operator+(Expr a, Expr b) { return Val(std::move(a), Aop::sum, std::move(b)); }
inline Expr operator-(Expr a, Expr b) { return Val(std::move(a), Aop::dif, std::move(b)); }
inline Expr operator*(Expr a, Expr b) { return Val(std::move(a), Aop::tim, std::move(b)); }
/// interpretation "Bexp less/greater or equal": x ≤ y = AVal x Le y, x ≥ y = AVal x Ge y.
inline BExpr operator<=(Expr a, Expr b) { return AVal(std::move(a), Rop::Le, std::move(b)); }
inline BExpr operator>=(Expr a, Expr b) { return AVal(std::move(a), Rop::Ge, std::move(b)); }
/// The other relations as functions: on Expr, C++ == and < are structural equality and
/// ordering (used by std::set and friends), so they cannot build tests.
inline BExpr le(Expr a, Expr b) { return AVal(std::move(a), Rop::Le, std::move(b)); }
inline BExpr ge(Expr a, Expr b) { return AVal(std::move(a), Rop::Ge, std::move(b)); }
inline BExpr lt(Expr a, Expr b) { return AVal(std::move(a), Rop::Lt, std::move(b)); }
inline BExpr gt(Expr a, Expr b) { return AVal(std::move(a), Rop::Gt, std::move(b)); }
inline BExpr eq(Expr a, Expr b) { return AVal(std::move(a), Rop::Eq, std::move(b)); }
inline BExpr ne(Expr a, Expr b) { return AVal(std::move(a), Rop::Ne, std::move(b)); }
/// interpretation "Bexp not/and/or".
inline BExpr operator!(BExpr a) { return Not(std::move(a)); }
inline BExpr operator&&(BExpr a, BExpr b) { return BVal(std::move(a), Bop::aand, std::move(b)); }
inline BExpr operator||(BExpr a, BExpr b) { return BVal(std::move(a), Bop::oor, std::move(b)); }

/// `var <- val`.
inline Stm assign(nat var, Expr value) { return Stm(Stm::Assign{var, std::move(value)}); }
/// `dskip`.
inline Stm dskip() { return Stm(Stm::Skip{}); }
/// `c1 \jj c2`.
inline Stm concat(Stm a, Stm b) { return Stm(Stm::Concat{std::move(a), std::move(b)}); }
/// `se e allora t altri f`.
inline Stm ifte(BExpr e, Stm t, Stm f) { return Stm(Stm::Ifte{std::move(e), std::move(t), std::move(f)}); }
inline Stm se(BExpr e, Stm t, Stm f) { return ifte(std::move(e), std::move(t), std::move(f)); }
/// `While e do t done`.
inline Stm while_(BExpr e, Stm t) { return Stm(Stm::While{std::move(e), std::move(t)}); }
inline Stm While(BExpr e, Stm t) { return while_(std::move(e), std::move(t)); }

/// `c1 \jj c2`: like the Matita notation, C++ `>>` is left associative,
/// so `a >> b >> c` is `concat (concat a b) c`, as `a \jj b \jj c` is in Matita.
inline Stm operator>>(Stm a, Stm b) { return concat(std::move(a), std::move(b)); }

}  // namespace mdf

// ---------------------------------------------------------------------------
// std::hash specialisations
// ---------------------------------------------------------------------------

template <> struct std::hash<mdf::Expr> {
    std::size_t operator()(const mdf::Expr& e) const noexcept { return e.hash(); }
};
template <> struct std::hash<mdf::BExpr> {
    std::size_t operator()(const mdf::BExpr& e) const noexcept { return e.hash(); }
};
template <> struct std::hash<mdf::Stm> {
    std::size_t operator()(const mdf::Stm& s) const noexcept { return s.hash(); }
};
template <> struct std::hash<mdf::IdxStm> {
    std::size_t operator()(const mdf::IdxStm& s) const noexcept { return s.hash(); }
};
template <> struct std::hash<mdf::AAssign> {
    std::size_t operator()(const mdf::AAssign& b) const noexcept {
        using mdf::detail::hash_mix;
        return hash_mix(hash_mix(std::hash<mdf::nat>{}(b.label), std::hash<mdf::nat>{}(b.var)), b.value.hash());
    }
};
template <> struct std::hash<mdf::ABVal> {
    std::size_t operator()(const mdf::ABVal& b) const noexcept {
        return mdf::detail::hash_mix(std::hash<mdf::nat>{}(b.label), b.cond.hash());
    }
};
template <> struct std::hash<mdf::ASkip> {
    std::size_t operator()(const mdf::ASkip& b) const noexcept { return std::hash<mdf::nat>{}(b.label); }
};
