// formallogic -- total ("safe") arithmetic and mathematical functions on Number.
// GNU GPL v3 or later (see COPYING).
//
// Every operation returns a Safe: a value that is always a valid real number
// (never NaN, never ±inf), and admissible = 1 if the operation was defined at
// its arguments, 0 otherwise.  For an inadmissible operation the value is the
// one used by Lean's Mathlib for its total functions:
//
//   * the real part of the principal complex value, when there is one:
//       sqrt(-4) = 0, log(-x) = log|x|, asin(2) = π/2, acos(2) = 0, acos(-2) = π,
//       (-8)^(1/3) = 1, acosh(0.5) = 0, atanh(2) = ½·log 3, root(-16, 4) = √2;
//   * 0 when there is no value at all:
//       x/0, idiv(x,0), log 0, atan2(0,0), tan/sec at a pole, cot/csc at a pole,
//       atanh(±1), Γ at 0, -1, -2, …, 0^y for y < 0;
//     except mod(x, 0) = x (Lean: x % 0 = x);
//   * ±the largest finite double when an inexact result overflows.
//
// Exactness: with exact arguments (Nat, Int, Rat) the result is exact whenever
// the true result is rational and recognisable (sums, products, quotients,
// integer powers, perfect roots, floor/ceil/round, n!, Γ(n), and f(0) / f(1)
// for the elementary functions); otherwise it is an inexact Real (a double).
//
// Tolerance (MathConfig::tolerance, default 1e-12) applies only to inexact
// arguments:
//   * poles at irrational points: tan, sec at π/2 + kπ (|cos x| <= tol·max(1,|x|)),
//     cot, csc at kπ (|sin x| <= tol·max(1,|x|));
//   * rounding just outside a domain edge is snapped to the edge and admissible:
//     sqrt / even roots in [-tol, 0), asin / acos in (1, 1 + tol], acosh in [1 - tol, 1).
// All other tests are exact: 1/1e-300 and log(1e-300) are admissible.
#pragma once

#include <cstddef>
#include <optional>
#include <string>
#include <vector>

#include "mdf/numeric.hpp"

namespace mdf {

struct MathConfig {
    double tolerance = 1e-12;
    /// Comparisons involving a Real: a and b are equal when
    /// |a - b| <= max(cmp_abs_tolerance, cmp_rel_tolerance * max(|a|, |b|)).
    /// The absolute part makes comparisons with 0 meaningful (1e-17 == 0).
    double cmp_abs_tolerance = 1e-12;
    double cmp_rel_tolerance = 1e-12;
    /// Exact results with more decimal digits than this are computed as Real instead
    /// (powers and factorials can be astronomically large).
    std::size_t max_exact_digits = 100000;
};

/// A value together with its admissibility: 1 if the operation was defined at its
/// arguments, 0 otherwise.  `reason` explains a 0.
struct Safe {
    Number value;
    int admissible = 1;
    std::string reason;
};

/// The operations and functions of the extended While language.
enum class Fn {
    add, sub, mul, div,  // + - * /   (div: field division, x/0 = 0)
    idiv, mod,           // Euclidean quotient and remainder (0 <= mod(x,y) < |y|)
    pow,                 // x^y
    neg, abs, sign, floor, ceil, round, trunc, min, max,
    sqrt, root,          // root(x, n): n-th root, n a positive integer
    exp, log, log2, log10, logb,  // logb(x, b) = log x / log b
    sin, cos, tan, cot, sec, csc,
    asin, acos, atan, atan2,      // atan2(y, x)
    sinh, cosh, tanh, asinh, acosh, atanh,
    hypot, gamma, fact,           // fact(x) = x! = Γ(x+1)
    // the machine's operations (spec/machine_ops.hpp makes them explicit): a value as C++ holds it
    int64, binary64,              // to_machine(x, int64), to_machine(x, binary64)
    quot,                         // C++'s integer division: truncated toward zero
};

/// Identifier of a function ("sqrt", "atan2", …; "add", "div", … for the operators).
const char* fn_name(Fn f) noexcept;
/// 1 or 2.
int fn_arity(Fn f) noexcept;
/// All functions, in declaration order.
const std::vector<Fn>& all_fns();

/// Apply f to its arguments (exactly fn_arity(f) of them; throws std::invalid_argument otherwise).
Safe apply(Fn f, const std::vector<Number>& args, const MathConfig& cfg = {});

// Shorthands.
inline Safe apply(Fn f, const Number& x, const MathConfig& cfg = {}) { return apply(f, std::vector<Number>{x}, cfg); }
inline Safe apply(Fn f, const Number& x, const Number& y, const MathConfig& cfg = {}) {
    return apply(f, std::vector<Number>{x, y}, cfg);
}

/// The numbers a variable holds: exact (the tower, unbounded: ℕ ⊂ ℤ ⊂ ℚ, and Reals), or the
/// machine's -- a 64-bit two's-complement integer, an IEEE-754 binary64 -- as the generated C++
/// holds them.
enum class Machine { exact, int64, binary64 };

/// A value stored into a variable of that kind, as C++ converts it:
///   int64: an integer within [-2^63, 2^63 - 1] is kept; a non-integer is truncated toward zero
///     (C++'s conversion, and its integer division); beyond the range -- undefined behaviour in
///     C++ -- the step is inadmissible and the value saturates at the limit;
///   binary64: the value rounded to the nearest binary64 (ties to even, correctly rounded from an
///     exact rational); beyond the largest finite value the step is inadmissible and the value
///     saturates there (safe mathematics: never an infinity);
///   exact: unchanged.  Structured values are unchanged.
Safe to_machine(const Number& v, Machine m);

/// The default mappings at the boundary of Christine's functions (the simulation and the generated
/// C++ both use these): a number passed where Data.Bin's `bin`, Data.Z's `z` or Data.Float's
/// `float` is expected becomes that value (a natural -- floor(max(0, x)) --, an integer -- toward
/// zero --, the binary64 nearest), as the structured value Type.Ctor(…) of the runtime; any other
/// type (or a value already structured) passes unchanged.
Number christine_value(const Number& v, const std::string& type);
/// A value of `bin`, `z` or `float` returned by a Christine function, as a number (a float's
/// infinity or NaN is inadmissible: safe mathematics has neither); anything else unchanged.
Safe number_value(const Number& v);
/// Data.Float's float (FZero s, FInf s, FNaN, FFin s m e) as the binary64 it is -- signed zeros,
/// infinities and NaN included; nullopt if it is no binary64 value -- and back: the operations on
/// binary64 the services run as the processor's (spec::chr::native_op)
std::optional<double> float_double(const Number& v);
Number float_data(double d);

/// The binary64 nearest to an exact rational (ties to even), the overflow to ±infinity.
double nearest_double(const Rational& q);

/// Three-way comparison (-1, 0, 1) used by the relational operators: exact between exact
/// numbers; when a Real is involved, values within the tolerances of MathConfig are equal.
int compare_tolerant(const Number& a, const Number& b, const MathConfig& cfg = {});

/// The constants π and e (inexact).
Number pi_value();
Number e_value();

}  // namespace mdf
