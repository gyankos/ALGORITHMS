// formallogic -- exact and inexact numbers for the While language.
// GNU GPL v3 or later (see COPYING).
//
// The numeric tower  ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ:
//   BigInt    arbitrary-precision integers (sign + magnitude in base 10^9);
//   Rational  exact fractions num/den, always normalised (den > 0, gcd = 1);
//   Number    a value of the tower: exact (BigInt or Rational) or inexact (double).
// A Number is kept in its most specific form: a Rational with denominator 1
// is stored as a BigInt, and kind() reports Nat for non-negative integers.
// Inexact (Real) values never become exact again by arithmetic, as in Scheme.
#pragma once

#include <compare>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <memory>
#include <variant>
#include <vector>

namespace mdf {

class BigInt {
public:
    BigInt() = default;
    BigInt(long long v);  // NOLINT: implicit, like an integer literal
    /// Decimal digits with an optional leading '-' or '+'; throws std::invalid_argument otherwise.
    static BigInt parse(std::string_view s);
    /// The integer value of an integral, finite double (exact); nullopt otherwise.
    static std::optional<BigInt> from_double(double d);

    bool is_zero() const noexcept { return mag_.empty(); }
    bool is_negative() const noexcept { return neg_; }
    int sign() const noexcept { return is_zero() ? 0 : (neg_ ? -1 : 1); }
    bool is_even() const noexcept { return is_zero() || mag_.front() % 2 == 0; }
    /// Number of decimal digits of |x| (1 for zero).
    std::size_t digits() const noexcept;
    /// The value if it fits in a long long.
    std::optional<long long> to_ll() const noexcept;
    /// Correctly rounded to the nearest double (±inf when too large).
    double to_double() const;
    std::string to_string() const;

    BigInt operator-() const;
    BigInt abs() const;
    friend BigInt operator+(const BigInt& a, const BigInt& b);
    friend BigInt operator-(const BigInt& a, const BigInt& b);
    friend BigInt operator*(const BigInt& a, const BigInt& b);
    /// Truncated division (toward zero), like C++; throws std::domain_error on a zero divisor.
    static std::pair<BigInt, BigInt> divmod_trunc(const BigInt& a, const BigInt& b);
    /// Euclidean division: a = q*b + r with 0 <= r < |b|; throws on a zero divisor.
    static std::pair<BigInt, BigInt> divmod_euclid(const BigInt& a, const BigInt& b);
    static BigInt gcd(BigInt a, BigInt b);
    static BigInt pow(const BigInt& base, std::uint64_t exp);
    /// floor(n-th root of a), for a >= 0 and n >= 1.
    static BigInt iroot(const BigInt& a, std::uint64_t n);

    friend bool operator==(const BigInt& a, const BigInt& b) = default;
    friend std::strong_ordering operator<=>(const BigInt& a, const BigInt& b);
    std::size_t hash() const noexcept;

private:
    static constexpr std::uint32_t BASE = 1000000000u;
    static int cmp_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b);
    static std::vector<std::uint32_t> add_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b);
    static std::vector<std::uint32_t> sub_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b);
    static std::vector<std::uint32_t> mul_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b);
    static std::vector<std::uint32_t> mul_small(const std::vector<std::uint32_t>& a, std::uint32_t m);
    static std::pair<std::vector<std::uint32_t>, std::vector<std::uint32_t>> divmod_mag(
        const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b);
    void trim() noexcept;

    bool neg_ = false;
    std::vector<std::uint32_t> mag_;  // little-endian limbs in base 10^9, no leading zeros
};

class Rational {
public:
    Rational() : den_(1) {}
    Rational(BigInt n);  // NOLINT: an integer is a rational
    /// num/den, normalised; throws std::domain_error if den == 0.
    Rational(BigInt num, BigInt den);
    /// "7/2", "-3", or a decimal "0.125" / "-1.5e-3" (read exactly).
    static Rational parse(std::string_view s);
    /// The exact value of a finite double.
    static std::optional<Rational> from_double(double d);

    const BigInt& num() const noexcept { return num_; }
    const BigInt& den() const noexcept { return den_; }
    bool is_integer() const noexcept { return den_ == BigInt(1); }
    int sign() const noexcept { return num_.sign(); }
    double to_double() const;
    std::string to_string() const;  ///< "7/2" or "-3"

    Rational operator-() const { return Rational(-num_, den_, true); }
    friend Rational operator+(const Rational& a, const Rational& b);
    friend Rational operator-(const Rational& a, const Rational& b);
    friend Rational operator*(const Rational& a, const Rational& b);
    /// Throws std::domain_error on a zero divisor.
    friend Rational operator/(const Rational& a, const Rational& b);
    BigInt floor() const;
    BigInt ceil() const;

    friend bool operator==(const Rational& a, const Rational& b) = default;
    friend std::strong_ordering operator<=>(const Rational& a, const Rational& b);
    std::size_t hash() const noexcept;

private:
    Rational(BigInt n, BigInt d, bool /*already normalised*/) : num_(std::move(n)), den_(std::move(d)) {}
    BigInt num_;
    BigInt den_;
};

class Number;
/// A structured value of the extended While language: a tuple (no tag; the unit is the empty
/// tuple) or a value of a tagged union, its tag the qualified constructor "Type.Ctor" and its
/// fields the constructor's payload.  Immutable, shared.
struct Data;
using DataP = std::shared_ptr<const Data>;

/// A value of the numeric tower -- or a structured value (Data: tuples and tagged unions, for
/// the inductive types; not a number: arithmetic on it is inadmissible).
class Number {
public:
    enum class Kind { Nat, Int, Rat, Real, Data };

    Number() : v_(BigInt{}) {}
    Number(long long v) : v_(BigInt(v)) {}  // NOLINT
    Number(BigInt v) : v_(std::move(v)) {}  // NOLINT
    Number(Rational q);                     // NOLINT: stored as BigInt when integral
    Number(DataP d) : v_(std::move(d)) {}  // NOLINT: a structured value
    /// A Real (inexact) value; the double must be finite (throws std::domain_error otherwise).
    static Number real(double d);

    Kind kind() const noexcept;
    /// an exact number (Nat, Int, Rat): not a Real, not a structured value
    bool is_exact() const noexcept { return std::holds_alternative<BigInt>(v_) || std::holds_alternative<Rational>(v_); }
    bool is_data() const noexcept { return std::holds_alternative<DataP>(v_); }
    /// the structured value (nullptr for a number)
    const Data* data() const noexcept { auto p = std::get_if<DataP>(&v_); return p ? p->get() : nullptr; }
    bool is_integer() const noexcept;  ///< exact integer, or a Real with no fractional part
    int sign() const noexcept;
    bool is_zero() const noexcept { return sign() == 0; }

    /// Exact value (BigInt promoted to Rational); nullopt for Real.
    std::optional<Rational> exact() const;
    const BigInt* as_bigint() const noexcept { return std::get_if<BigInt>(&v_); }
    double to_double() const;

    /// "3", "-3", "7/2", "0.5" (Reals in shortest round-trip form, always with '.', 'e' or "inf").
    std::string to_string() const;

    friend bool operator==(const Number& a, const Number& b);  ///< structural (kind and value)
    /// Structural total order: exact before Real, then by value.
    friend std::strong_ordering operator<=>(const Number& a, const Number& b);
    /// Numeric comparison across kinds (exact vs exact exactly, otherwise as doubles).
    static std::partial_ordering compare(const Number& a, const Number& b);
    std::size_t hash() const noexcept;

    const std::variant<BigInt, Rational, double, DataP>& raw() const noexcept { return v_; }

private:
    std::variant<BigInt, Rational, double, DataP> v_;
};

struct Data {
    std::string tag;              ///< "Type.Ctor"; "" for a tuple
    std::vector<Number> fields;   ///< the payload (a tuple's components)
};
/// Type.Ctor(fields), or a tuple (tag "")
Number make_data(std::string tag, std::vector<Number> fields);
/// A value as Number::to_string writes it: a number ("3", "-7/2", "0.5"), a tuple "(1, (2, 3))",
/// a tagged value "Tree.node(Tree.leaf, 3, Tree.leaf)" or "Tree.leaf".  Throws std::invalid_argument.
Number parse_value(const std::string& text);

const char* kind_name(Number::Kind k) noexcept;

}  // namespace mdf

template <> struct std::hash<mdf::BigInt> {
    std::size_t operator()(const mdf::BigInt& b) const noexcept { return b.hash(); }
};
template <> struct std::hash<mdf::Rational> {
    std::size_t operator()(const mdf::Rational& q) const noexcept { return q.hash(); }
};
template <> struct std::hash<mdf::Number> {
    std::size_t operator()(const mdf::Number& n) const noexcept { return n.hash(); }
};
