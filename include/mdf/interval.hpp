// formallogic -- the interval abstract domain over the numeric tower.
// GNU GPL v3 or later (see COPYING).
//
// Intervals with exact rational endpoints, each open or closed, or ±∞:
//   [0, +∞), (-∞, 5], (1/2, 3), [-1, 1), ∅.
// They form a lattice (IntervalLattice, for include/lattice/lattice.hpp) with
// inclusion, hull, intersection, and the standard widening / narrowing.
//
// interval_connection(U) is the Galois connection between ⟨℘(U), ⊆⟩ for a finite
// set of numbers U and intervals: α(S) = [min S, max S], γ(I) = U ∩ I.
//
// AbsVal = an interval plus `exact`: true only if every concrete value is an exact
// number (Nat, Int, Rat).  abstract_apply is a sound abstraction of
// mdf::apply (safe_math.hpp), safe values of inadmissible cases included:
// for every concrete argument in the argument intervals, the concrete result
// lies in the result interval, and is exact if `exact` says so.  When a result
// may be inexact, its finite bounds are rounded outward by 4 ulps, which covers
// the rounding of double arithmetic and of the C math library.
#pragma once

#include <optional>
#include <set>
#include <string>
#include <vector>

#include "lattice/lattice.hpp"
#include "mdf/numeric.hpp"
#include "mdf/safe_math.hpp"
#include "mdf/syntax.hpp"

namespace mdf::absint {

/// An endpoint: -∞, +∞, or a rational that is included (closed) or not (open).
struct Bound {
    enum class Kind { neg_inf, finite, pos_inf };
    Kind kind = Kind::finite;
    Rational value;
    bool open = false;

    static Bound minus_infinity() { return {Kind::neg_inf, {}, true}; }
    static Bound plus_infinity() { return {Kind::pos_inf, {}, true}; }
    static Bound closed(Rational v) { return {Kind::finite, std::move(v), false}; }
    static Bound open_at(Rational v) { return {Kind::finite, std::move(v), true}; }
    bool finite() const noexcept { return kind == Kind::finite; }
    friend bool operator==(const Bound&, const Bound&) = default;
};

class Interval {
public:
    Interval() = default;  ///< ∅
    /// [lo, hi] with the given bound kinds; ∅ if it contains nothing.
    Interval(Bound lo, Bound hi);

    static Interval empty() { return {}; }
    static Interval top() { return {Bound::minus_infinity(), Bound::plus_infinity()}; }
    static Interval point(const Rational& v) { return {Bound::closed(v), Bound::closed(v)}; }
    static Interval closed(Rational a, Rational b) { return {Bound::closed(std::move(a)), Bound::closed(std::move(b))}; }
    static Interval open(Rational a, Rational b) { return {Bound::open_at(std::move(a)), Bound::open_at(std::move(b))}; }
    static Interval closed_open(Rational a, Rational b) { return {Bound::closed(std::move(a)), Bound::open_at(std::move(b))}; }
    static Interval open_closed(Rational a, Rational b) { return {Bound::open_at(std::move(a)), Bound::closed(std::move(b))}; }
    /// [a, +∞) or (a, +∞)
    static Interval at_least(Rational a, bool open = false) {
        return {open ? Bound::open_at(std::move(a)) : Bound::closed(std::move(a)), Bound::plus_infinity()};
    }
    /// (-∞, b] or (-∞, b)
    static Interval at_most(Rational b, bool open = false) {
        return {Bound::minus_infinity(), open ? Bound::open_at(std::move(b)) : Bound::closed(std::move(b))};
    }
    /// The smallest interval with double endpoints containing [lo, hi] rounded outward by `ulps`
    /// (±inf doubles become infinite bounds).
    static Interval from_doubles(double lo, double hi, int ulps = 4);

    bool is_empty() const noexcept { return empty_; }
    bool is_top() const noexcept;
    const Bound& lo() const noexcept { return lo_; }
    const Bound& hi() const noexcept { return hi_; }

    bool contains(const Rational& q) const;
    /// Exact membership: a Real is compared through its exact rational value.
    bool contains(const Number& n) const;

    bool leq(const Interval& o) const;  ///< ⊆
    Interval join(const Interval& o) const;
    Interval meet(const Interval& o) const;
    /// Standard widening: a bound that grows jumps to ±∞.
    Interval widen(const Interval& next) const;
    /// Standard narrowing: only infinite bounds are refined.
    Interval narrow(const Interval& next) const;
    /// The same interval with every finite bound rounded outward by `ulps` doubles.
    Interval round_outward(int ulps = 4) const;

    std::string to_string() const;  ///< "[0, +∞)", "(-∞, 5]", "(1/2, 3)", "∅"
    friend bool operator==(const Interval& a, const Interval& b);
    /// consistent with ==: every empty interval hashes alike
    std::size_t hash() const noexcept;

private:
    bool empty_ = true;
    Bound lo_, hi_;
};

struct IntervalLattice {
    using value_type = Interval;
    bool leq(const Interval& a, const Interval& b) const { return a.leq(b); }
    Interval join(const Interval& a, const Interval& b) const { return a.join(b); }
    Interval meet(const Interval& a, const Interval& b) const { return a.meet(b); }
    Interval bottom() const { return Interval::empty(); }
    Interval top() const { return Interval::top(); }
};

/// α(S) = [min S, max S], γ(I) = U ∩ I: a Galois connection between ⟨℘(U), ⊆⟩ and intervals.
lattice::GaloisConnection<lattice::PowersetLattice<Rational>, IntervalLattice> interval_connection(const std::set<Rational>& U);

/// An abstract value: the possible values, and whether all of them are exact numbers.
struct AbsVal {
    Interval range;
    bool exact = true;
    friend bool operator==(const AbsVal&, const AbsVal&) = default;
};

/// The abstract value of a single number.
AbsVal abstract_number(const Number& n);

/// A sound abstraction of apply(f, args) (safe semantics).  If `warnings` is given, it
/// receives a message for each way in which the operation might be inadmissible.
AbsVal abstract_apply(Fn f, const std::vector<AbsVal>& args, const MathConfig& cfg = {},
                      std::vector<std::string>* warnings = nullptr);

/// The values x may take after a test `x op y` held, for y in `other` (with the comparison
/// tolerance when x or y may be inexact).  Sound: every x satisfying the test is kept.
Interval refine(const AbsVal& x, Rop op, const AbsVal& other, const MathConfig& cfg = {});

}  // namespace mdf::absint
