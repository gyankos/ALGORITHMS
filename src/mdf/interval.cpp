// formallogic -- the interval abstract domain over the numeric tower.
// GNU GPL v3 or later (see COPYING).
#include "mdf/interval.hpp"

#include <algorithm>
#include <cfloat>
#include <cmath>
#include <limits>

namespace mdf::absint {

namespace {

constexpr double PI = 3.14159265358979323846;
constexpr double INF = std::numeric_limits<double>::infinity();

/// lower bound a starts at or before b (a includes everything b does on the left).
bool lower_le(const Bound& a, const Bound& b) {
    if (a.kind == Bound::Kind::neg_inf) return true;
    if (b.kind == Bound::Kind::neg_inf) return false;
    const auto c = a.value <=> b.value;
    return c < 0 || (c == 0 && (!a.open || b.open));
}
/// upper bound a ends at or after b.
bool upper_ge(const Bound& a, const Bound& b) {
    if (a.kind == Bound::Kind::pos_inf) return true;
    if (b.kind == Bound::Kind::pos_inf) return false;
    const auto c = a.value <=> b.value;
    return c > 0 || (c == 0 && (!a.open || b.open));
}

double down(double d, int ulps) {
    for (int k = 0; k < ulps; ++k) d = std::nextafter(d, -INF);
    return d;
}
double up(double d, int ulps) {
    for (int k = 0; k < ulps; ++k) d = std::nextafter(d, INF);
    return d;
}

Bound lower_from_double(double d) {
    if (std::isnan(d) || d == -INF) return Bound::minus_infinity();
    if (d == INF) return Bound::closed(*Rational::from_double(DBL_MAX));
    return Bound::closed(*Rational::from_double(d));
}
Bound upper_from_double(double d) {
    if (std::isnan(d) || d == INF) return Bound::plus_infinity();
    if (d == -INF) return Bound::closed(*Rational::from_double(-DBL_MAX));
    return Bound::closed(*Rational::from_double(d));
}

// ---- extended rationals (for endpoint arithmetic)
struct Ext {
    int inf = 0;  // -1: -∞, +1: +∞, 0: finite
    Rational v;
};
Ext lo_ext(const Interval& i) { return i.lo().finite() ? Ext{0, i.lo().value} : Ext{-1, {}}; }
Ext hi_ext(const Interval& i) { return i.hi().finite() ? Ext{0, i.hi().value} : Ext{1, {}}; }
int sgn(const Ext& e) { return e.inf ? e.inf : e.v.sign(); }
bool ext_less(const Ext& a, const Ext& b) {
    if (a.inf != b.inf) return a.inf < b.inf;
    return a.inf == 0 && a.v < b.v;
}
Ext ext_mul(const Ext& a, const Ext& b) {
    if (a.inf || b.inf) {
        const int s = sgn(a) * sgn(b);
        return s == 0 ? Ext{0, Rational()} : Ext{s, {}};
    }
    return {0, a.v * b.v};
}
Interval from_exts(const std::vector<Ext>& c) {
    Ext lo = c.front(), hi = c.front();
    for (const Ext& e : c) {
        if (ext_less(e, lo)) lo = e;
        if (ext_less(hi, e)) hi = e;
    }
    const Bound l = lo.inf ? (lo.inf < 0 ? Bound::minus_infinity() : Bound::closed(Rational())) : Bound::closed(lo.v);
    const Bound h = hi.inf ? (hi.inf > 0 ? Bound::plus_infinity() : Bound::closed(Rational())) : Bound::closed(hi.v);
    if (lo.inf > 0) return Interval::empty();  // cannot happen for non-empty arguments
    return {l, h};
}

Interval add(const Interval& a, const Interval& b) {
    if (a.is_empty() || b.is_empty()) return {};
    Bound lo = (a.lo().finite() && b.lo().finite())
                   ? Bound{Bound::Kind::finite, a.lo().value + b.lo().value, a.lo().open || b.lo().open}
                   : Bound::minus_infinity();
    Bound hi = (a.hi().finite() && b.hi().finite())
                   ? Bound{Bound::Kind::finite, a.hi().value + b.hi().value, a.hi().open || b.hi().open}
                   : Bound::plus_infinity();
    return {lo, hi};
}
Interval neg(const Interval& a) {
    if (a.is_empty()) return {};
    auto flip = [](const Bound& b, bool was_lower) {
        if (!b.finite()) return was_lower ? Bound::plus_infinity() : Bound::minus_infinity();
        return Bound{Bound::Kind::finite, -b.value, b.open};
    };
    return {flip(a.hi(), false), flip(a.lo(), true)};
}
Interval mul(const Interval& a, const Interval& b) {
    if (a.is_empty() || b.is_empty()) return {};
    return from_exts({ext_mul(lo_ext(a), lo_ext(b)), ext_mul(lo_ext(a), hi_ext(b)), ext_mul(hi_ext(a), lo_ext(b)),
                      ext_mul(hi_ext(a), hi_ext(b))});
}
/// 1/y for an interval not containing 0 (an endpoint at 0 must be open).
Interval recip(const Interval& y) {
    auto inv = [](const Ext& e, bool positive_side) -> Ext {
        if (e.inf) return {0, Rational()};
        if (e.v.sign() == 0) return {positive_side ? 1 : -1, {}};
        return {0, Rational(1) / e.v};
    };
    const bool pos = sgn(hi_ext(y)) > 0;
    return from_exts({inv(lo_ext(y), pos), inv(hi_ext(y), pos)});
}

const Interval ZERO = Interval::point(Rational());
const Interval NONNEG = Interval::at_least(Rational());

/// The values a machine number can hold: [-2^63, 2^63 - 1], or the finite binary64 values
Interval machine_interval(Machine m) {
    if (m == Machine::int64)
        return Interval::closed(Rational(BigInt(std::numeric_limits<long long>::min())), Rational(BigInt(std::numeric_limits<long long>::max())));
    const Rational big = *Rational::from_double(std::numeric_limits<double>::max());
    return Interval::closed(-big, big);
}
const Interval NEG = Interval::at_most(Rational(), true);
const Interval POS = Interval::at_least(Rational(), true);

bool may_be_inexact(const std::vector<AbsVal>& a) {
    for (const auto& x : a)
        if (!x.exact) return true;
    return false;
}

/// [f(lo), f(hi)] for an increasing f, with f(±∞) given; outward rounded.
Interval increasing(const Interval& x, double (*f)(double), double at_minus_inf, double at_plus_inf) {
    if (x.is_empty()) return {};
    const double lo = x.lo().finite() ? f(x.lo().value.to_double()) : at_minus_inf;
    const double hi = x.hi().finite() ? f(x.hi().value.to_double()) : at_plus_inf;
    return Interval::from_doubles(lo, hi);
}
Interval decreasing(const Interval& x, double (*f)(double), double at_minus_inf, double at_plus_inf) {
    if (x.is_empty()) return {};
    const double lo = x.hi().finite() ? f(x.hi().value.to_double()) : at_plus_inf;
    const double hi = x.lo().finite() ? f(x.lo().value.to_double()) : at_minus_inf;
    return Interval::from_doubles(lo, hi);
}
Interval doubles(double lo, double hi) { return Interval::from_doubles(lo, hi); }
Interval abs_interval(const Interval& x) { return x.meet(NONNEG).join(neg(x.meet(NEG))); }

/// The largest |v| for v in x (+∞ if unbounded).
Ext max_abs(const Interval& x) {
    const Ext a = lo_ext(x), b = hi_ext(x);
    if (a.inf || b.inf) return {1, {}};
    const Rational ma = a.v.sign() < 0 ? -a.v : a.v, mb = b.v.sign() < 0 ? -b.v : b.v;
    return {0, ma < mb ? mb : ma};
}

BigInt bigint_round(const Rational& q) {  // half away from zero, as safe_math
    const Rational half(BigInt(1), BigInt(2));
    if (q.sign() >= 0) return (q + half).floor();
    return -((-q + half).floor());
}

/// Apply a non-decreasing map on exact bounds (floor, ceil, …); the result is closed and exact.
template <class G>
Interval monotone_exact(const Interval& x, G g) {
    if (x.is_empty()) return {};
    const Bound lo = x.lo().finite() ? Bound::closed(Rational(g(x.lo().value))) : Bound::minus_infinity();
    const Bound hi = x.hi().finite() ? Bound::closed(Rational(g(x.hi().value))) : Bound::plus_infinity();
    return {lo, hi};
}

/// Does x contain an integer <= 0 (a pole of Γ)?
bool has_nonpositive_integer(const Interval& x) {
    if (x.is_empty()) return false;
    return lower_le(x.lo(), Bound::closed(Rational()));  // conservative: any value <= 0
}

/// The single exact integer of a point interval, if it is one.
std::optional<long long> point_integer(const AbsVal& v) {
    const Interval& r = v.range;
    if (r.is_empty() || !r.lo().finite() || !(r.lo() == r.hi()) || !r.lo().value.is_integer()) return std::nullopt;
    return r.lo().value.num().to_ll();
}

}  // namespace

// =========================================================================== Interval

Interval::Interval(Bound lo, Bound hi) : empty_(false), lo_(std::move(lo)), hi_(std::move(hi)) {
    if (lo_.kind == Bound::Kind::pos_inf || hi_.kind == Bound::Kind::neg_inf) empty_ = true;
    else if (lo_.finite() && hi_.finite()) {
        const auto c = lo_.value <=> hi_.value;
        if (c > 0 || (c == 0 && (lo_.open || hi_.open))) empty_ = true;
    }
    if (empty_) lo_ = hi_ = Bound{};
    if (lo_.kind == Bound::Kind::neg_inf) lo_ = Bound::minus_infinity();
    if (hi_.kind == Bound::Kind::pos_inf) hi_ = Bound::plus_infinity();
}

Interval Interval::from_doubles(double lo, double hi, int ulps) {
    if (std::isnan(lo) || std::isnan(hi)) return top();
    return {lower_from_double(down(lo, ulps)), upper_from_double(up(hi, ulps))};
}

bool Interval::is_top() const noexcept {
    return !empty_ && lo_.kind == Bound::Kind::neg_inf && hi_.kind == Bound::Kind::pos_inf;
}

bool Interval::contains(const Rational& q) const {
    if (empty_) return false;
    if (lo_.finite()) {
        const auto c = q <=> lo_.value;
        if (c < 0 || (c == 0 && lo_.open)) return false;
    }
    if (hi_.finite()) {
        const auto c = q <=> hi_.value;
        if (c > 0 || (c == 0 && hi_.open)) return false;
    }
    return true;
}

bool Interval::contains(const Number& n) const {
    if (auto q = n.exact()) return contains(*q);
    return contains(*Rational::from_double(n.to_double()));
}

bool Interval::leq(const Interval& o) const {
    if (empty_) return true;
    if (o.empty_) return false;
    return lower_le(o.lo_, lo_) && upper_ge(o.hi_, hi_);
}

Interval Interval::join(const Interval& o) const {
    if (empty_) return o;
    if (o.empty_) return *this;
    return {lower_le(lo_, o.lo_) ? lo_ : o.lo_, upper_ge(hi_, o.hi_) ? hi_ : o.hi_};
}

Interval Interval::meet(const Interval& o) const {
    if (empty_ || o.empty_) return {};
    return {lower_le(lo_, o.lo_) ? o.lo_ : lo_, upper_ge(hi_, o.hi_) ? o.hi_ : hi_};
}

Interval Interval::widen(const Interval& next) const {
    if (empty_) return next;
    if (next.empty_) return *this;
    return {lower_le(lo_, next.lo_) ? lo_ : Bound::minus_infinity(), upper_ge(hi_, next.hi_) ? hi_ : Bound::plus_infinity()};
}

Interval Interval::narrow(const Interval& next) const {
    if (empty_ || next.empty_) return next;
    return {lo_.finite() ? lo_ : next.lo_, hi_.finite() ? hi_ : next.hi_};
}

Interval Interval::round_outward(int ulps) const {
    if (empty_) return {};
    const Bound lo = lo_.finite() ? lower_from_double(down(lo_.value.to_double(), ulps)) : lo_;
    const Bound hi = hi_.finite() ? upper_from_double(up(hi_.value.to_double(), ulps)) : hi_;
    return {lo, hi};
}

std::string Interval::to_string() const {
    if (empty_) return "∅";
    std::string s = lo_.finite() ? (lo_.open ? "(" : "[") + lo_.value.to_string() : "(-∞";
    s += ", ";
    s += hi_.finite() ? hi_.value.to_string() + (hi_.open ? ")" : "]") : "+∞)";
    return s;
}

std::size_t Interval::hash() const noexcept {
    if (empty_) return 0xe3;
    auto bound = [](const Bound& b) {
        return (static_cast<std::size_t>(b.kind) * 31 + (b.finite() ? b.value.hash() : 0)) * 2 + (b.open ? 1 : 0);
    };
    return bound(lo_) * 0x9e3779b97f4a7c15ULL ^ bound(hi_);
}

bool operator==(const Interval& a, const Interval& b) {
    if (a.empty_ || b.empty_) return a.empty_ == b.empty_;
    return a.lo_ == b.lo_ && a.hi_ == b.hi_;
}

lattice::GaloisConnection<lattice::PowersetLattice<Rational>, IntervalLattice> interval_connection(const std::set<Rational>& U) {
    return {lattice::PowersetLattice<Rational>{U}, IntervalLattice{},
            [](const std::set<Rational>& s) {
                return s.empty() ? Interval::empty() : Interval::closed(*s.begin(), *s.rbegin());
            },
            [U](const Interval& i) {
                std::set<Rational> out;
                for (const Rational& u : U)
                    if (i.contains(u)) out.insert(u);
                return out;
            }};
}

// =========================================================================== abstract values

AbsVal abstract_number(const Number& n) {
    if (auto q = n.exact()) return {Interval::point(*q), true};
    return {Interval::point(*Rational::from_double(n.to_double())), false};
}

namespace {
AbsVal abstract_apply_raw(Fn f, const std::vector<AbsVal>& a, const MathConfig& cfg, std::vector<std::string>* warnings);

/// Ranges every concrete result lies in (IEEE results included), used to tighten the outward rounding.
Interval known_range(Fn f) {
    const Rational half_pi = *Rational::from_double(std::nextafter(PI / 2, INF));
    const Rational pi_up = *Rational::from_double(std::nextafter(PI, INF));
    switch (f) {
        case Fn::exp:
        case Fn::sqrt:
        case Fn::abs:
        case Fn::hypot:
        case Fn::acosh: return NONNEG;
        case Fn::cosh: return Interval::at_least(Rational(1));
        case Fn::tanh:
        case Fn::sin:
        case Fn::cos: return Interval::closed(Rational(-1), Rational(1));
        case Fn::asin:
        case Fn::atan: return Interval::closed(-half_pi, half_pi);
        case Fn::acos: return Interval::closed(Rational(), pi_up);
        case Fn::atan2: return Interval::closed(-pi_up, pi_up);
        default: return Interval::top();
    }
}
}  // namespace

/// Signs of + - * / are preserved by IEEE arithmetic and by the conversion of exact numbers
/// to doubles: with sign-definite operands the concrete result has the same sign as the
/// exact one (never a tiny value of the other sign from rounding).  -1: <= 0, +1: >= 0, 0: unknown.
int sign_class(const Interval& i) {
    if (i.leq(NONNEG)) return 1;
    if (i.leq(Interval::at_most(Rational()))) return -1;
    return 0;
}
Interval sign_constraint(Fn f, const std::vector<AbsVal>& a) {
    if (a.size() != 2) return Interval::top();
    const int s = sign_class(a[0].range), t = sign_class(a[1].range);
    int r = 0;
    switch (f) {
        case Fn::add: r = (s == t) ? s : 0; break;
        case Fn::sub: r = (s != 0 && s == -t) ? s : 0; break;
        case Fn::mul:
        case Fn::div: r = (s != 0 && t != 0) ? s * t : 0; break;
        case Fn::pow: {  // x^y >= 0 for x >= 0 (0^-n is the safe 0), and for even integers y
            const auto k = point_integer(a[1]);
            r = (s > 0 || (k && *k % 2 == 0)) ? 1 : 0;
            break;
        }
        default: return Interval::top();
    }
    return r > 0 ? NONNEG : (r < 0 ? Interval::at_most(Rational()) : Interval::top());
}

AbsVal abstract_apply(Fn f, const std::vector<AbsVal>& a, const MathConfig& cfg, std::vector<std::string>* warnings) {
    AbsVal r = abstract_apply_raw(f, a, cfg, warnings);
    r.range = r.range.meet(known_range(f));
    if (!r.exact && !(f == Fn::div && a[1].range.contains(Rational()))) r.range = r.range.meet(sign_constraint(f, a));
    return r;
}

namespace {
AbsVal abstract_apply_raw(Fn f, const std::vector<AbsVal>& a, const MathConfig& cfg, std::vector<std::string>* warnings) {
    auto warn = [&](const std::string& w) {
        if (warnings) warnings->push_back(std::string(fn_name(f)) + ": " + w);
    };
    for (const auto& x : a)
        if (x.range.is_empty()) return {Interval::empty(), true};
    const Interval& X = a[0].range;
    const bool exact_args = !may_be_inexact(a);
    const double tol = cfg.tolerance;
    auto inexact = [](Interval i) { return AbsVal{i.round_outward(), false}; };
    auto exact_or_rounded = [&](Interval i) { return exact_args ? AbsVal{i, true} : inexact(i); };

    switch (f) {
        case Fn::add: return exact_or_rounded(add(X, a[1].range));
        case Fn::sub: return exact_or_rounded(add(X, neg(a[1].range)));
        case Fn::mul: return exact_or_rounded(mul(X, a[1].range));
        case Fn::div: {
            const Interval& Y = a[1].range;
            if (Y.contains(Rational())) {
                warn("may divide by zero");
                if (Y == ZERO) return {ZERO, exact_args};
                return {Interval::top(), false};
            }
            return exact_or_rounded(mul(X, recip(Y)));
        }
        case Fn::idiv:
        case Fn::mod: {
            const Interval& Y = a[1].range;
            const bool zero = Y.contains(Rational());
            if (zero) warn(f == Fn::idiv ? "may divide by zero" : "may take a remainder by zero");
            if (f == Fn::idiv) {
                if (zero) return {Interval::top(), exact_args};
                // Euclidean quotient: floor(x/y) for y > 0, ceil(x/y) for y < 0
                const Interval q = mul(X, recip(Y));
                Interval r = monotone_exact(q, [](const Rational& v) { return v.floor(); })
                                 .join(monotone_exact(q, [](const Rational& v) { return v.ceil(); }));
                if (!exact_args)  // the quotient of doubles may be off by one
                    r = add(r, Interval::closed(Rational(-1), Rational(1))).round_outward();
                return {r, exact_args};
            }
            const Ext m = max_abs(Y);  // 0 <= mod < |y|
            Interval r = m.inf ? NONNEG : Interval::closed(Rational(), m.v);
            if (X.leq(NONNEG) && X.hi().finite()) r = r.meet(Interval::closed(Rational(), X.hi().value));
            if (zero) r = r.join(X);  // mod(x, 0) = x
            return exact_or_rounded(r);
        }
        case Fn::pow: {
            const auto k = point_integer(a[1]);
            if (k && a[1].exact) {
                if (*k == 0) return {Interval::point(Rational(1)), exact_args};
                AbsVal base = a[0];
                if (*k < 0) {
                    if (X.contains(Rational())) {
                        warn("0 to a negative power");
                        return {Interval::top(), false};
                    }
                    base = AbsVal{recip(X), a[0].exact};
                }
                const long long n = *k < 0 ? -*k : *k;
                if (n > 64) return {Interval::top(), base.exact};
                Interval r;
                if (n % 2 == 1) {  // odd power: increasing, [lo^n, hi^n]
                    Ext lo = lo_ext(base.range), hi = hi_ext(base.range), pl{0, Rational(1)}, ph{0, Rational(1)};
                    for (long long i = 0; i < n; ++i) {
                        pl = ext_mul(pl, lo);
                        ph = ext_mul(ph, hi);
                    }
                    r = from_exts({pl, ph});
                } else {  // even power: [min|x|^n, max|x|^n]
                    const Interval ab = abs_interval(base.range);
                    Ext lo = lo_ext(ab), hi = hi_ext(ab), pl{0, Rational(1)}, ph{0, Rational(1)};
                    for (long long i = 0; i < n; ++i) {
                        pl = ext_mul(pl, lo);
                        ph = ext_mul(ph, hi);
                    }
                    r = from_exts({pl, ph});
                }
                return base.exact ? AbsVal{r, true} : inexact(r);
            }
            // general exponent: positive bases with bounded arguments, else ⊤
            const Interval& Y = a[1].range;
            if (X.leq(POS) && X.lo().finite() && X.hi().finite() && Y.lo().finite() && Y.hi().finite()) {
                const double xs[2] = {X.lo().value.to_double(), X.hi().value.to_double()};
                const double ys[2] = {Y.lo().value.to_double(), Y.hi().value.to_double()};
                double lo = INF, hi = -INF;
                for (double xv : xs)
                    for (double yv : ys) {
                        const double v = std::pow(xv, yv);
                        lo = std::min(lo, v);
                        hi = std::max(hi, v);
                    }
                if (X.lo().value.sign() == 0) lo = 0;  // x -> 0+
                return inexact(doubles(lo, hi));
            }
            if (!X.leq(NONNEG)) warn("negative base with a non-integer exponent");
            if (X.contains(Rational())) warn("0 to a negative power");
            return {Interval::top(), false};
        }
        case Fn::neg: return {neg(X), a[0].exact};
        case Fn::abs: return {abs_interval(X), a[0].exact};
        case Fn::sign: {
            Interval r;
            if (!X.meet(NEG).is_empty()) r = r.join(Interval::point(Rational(-1)));
            if (X.contains(Rational())) r = r.join(ZERO);
            if (!X.meet(POS).is_empty()) r = r.join(Interval::point(Rational(1)));
            return {r, a[0].exact};
        }
        case Fn::floor: return {monotone_exact(X, [](const Rational& q) { return q.floor(); }), true};
        case Fn::ceil: return {monotone_exact(X, [](const Rational& q) { return q.ceil(); }), true};
        case Fn::round: return {monotone_exact(X, bigint_round), true};
        case Fn::trunc:
            return {monotone_exact(X.meet(NONNEG), [](const Rational& q) { return q.floor(); })
                        .join(monotone_exact(X.meet(NEG), [](const Rational& q) { return q.ceil(); })),
                    true};
        case Fn::min:
        case Fn::max: {
            const Interval& Y = a[1].range;
            if (f == Fn::min)
                return {Interval(lower_le(X.lo(), Y.lo()) ? X.lo() : Y.lo(), upper_ge(X.hi(), Y.hi()) ? Y.hi() : X.hi()), exact_args};
            return {Interval(lower_le(X.lo(), Y.lo()) ? Y.lo() : X.lo(), upper_ge(X.hi(), Y.hi()) ? X.hi() : Y.hi()), exact_args};
        }
        case Fn::sqrt:
        case Fn::root: {
            long long k = 2;
            if (f == Fn::root) {
                const auto n = point_integer(a[1]);
                if (!n || *n < 1) {
                    if (!n) warn("the root index may not be a positive integer");
                    return {Interval::top(), false};
                }
                k = *n;
            }
            auto rootk = [k](double v) { return k == 2 ? std::sqrt(v) : (k == 3 ? std::cbrt(v) : std::pow(v, 1.0 / k)); };
            const Interval nonneg = X.meet(NONNEG);
            Interval r;
            if (!nonneg.is_empty()) {
                const double lo = rootk(nonneg.lo().value.to_double());
                const double hi = nonneg.hi().finite() ? rootk(nonneg.hi().value.to_double()) : INF;
                r = doubles(lo, hi);
            }
            const Interval negative = X.meet(NEG);
            if (!negative.is_empty()) {
                const Interval m = neg(negative);  // |x| for the negative part
                const double lo = rootk(m.lo().value.to_double());
                const double hi = m.hi().finite() ? rootk(m.hi().value.to_double()) : INF;
                if (k % 2 == 1) {
                    r = r.join(doubles(-hi, -lo));
                } else {
                    const bool snapped_only = !a[0].exact && negative.lo().finite() && negative.lo().value.to_double() >= -tol;
                    if (!snapped_only) warn("even root of a value that may be negative");
                    // safe value: |x|^(1/k)·cos(π/k) >= 0 (0 for k = 2)
                    r = r.join(ZERO);
                    if (k > 2) r = r.join(doubles(0.0, hi == INF ? INF : hi * std::cos(PI / static_cast<double>(k))));
                }
            }
            return inexact(r);
        }
        case Fn::exp: return inexact(increasing(X, std::exp, 0.0, INF));
        case Fn::log:
        case Fn::log2:
        case Fn::log10: {
            double (*g)(double) = f == Fn::log ? static_cast<double (*)(double)>(std::log)
                                               : (f == Fn::log2 ? static_cast<double (*)(double)>(std::log2)
                                                                : static_cast<double (*)(double)>(std::log10));
            const Interval A = abs_interval(X);
            Interval r = increasing(A.meet(POS), g, -INF, INF);
            if (!X.leq(POS)) {
                warn("logarithm of a value that may be <= 0");
                if (X.contains(Rational())) r = r.join(ZERO);
            }
            return inexact(r);
        }
        case Fn::logb: {
            const Interval& B = a[1].range;
            const auto b_is_point = B.lo().finite() && B.lo() == B.hi();
            if (b_is_point && B.lo().value.sign() > 0 && !(B.lo().value == Rational(1)) && X.leq(POS)) {
                const double lb = std::log(B.lo().value.to_double());
                const Interval L = increasing(X, std::log, -INF, INF);
                const double lo = L.lo().finite() ? L.lo().value.to_double() : -INF;
                const double hi = L.hi().finite() ? L.hi().value.to_double() : INF;
                return inexact(lb > 0 ? doubles(lo / lb, hi / lb) : doubles(hi / lb, lo / lb));
            }
            if (!X.leq(POS)) warn("logarithm of a value that may be <= 0");
            if (!B.leq(POS) || B.contains(Rational(1)) || B.contains(Rational(-1))) warn("the base may be <= 0 or ±1");
            return {Interval::top(), false};
        }
        case Fn::sin:
        case Fn::cos: return inexact(Interval::closed(Rational(-1), Rational(1)));
        case Fn::tan:
        case Fn::cot: {
            // tan increases (cot decreases) between consecutive poles; else ⊤
            if (X.lo().finite() && X.hi().finite()) {
                const double lo = X.lo().value.to_double(), hi = X.hi().value.to_double();
                const double offset = f == Fn::tan ? PI / 2 : 0.0;  // poles at offset + kπ
                const double first_pole = offset + std::ceil((lo - offset) / PI - 1e-9) * PI;
                const double margin = tol * std::max(1.0, std::max(std::fabs(lo), std::fabs(hi))) + 4 * DBL_EPSILON * std::fabs(hi);
                if (first_pole - margin > hi && lo > first_pole - PI + margin) {
                    if (f == Fn::tan) return inexact(doubles(std::tan(lo), std::tan(hi)));
                    return inexact(doubles(1.0 / std::tan(hi), 1.0 / std::tan(lo)));
                }
            }
            warn("may be evaluated at a pole");
            return {Interval::top(), false};
        }
        case Fn::sec:
        case Fn::csc:
            warn("may be evaluated at a pole");
            return {Interval::top(), false};
        case Fn::asin:
        case Fn::acos: {
            const Interval in = X.meet(Interval::closed(Rational(-1), Rational(1)));
            Interval r = f == Fn::asin ? increasing(in, std::asin, -PI / 2, PI / 2) : decreasing(in, std::acos, PI, 0.0);
            if (!X.meet(Interval::at_least(Rational(1), true)).is_empty()) {
                warn("argument may be > 1");
                r = r.join(f == Fn::asin ? doubles(PI / 2, PI / 2) : ZERO);
            }
            if (!X.meet(Interval::at_most(Rational(-1), true)).is_empty()) {
                warn("argument may be < -1");
                r = r.join(f == Fn::asin ? doubles(-PI / 2, -PI / 2) : doubles(PI, PI));
            }
            return inexact(r);
        }
        case Fn::atan: return inexact(increasing(X, std::atan, -PI / 2, PI / 2));
        case Fn::atan2:
            if (X.contains(Rational()) && a[1].range.contains(Rational())) warn("atan2(0, 0) may occur");
            return inexact(doubles(-PI, PI).join(ZERO));
        case Fn::sinh: return inexact(increasing(X, std::sinh, -INF, INF));
        case Fn::tanh: return inexact(increasing(X, std::tanh, -1.0, 1.0));
        case Fn::asinh: return inexact(increasing(X, std::asinh, -INF, INF));
        case Fn::cosh: {
            const Interval A = abs_interval(X);
            return inexact(increasing(A, std::cosh, 1.0, INF));
        }
        case Fn::acosh: {
            Interval r = increasing(X.meet(Interval::at_least(Rational(1))), std::acosh, 0.0, INF);
            if (!X.meet(Interval::at_most(Rational(1), true)).is_empty()) {
                warn("argument may be < 1");
                r = r.join(ZERO);
                const Interval below = X.meet(Interval::at_most(Rational(-1), true));
                if (!below.is_empty()) r = r.join(increasing(neg(below), std::acosh, 0.0, INF));
            }
            return inexact(r);
        }
        case Fn::atanh: {
            if (X.leq(Interval::open(Rational(-1), Rational(1)))) return inexact(increasing(X, std::atanh, -INF, INF));
            warn("argument may be outside (-1, 1)");
            return {Interval::top(), false};
        }
        case Fn::hypot: {
            const Ext m1 = max_abs(X), m2 = max_abs(a[1].range);
            if (m1.inf || m2.inf) return {NONNEG, false};
            return inexact(doubles(0.0, std::hypot(m1.v.to_double(), m2.v.to_double())));
        }
        case Fn::gamma:
        case Fn::fact: {
            const Interval x = f == Fn::fact ? add(X, Interval::point(Rational(1))) : X;
            if (has_nonpositive_integer(x)) warn("may be evaluated at a pole of Γ");
            return {Interval::top(), false};
        }
        case Fn::int64:
        case Fn::binary64: {
            // the conversion is monotone (truncation toward zero; rounding to nearest), and it
            // saturates beyond the range -- where the step is inadmissible: an obligation
            const Machine m = f == Fn::int64 ? Machine::int64 : Machine::binary64;
            const Interval range = machine_interval(m);
            // (whether X is within the range is an obligation of the analysis: mdf/contract.hpp)
            const Interval in = X.meet(range);
            if (in.is_empty()) return {Interval::empty(), true};
            auto conv = [&](const Bound& b) -> Bound {
                if (!b.finite()) return b;
                const Number v = to_machine(Number(b.value), m).value;
                const Rational q = v.exact() ? *v.exact() : *Rational::from_double(v.to_double());
                return Bound::closed(q);
            };
            return {Interval(conv(in.lo()), conv(in.hi())), true};
        }
        case Fn::quot: {
            const Interval& Y = a[1].range;
            if (Y.contains(Rational())) {
                warn("may divide by zero");
                return {Interval::top(), exact_args};
            }
            const Interval q = mul(X, recip(Y));
            Interval r = monotone_exact(q, [](const Rational& v) { return v.sign() < 0 ? v.ceil() : v.floor(); });
            if (!exact_args) r = add(r, Interval::closed(Rational(-1), Rational(1))).round_outward();
            return {r, exact_args};
        }
    }
    return {Interval::top(), false};
}

}  // namespace

Interval refine(const AbsVal& x, Rop op, const AbsVal& other, const MathConfig& cfg) {
    if (x.range.is_empty() || other.range.is_empty()) return {};
    Interval y = other.range;
    const bool tolerant = !x.exact || !other.exact;
    if (tolerant) {  // a Real is involved: values within the tolerance compare equal
        auto slack = [&](const Bound& b) {
            const double v = std::fabs(b.value.to_double());
            return 2 * std::max(cfg.cmp_abs_tolerance, cfg.cmp_rel_tolerance * v);
        };
        // (against 0 exactly the comparison is |x| <= max(abs, rel·|x|), x itself not rounded: for
        // |x| <= 1, |x| <= abs exactly -- the bound is ∓abs, no slack, so that a test x >= 0 keeps
        // x where the safe functions' snapping (x >= -tolerance) applies)
        auto at_zero = [&](const Bound& b) { return b.finite() && b.value == Rational() && cfg.cmp_rel_tolerance <= 1; };
        const std::optional<Rational> abs_tol = Rational::from_double(cfg.cmp_abs_tolerance);
        const Bound lo = at_zero(y.lo()) && abs_tol ? Bound::closed(-*abs_tol)
                         : y.lo().finite()           ? lower_from_double(down(y.lo().value.to_double() - slack(y.lo()), 4))
                                                     : y.lo();
        const Bound hi = at_zero(y.hi()) && abs_tol ? Bound::closed(*abs_tol)
                         : y.hi().finite()           ? upper_from_double(up(y.hi().value.to_double() + slack(y.hi()), 4))
                                                     : y.hi();
        y = Interval(lo, hi);
        if (op == Rop::Lt) op = Rop::Le;
        if (op == Rop::Gt) op = Rop::Ge;
    }
    switch (op) {
        case Rop::Le: return x.range.meet(Interval(Bound::minus_infinity(), y.hi()));
        case Rop::Lt: {
            Bound h = y.hi();
            if (h.finite()) h.open = true;
            return x.range.meet(Interval(Bound::minus_infinity(), h));
        }
        case Rop::Ge: return x.range.meet(Interval(y.lo(), Bound::plus_infinity()));
        case Rop::Gt: {
            Bound l = y.lo();
            if (l.finite()) l.open = true;
            return x.range.meet(Interval(l, Bound::plus_infinity()));
        }
        case Rop::Eq: return x.range.meet(y);
        case Rop::Ne:
            if (!tolerant && y.lo().finite() && y.lo() == y.hi()) {  // x != c: open at c
                Interval r = x.range;
                Bound lo = r.lo(), hi = r.hi();
                if (lo.finite() && lo.value == y.lo().value) lo.open = true;
                if (hi.finite() && hi.value == y.lo().value) hi.open = true;
                return Interval(lo, hi);
            }
            return x.range;
    }
    return x.range;
}

}  // namespace mdf::absint
