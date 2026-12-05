// formallogic -- total ("safe") arithmetic and mathematical functions on Number.
// GNU GPL v3 or later (see COPYING).
#include "mdf/safe_math.hpp"

#include <cfloat>
#include <cstdint>
#include <tuple>
#include <limits>
#include <cmath>
#include <optional>
#include <cstdlib>
#include <stdexcept>

namespace mdf {

namespace {

constexpr double PI = 3.14159265358979323846;
constexpr double LN10 = 2.30258509299404568402;
constexpr double LN2 = 0.69314718055994530942;

Safe ok(Number v) { return {std::move(v), 1, {}}; }
Safe bad(Number v, std::string why) { return {std::move(v), 0, std::move(why)}; }

bool all_exact(const std::vector<Number>& a) {
    for (const auto& n : a)
        if (!n.is_exact()) return false;
    return true;
}

/// 0, exact if every argument is exact.
Number zero_like(const std::vector<Number>& a) { return all_exact(a) ? Number(0) : Number::real(0.0); }

/// A double result: NaN and ±inf are not real numbers we can return.
Safe real(double d) {
    if (std::isnan(d)) return bad(Number::real(0.0), "not a number");
    if (std::isinf(d)) return bad(Number::real(d > 0 ? DBL_MAX : -DBL_MAX), "overflow: result too large for a double");
    return ok(Number::real(d));
}

/// Like real(), but keeps the flag and reason of an inadmissible case.
Safe real_bad(double d, std::string why) {
    Safe s = real(d);
    s.admissible = 0;
    if (s.reason.empty()) s.reason = std::move(why);
    else s.reason = why + "; " + s.reason;
    return s;
}

/// cos(π t), exact at multiples of 1/2.
double cospi(double t) {
    double r = std::fmod(std::fabs(t), 2.0);
    if (r == 0.0) return 1.0;
    if (r == 0.5 || r == 1.5) return 0.0;
    if (r == 1.0) return -1.0;
    return std::cos(PI * r);
}

/// log of a positive BigInt, also beyond the double range.
double big_log(const BigInt& b) {
    const std::string s = b.to_string();
    if (s.size() <= 300) return std::log(b.to_double());
    const double m = std::strtod(("0." + s.substr(0, 17)).c_str(), nullptr);
    return std::log(m) + static_cast<double>(s.size()) * LN10;
}

/// log|x| for x != 0, also for exact values beyond the double range.
double log_abs(const Number& x) {
    if (auto q = x.exact()) return big_log(q->num().abs()) - big_log(q->den());
    return std::log(std::fabs(x.to_double()));
}

std::optional<Rational> exact_pow(const Rational& q, std::uint64_t n, const MathConfig& cfg) {
    const double digits = static_cast<double>(std::max(q.num().digits(), q.den().digits())) * static_cast<double>(n);
    if (digits > static_cast<double>(cfg.max_exact_digits)) return std::nullopt;
    return Rational(BigInt::pow(q.num(), n), BigInt::pow(q.den(), n));
}

/// The exact k-th root of q >= 0, if it is rational.
std::optional<Rational> exact_root(const Rational& q, std::uint64_t k) {
    const BigInt r = BigInt::iroot(q.num(), k);
    if (BigInt::pow(r, k) != q.num()) return std::nullopt;
    const BigInt s = BigInt::iroot(q.den(), k);
    if (BigInt::pow(s, k) != q.den()) return std::nullopt;
    return Rational(r, s);
}

/// A positive integer index (exact, or an integral Real), if any.
std::optional<std::uint64_t> positive_index(const Number& n) {
    if (const BigInt* b = n.as_bigint()) {
        auto v = b->to_ll();
        if (v && *v > 0) return static_cast<std::uint64_t>(*v);
        return std::nullopt;
    }
    if (!n.is_exact() && n.is_integer() && n.to_double() >= 1 && n.to_double() < 1.8e19)
        return static_cast<std::uint64_t>(n.to_double());
    return std::nullopt;
}

// --------------------------------------------------------------------------- roots and powers

/// |x|^(1/k) for k >= 1, exact when possible.
Number root_magnitude(const Number& ax, std::uint64_t k) {
    if (auto q = ax.exact())
        if (auto r = exact_root(*q, k)) return Number(*r);
    const double d = ax.to_double();
    if (k == 2) return Number::real(std::sqrt(d));
    if (k == 3) return Number::real(std::cbrt(d));
    return Number::real(std::pow(d, 1.0 / static_cast<double>(k)));
}

Number abs_number(const Number& x) {
    if (auto q = x.exact()) return Number(q->sign() < 0 ? -*q : *q);
    return Number::real(std::fabs(x.to_double()));
}

Safe safe_root(const Number& x, const Number& n, const MathConfig& cfg, const char* name) {
    const auto k = positive_index(n);
    if (!k) return bad(zero_like({x, n}), "root index must be a positive integer");
    if (x.sign() >= 0) {
        Number r = root_magnitude(x, *k);
        if (!r.is_exact()) return real(r.to_double());
        return ok(r);
    }
    if (!x.is_exact() && x.to_double() >= -cfg.tolerance && *k % 2 == 0) return ok(Number::real(0.0));  // snapped
    Number mag = root_magnitude(abs_number(x), *k);
    if (*k % 2 == 1) {  // odd root of a negative number: real
        if (auto q = mag.exact()) return ok(Number(-*q));
        return real(-mag.to_double());
    }
    const std::string why = std::string(name) + " of a negative number: not a real number";
    if (*k == 2) return bad(zero_like({x}), why);  // principal value i·sqrt|x|: real part 0
    return real_bad(mag.to_double() * cospi(1.0 / static_cast<double>(*k)), why);
}

Safe safe_pow(const Number& x, const Number& y, const MathConfig& cfg) {
    const bool y_integer = y.is_integer();
    if (y_integer) {
        if (x.is_exact() && y.is_exact()) {
            const auto n = y.as_bigint()->to_ll();
            const Rational qx = *x.exact();
            if (n && *n < 0 && qx.sign() == 0) return bad(Number(0), "0 to a negative power: division by zero");
            if (n) {
                const Rational base = *n >= 0 ? qx : Rational(1) / qx;
                const std::uint64_t e = *n >= 0 ? static_cast<std::uint64_t>(*n) : static_cast<std::uint64_t>(-(*n + 1)) + 1;
                if (auto r = exact_pow(base, e, cfg)) return ok(Number(*r));
            }
        }
        if (x.is_zero() && y.sign() < 0) return bad(zero_like({x, y}), "0 to a negative power: division by zero");
        return real(std::pow(x.to_double(), y.to_double()));
    }
    // non-integer exponent
    const std::vector<Number> args{x, y};
    if (x.sign() == 0) {
        if (y.sign() > 0) return ok(zero_like(args));
        return bad(zero_like(args), "0 to a negative power: division by zero");
    }
    auto magnitude = [&](const Number& ax) -> Number {  // ax^y for ax > 0
        if (ax.is_exact() && y.is_exact()) {
            const Rational qy = *y.exact();
            auto p = qy.num().to_ll();
            auto q = qy.den().to_ll();
            if (p && q) {
                if (auto r = exact_root(*ax.exact(), static_cast<std::uint64_t>(*q))) {
                    const Rational base = *p >= 0 ? *r : Rational(1) / *r;
                    const std::uint64_t e = static_cast<std::uint64_t>(*p >= 0 ? *p : -*p);
                    if (auto v = exact_pow(base, e, cfg)) return Number(*v);
                }
            }
        }
        const double v = std::pow(ax.to_double(), y.to_double());
        return std::isfinite(v) ? Number::real(v) : Number::real(v > 0 ? DBL_MAX : 0.0);
    };
    if (x.sign() > 0) {
        Number m = magnitude(x);
        if (!m.is_exact()) return real(std::pow(x.to_double(), y.to_double()));
        return ok(m);
    }
    // negative base, non-integer exponent: principal value |x|^y · e^{iπy}, real part |x|^y · cos(πy)
    const std::string why = "negative base with a non-integer exponent: not a real number";
    const double c = cospi(y.to_double());
    if (c == 0.0) return bad(zero_like(args), why);
    Number m = magnitude(abs_number(x));
    return real_bad(m.to_double() * c, why);
}

// --------------------------------------------------------------------------- division

Safe safe_divmod(Fn f, const Number& x, const Number& y) {
    if (y.is_zero()) {
        if (f == Fn::mod) return bad(x, "remainder by zero");
        return bad(zero_like({x, y}), "division by zero");
    }
    if (x.is_exact() && y.is_exact()) {
        const Rational qx = *x.exact(), qy = *y.exact();
        if (f == Fn::div) return ok(Number(qx / qy));
        const Rational ay = qy.sign() < 0 ? -qy : qy;
        BigInt q = (qx / ay).floor();
        if (qy.sign() < 0) q = -q;
        if (f == Fn::idiv) return ok(Number(q));
        return ok(Number(qx - Rational(q) * qy));
    }
    const double dx = x.to_double(), dy = y.to_double();
    if (f == Fn::div) return real(dx / dy);
    const double ay = std::fabs(dy);
    double r = std::fmod(dx, ay);
    if (r < 0) r += ay;
    if (f == Fn::mod) return real(r);
    return real((dx - r) / dy);
}

// --------------------------------------------------------------------------- rounding

Safe safe_round(Fn f, const Number& x) {
    if (const BigInt* b = x.as_bigint()) return ok(Number(*b));
    if (auto q = x.exact()) {
        switch (f) {
            case Fn::floor: return ok(Number(q->floor()));
            case Fn::ceil: return ok(Number(q->ceil()));
            case Fn::trunc: return ok(Number(q->sign() >= 0 ? q->floor() : q->ceil()));
            default: {  // half away from zero
                const Rational half(BigInt(1), BigInt(2));
                if (q->sign() >= 0) return ok(Number((*q + half).floor()));
                return ok(Number(-((-*q + half).floor())));
            }
        }
    }
    const double d = x.to_double();
    double r = 0;
    switch (f) {
        case Fn::floor: r = std::floor(d); break;
        case Fn::ceil: r = std::ceil(d); break;
        case Fn::trunc: r = std::trunc(d); break;
        default: r = std::round(d); break;
    }
    return ok(Number(*BigInt::from_double(r)));
}

// --------------------------------------------------------------------------- Γ and factorial

Safe safe_gamma(const Number& x, const MathConfig& cfg) {
    if (x.is_integer() && x.sign() <= 0) return bad(zero_like({x}), "Γ has a pole at 0, -1, -2, …");
    if (const BigInt* b = x.as_bigint()) {  // exact positive integer n: (n-1)!
        auto n = b->to_ll();
        if (n && std::lgamma(static_cast<double>(*n)) / LN10 < static_cast<double>(cfg.max_exact_digits)) {
            BigInt r(1);
            for (long long k = 2; k < *n; ++k) r = r * BigInt(k);
            return ok(Number(r));
        }
    }
    return real(std::tgamma(x.to_double()));
}

// --------------------------------------------------------------------------- the table

struct Info {
    Fn f;
    const char* name;
    int arity;
};

const Info INFO[] = {
    {Fn::add, "add", 2},     {Fn::sub, "sub", 2},       {Fn::mul, "mul", 2},     {Fn::div, "div", 2},
    {Fn::idiv, "idiv", 2},   {Fn::mod, "mod", 2},       {Fn::pow, "pow", 2},     {Fn::neg, "neg", 1},
    {Fn::abs, "abs", 1},     {Fn::sign, "sign", 1},     {Fn::floor, "floor", 1}, {Fn::ceil, "ceil", 1},
    {Fn::round, "round", 1}, {Fn::trunc, "trunc", 1},   {Fn::min, "min", 2},     {Fn::max, "max", 2},
    {Fn::sqrt, "sqrt", 1},   {Fn::root, "root", 2},     {Fn::exp, "exp", 1},     {Fn::log, "log", 1},
    {Fn::log2, "log2", 1},   {Fn::log10, "log10", 1},   {Fn::logb, "logb", 2},   {Fn::sin, "sin", 1},
    {Fn::cos, "cos", 1},     {Fn::tan, "tan", 1},       {Fn::cot, "cot", 1},     {Fn::sec, "sec", 1},
    {Fn::csc, "csc", 1},     {Fn::asin, "asin", 1},     {Fn::acos, "acos", 1},   {Fn::atan, "atan", 1},
    {Fn::atan2, "atan2", 2}, {Fn::sinh, "sinh", 1},     {Fn::cosh, "cosh", 1},   {Fn::tanh, "tanh", 1},
    {Fn::asinh, "asinh", 1}, {Fn::acosh, "acosh", 1},   {Fn::atanh, "atanh", 1}, {Fn::hypot, "hypot", 2},
    {Fn::gamma, "gamma", 1}, {Fn::fact, "fact", 1},     {Fn::int64, "int64", 1}, {Fn::binary64, "binary64", 1},
    {Fn::quot, "quot", 2},
};

const Info& info(Fn f) {
    for (const Info& i : INFO)
        if (i.f == f) return i;
    throw std::invalid_argument("unknown Fn");
}

}  // namespace

const char* fn_name(Fn f) noexcept { return info(f).name; }
int fn_arity(Fn f) noexcept { return info(f).arity; }

const std::vector<Fn>& all_fns() {
    static const std::vector<Fn> fns = [] {
        std::vector<Fn> v;
        for (const Info& i : INFO) v.push_back(i.f);
        return v;
    }();
    return fns;
}

double nearest_double(const Rational& q) {
    if (q.sign() == 0) return 0.0;
    const bool negative = q.sign() < 0;
    const BigInt n = q.num().abs(), d = q.den();
    // q ≈ m 2^-k with m of 62 or 63 bits: k from the magnitudes, then adjusted
    static const BigInt lo = BigInt::pow(BigInt(2), 62), hi = BigInt::pow(BigInt(2), 63);
    const double ln = std::log2(n.to_double() > 0 && std::isfinite(n.to_double()) ? n.to_double() : 1.0) +
                      (std::isfinite(n.to_double()) ? 0.0 : static_cast<double>(n.digits()) * 3.3219280948873626);
    const double ld = std::log2(d.to_double() > 0 && std::isfinite(d.to_double()) ? d.to_double() : 1.0) +
                      (std::isfinite(d.to_double()) ? 0.0 : static_cast<double>(d.digits()) * 3.3219280948873626);
    long long k = 62 - static_cast<long long>(std::floor(ln - ld));
    auto quotient = [&](long long kk) {
        const BigInt num = kk >= 0 ? n * BigInt::pow(BigInt(2), static_cast<std::uint64_t>(kk)) : n;
        const BigInt den = kk >= 0 ? d : d * BigInt::pow(BigInt(2), static_cast<std::uint64_t>(-kk));
        return BigInt::divmod_trunc(num, den);
    };
    auto [m, r] = quotient(k);
    for (int guard = 0; guard < 200 && (m < lo || !(m < hi)); ++guard) {
        k += m < lo ? 1 : -1;
        std::tie(m, r) = quotient(k);
    }
    // round to odd: a sticky bit in the last place, so the one rounding below (to 53 bits, or
    // fewer for a subnormal) is the correct one -- the 64-bit significand of long double holds m
    unsigned long long bits = static_cast<unsigned long long>(*m.to_ll()) | (r.is_zero() ? 0ULL : 1ULL);
    static_assert(std::numeric_limits<long double>::digits >= 64, "the round-to-odd step needs a 64-bit significand");
    const long double exact = std::ldexp(static_cast<long double>(bits), static_cast<int>(-k));
    const double out = static_cast<double>(exact);
    return negative ? -out : out;
}

Safe to_machine(const Number& v, Machine m) {
    if (m == Machine::exact || v.is_data()) return {v, 1, {}};
    if (m == Machine::int64) {
        static const BigInt max = BigInt(std::numeric_limits<long long>::max()), min = BigInt(std::numeric_limits<long long>::min());
        BigInt i;
        if (auto e = v.exact()) {
            i = BigInt::divmod_trunc(e->num(), e->den()).first;  // toward zero
        } else {
            const double x = v.to_double();
            if (!(std::fabs(x) < 9.3e18)) {  // beyond any int64 (and not NaN: Reals are finite)
                return {Number(x < 0 ? min : max), 0, "overflow: " + v.to_string() + " is beyond a 64-bit INTEGER"};
            }
            i = *BigInt::from_double(std::trunc(x));
        }
        if (max < i) return {Number(max), 0, "overflow: " + v.to_string() + " is beyond a 64-bit INTEGER"};
        if (i < min) return {Number(min), 0, "overflow: " + v.to_string() + " is beyond a 64-bit INTEGER"};
        return {Number(i), 1, {}};
    }
    // binary64
    double x;
    if (auto e = v.exact()) x = nearest_double(*e);
    else x = v.to_double();
    if (!std::isfinite(x)) {
        const double big = std::numeric_limits<double>::max();
        return {Number::real(x < 0 ? -big : big), 0, "overflow: " + v.to_string() + " is beyond a binary64 DOUBLE"};
    }
    // an integral double stays an exact integer (3.0 is 3), as the tower keeps numbers
    if (std::trunc(x) == x && std::fabs(x) < 9.0e15) return {Number(static_cast<long long>(x)), 1, {}};
    if (auto q = Rational::from_double(x)) return {Number(*q), 1, {}};
    return {Number::real(x), 1, {}};
}

namespace {

Number bin_value(BigInt n) {  // least significant bit outermost: B1 (B0 (… BZ))
    std::vector<bool> bits;
    while (!n.is_zero()) {
        auto [q, r] = BigInt::divmod_trunc(n, BigInt(2));
        bits.push_back(!r.is_zero());
        n = q;
    }
    Number acc = make_data("bin.BZ", {});
    for (auto it = bits.rbegin(); it != bits.rend(); ++it) acc = make_data(*it ? "bin.B1" : "bin.B0", {acc});
    return acc;
}

Number z_value(const BigInt& i) { return make_data(i.is_negative() ? "z.Zneg" : "z.Zpos", {bin_value(i.abs())}); }

BigInt integer_toward_zero(const Number& v) {
    if (auto e = v.exact()) return BigInt::divmod_trunc(e->num(), e->den()).first;
    return *BigInt::from_double(std::trunc(v.to_double()));
}

std::optional<BigInt> bin_number(const Number& v) {
    const Data* d = v.data();
    if (!d) return std::nullopt;
    if (d->tag == "bin.BZ") return BigInt(0);
    if ((d->tag == "bin.B0" || d->tag == "bin.B1") && d->fields.size() == 1) {
        auto rest = bin_number(d->fields[0]);
        if (!rest) return std::nullopt;
        return *rest * BigInt(2) + BigInt(d->tag == "bin.B1" ? 1 : 0);
    }
    return std::nullopt;
}

std::optional<BigInt> z_number(const Number& v) {
    const Data* d = v.data();
    if (!d || d->fields.size() != 1 || (d->tag != "z.Zpos" && d->tag != "z.Zneg")) return std::nullopt;
    auto m = bin_number(d->fields[0]);
    if (!m) return std::nullopt;
    return d->tag == "z.Zneg" ? -*m : *m;
}

}  // namespace

Number christine_value(const Number& v, const std::string& type) {
    if (v.is_data()) return v;
    if (type == "bin") return bin_value(v.sign() <= 0 ? BigInt(0) : integer_toward_zero(v));
    if (type == "z") return z_value(integer_toward_zero(v));
    if (type == "float") {
        const double x = to_machine(v, Machine::binary64).value.to_double();
        const Number sign(std::signbit(x) ? 1 : 0);  // bool: false (0), true (1)
        if (x == 0) return make_data("float.FZero", {sign});
        int e = 0;
        const double f = std::frexp(std::fabs(x), &e);  // |x| = f 2^e, f in [1/2, 1)
        long long m = static_cast<long long>(std::ldexp(f, 53)), ee = e - 53;
        if (ee < -1074) {  // subnormal: the least exponent
            m = static_cast<long long>(std::ldexp(std::fabs(x), 1074));
            ee = -1074;
        }
        return make_data("float.FFin", {sign, bin_value(BigInt(m)), z_value(BigInt(ee))});
    }
    return v;
}

std::optional<double> float_double(const Number& v) {
    const Data* d = v.data();
    if (!d) return std::nullopt;
    const auto sign = [&](std::size_t i) { return i < d->fields.size() && !d->fields[i].is_zero(); };
    if (d->tag == "float.FZero") return sign(0) ? -0.0 : 0.0;
    if (d->tag == "float.FInf") return sign(0) ? -std::numeric_limits<double>::infinity() : std::numeric_limits<double>::infinity();
    if (d->tag == "float.FNaN") return std::numeric_limits<double>::quiet_NaN();
    if (d->tag != "float.FFin") return std::nullopt;
    const Safe s = number_value(v);  // (exact, and refused unless a binary64 value)
    if (!s.admissible) return std::nullopt;
    return s.value.to_double();  // (exact: a binary64 value)
}

Number float_data(double d) {
    if (std::isnan(d)) return make_data("float.FNaN", {});
    const Number sign(std::signbit(d) ? 1 : 0);
    if (std::isinf(d)) return make_data("float.FInf", {sign});
    if (d == 0) return make_data("float.FZero", {sign});
    return christine_value(Number::real(d), "float");
}

Safe number_value(const Number& v) {
    const Data* d = v.data();
    if (!d) return {v, 1, {}};
    if (auto n = bin_number(v)) return {Number(*n), 1, {}};
    if (auto i = z_number(v)) return {Number(*i), 1, {}};
    if (d->tag == "float.FZero") return {Number(0), 1, {}};
    if (d->tag == "float.FFin" && d->fields.size() == 3) {
        auto m = bin_number(d->fields[1]);
        auto e = z_number(d->fields[2]);
        if (m && e) {
            const auto ee = e->to_ll();
            if (!ee) return {Number(0), 0, "a float's exponent beyond any machine"};
            // the services exchange binary64 values only: m < 2^53 and e in [-1074, 971] (m 2^e at
            // most the largest binary64, (2^53 - 1) 2^971); a float of a wider format is not one
            if (!(*m < BigInt::pow(BigInt(2), 53)) || *ee < -1074 || *ee > 971)
                return {Number(0), 0, "a float that is no binary64 value (the services exchange binary64 only)"};
            const BigInt p = BigInt::pow(BigInt(2), static_cast<std::uint64_t>(*ee < 0 ? -*ee : *ee));
            Rational q = *ee < 0 ? Rational(*m, p) : Rational(*m * p, BigInt(1));
            if (!d->fields[0].is_zero()) q = -q;
            return {Number(q), 1, {}};
        }
    }
    if (d->tag == "float.FInf") {
        const double big = std::numeric_limits<double>::max();
        return {Number::real(d->fields.empty() || d->fields[0].is_zero() ? big : -big), 0, "an infinite float (saturated)"};
    }
    if (d->tag == "float.FNaN") return {Number(0), 0, "a NaN float"};
    return {v, 1, {}};
}

int compare_tolerant(const Number& a, const Number& b, const MathConfig& cfg) {
    if (a.is_data() || b.is_data()) {  // structured values: by structure (== and != are what matter)
        const auto c = a <=> b;
        return c < 0 ? -1 : (c > 0 ? 1 : 0);
    }
    if (a.is_exact() && b.is_exact()) {
        const auto c = *a.exact() <=> *b.exact();
        return c < 0 ? -1 : (c > 0 ? 1 : 0);
    }
    const double x = a.to_double(), y = b.to_double();
    const double tol = std::max(cfg.cmp_abs_tolerance, cfg.cmp_rel_tolerance * std::max(std::fabs(x), std::fabs(y)));
    if (std::fabs(x - y) <= tol) return 0;
    return x < y ? -1 : 1;
}

Number pi_value() { return Number::real(PI); }
Number e_value() { return Number::real(2.71828182845904523536); }

Safe apply(Fn f, const std::vector<Number>& a, const MathConfig& cfg) {
    if (static_cast<int>(a.size()) != fn_arity(f))
        throw std::invalid_argument(std::string("wrong number of arguments for ") + fn_name(f));
    for (const Number& v : a)
        if (v.is_data()) return Safe{Number(0), 0, std::string(fn_name(f)) + " of a structured value (" + v.to_string() + "): not a number"};
    const Number& x = a[0];
    const bool x0 = x.is_exact() && x.is_zero();                              // exact 0
    const bool x1 = x.is_exact() && Number::compare(x, Number(1)) == 0;       // exact 1
    const double dx = x.to_double();
    const double tol = cfg.tolerance;
    auto near_pole = [&](double v) { return !x.is_exact() && std::fabs(v) <= tol * std::max(1.0, std::fabs(dx)); };

    switch (f) {
        case Fn::add:
        case Fn::sub:
        case Fn::mul: {
            const Number& y = a[1];
            if (x.is_exact() && y.is_exact()) {
                const Rational qx = *x.exact(), qy = *y.exact();
                return ok(Number(f == Fn::add ? qx + qy : (f == Fn::sub ? qx - qy : qx * qy)));
            }
            const double dy = y.to_double();
            return real(f == Fn::add ? dx + dy : (f == Fn::sub ? dx - dy : dx * dy));
        }
        case Fn::div:
        case Fn::idiv:
        case Fn::mod: return safe_divmod(f, x, a[1]);
        case Fn::pow: return safe_pow(x, a[1], cfg);

        case Fn::neg:
            if (auto q = x.exact()) return ok(Number(-*q));
            return real(-dx);
        case Fn::abs: return ok(abs_number(x));
        case Fn::sign: return ok(x.is_exact() ? Number(x.sign()) : Number::real(x.sign()));
        case Fn::floor:
        case Fn::ceil:
        case Fn::round:
        case Fn::trunc: return safe_round(f, x);
        case Fn::min:
        case Fn::max: {
            const auto c = Number::compare(x, a[1]);
            return ok((f == Fn::min) == (c <= 0) ? x : a[1]);
        }

        case Fn::sqrt: return safe_root(x, Number(2), cfg, "square root");
        case Fn::root: return safe_root(x, a[1], cfg, "even root");

        case Fn::exp:
            if (x0) return ok(Number(1));
            return real(std::exp(dx));
        case Fn::log:
        case Fn::log2:
        case Fn::log10: {
            const double scale = f == Fn::log ? 1.0 : (f == Fn::log2 ? LN2 : LN10);
            if (x.sign() == 0) return bad(zero_like(a), "logarithm of 0");
            if (x1) return ok(Number(0));
            if (x.sign() < 0) return real_bad(log_abs(x) / scale, "logarithm of a negative number: not a real number");
            return real(log_abs(x) / scale);
        }
        case Fn::logb: {
            const Number& b = a[1];
            std::string why;
            if (x.sign() == 0) why = "logarithm of 0";
            else if (x.sign() < 0) why = "logarithm of a negative number: not a real number";
            if (b.sign() == 0) why += std::string(why.empty() ? "" : "; ") + "logarithm base 0";
            else if (b.sign() < 0) why += std::string(why.empty() ? "" : "; ") + "negative logarithm base: not a real number";
            const double lb = b.sign() == 0 ? 0.0 : log_abs(b);
            if (lb == 0.0) {
                if (b.sign() != 0) why += std::string(why.empty() ? "" : "; ") + "logarithm base ±1: division by zero";
                return bad(zero_like(a), why);
            }
            if (x1) return why.empty() ? ok(Number(0)) : bad(Number(0), why);
            const double v = x.sign() == 0 ? 0.0 : log_abs(x) / lb;
            return why.empty() ? real(v) : real_bad(v, why);
        }

        case Fn::sin:
            if (x0) return ok(Number(0));
            return real(std::sin(dx));
        case Fn::cos:
            if (x0) return ok(Number(1));
            return real(std::cos(dx));
        case Fn::tan:
            if (x0) return ok(Number(0));
            if (near_pole(std::cos(dx))) return bad(Number::real(0.0), "tangent at a pole (π/2 + kπ)");
            return real(std::tan(dx));
        case Fn::sec:
            if (x0) return ok(Number(1));
            if (near_pole(std::cos(dx))) return bad(Number::real(0.0), "secant at a pole (π/2 + kπ)");
            return real(1.0 / std::cos(dx));
        case Fn::cot:
            if (x0) return bad(Number(0), "cotangent at a pole (kπ)");
            if (near_pole(std::sin(dx))) return bad(Number::real(0.0), "cotangent at a pole (kπ)");
            return real(std::cos(dx) / std::sin(dx));
        case Fn::csc:
            if (x0) return bad(Number(0), "cosecant at a pole (kπ)");
            if (near_pole(std::sin(dx))) return bad(Number::real(0.0), "cosecant at a pole (kπ)");
            return real(1.0 / std::sin(dx));
        case Fn::asin:
            if (x0) return ok(Number(0));
            if (std::fabs(dx) <= 1) return real(std::asin(dx));
            if (!x.is_exact() && std::fabs(dx) <= 1 + tol) return real(std::asin(dx > 0 ? 1.0 : -1.0));
            return real_bad(dx > 0 ? PI / 2 : -PI / 2, "arcsine outside [-1, 1]: not a real number");
        case Fn::acos:
            if (x1) return ok(Number(0));
            if (std::fabs(dx) <= 1) return real(std::acos(dx));
            if (!x.is_exact() && std::fabs(dx) <= 1 + tol) return real(std::acos(dx > 0 ? 1.0 : -1.0));
            if (dx > 1) return bad(zero_like(a), "arccosine outside [-1, 1]: not a real number");
            return real_bad(PI, "arccosine outside [-1, 1]: not a real number");
        case Fn::atan:
            if (x0) return ok(Number(0));
            return real(std::atan(dx));
        case Fn::atan2: {
            const Number& xx = a[1];  // atan2(y, x): a[0] = y, a[1] = x
            if (x.is_zero() && xx.is_zero()) return bad(zero_like(a), "atan2(0, 0) is undefined");
            if (x0 && xx.is_exact() && xx.sign() > 0) return ok(Number(0));
            return real(std::atan2(dx, xx.to_double()));
        }

        case Fn::sinh:
            if (x0) return ok(Number(0));
            return real(std::sinh(dx));
        case Fn::cosh:
            if (x0) return ok(Number(1));
            return real(std::cosh(dx));
        case Fn::tanh:
            if (x0) return ok(Number(0));
            return real(std::tanh(dx));
        case Fn::asinh:
            if (x0) return ok(Number(0));
            return real(std::asinh(dx));
        case Fn::acosh:
            if (x1) return ok(Number(0));
            if (dx >= 1) return real(std::acosh(dx));
            if (!x.is_exact() && dx >= 1 - tol) return ok(Number::real(0.0));
            if (dx < -1) return real_bad(std::acosh(-dx), "arcosh below 1: not a real number");
            return bad(zero_like(a), "arcosh below 1: not a real number");
        case Fn::atanh:
            if (x0) return ok(Number(0));
            if (std::fabs(dx) < 1) return real(std::atanh(dx));
            if (std::fabs(dx) == 1) return bad(zero_like(a), "artanh has a pole at ±1");
            return real_bad(0.5 * std::log(std::fabs((1 + dx) / (1 - dx))), "artanh outside (-1, 1): not a real number");
        case Fn::hypot:
            if (x.is_exact() && a[1].is_exact() && x.is_zero() && a[1].is_zero()) return ok(Number(0));
            return real(std::hypot(dx, a[1].to_double()));
        case Fn::gamma: return safe_gamma(x, cfg);
        case Fn::fact: {
            if (x.is_integer() && x.sign() < 0) return bad(zero_like(a), "factorial of a negative integer: pole of Γ");
            Safe s = apply(Fn::add, x, Number(1), cfg);
            return safe_gamma(s.value, cfg);
        }
        case Fn::int64: return to_machine(x, Machine::int64);
        case Fn::binary64: return to_machine(x, Machine::binary64);
        case Fn::quot: {
            const Number& y = a[1];
            if (y.is_zero()) return bad(zero_like(a), "division by zero");
            if (auto qx = x.exact())
                if (auto qy = y.exact()) {
                    const Rational q = *qx / *qy;
                    return ok(Number(BigInt::divmod_trunc(q.num(), q.den()).first));
                }
            return real(std::trunc(dx / y.to_double()));
        }
    }
    throw std::invalid_argument("unhandled Fn");
}

}  // namespace mdf
