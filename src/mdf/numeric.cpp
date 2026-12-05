// formallogic -- exact and inexact numbers for the While language.
// GNU GPL v3 or later (see COPYING).
#include "mdf/numeric.hpp"

#include <cctype>

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <stdexcept>

#include <gmp.h>

namespace mdf {

namespace {
std::size_t mix(std::size_t seed, std::size_t v) noexcept {
    return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}
}  // namespace

// =========================================================================== BigInt
//
// GMP (gmplib.org) for the values beyond a long long; the arithmetic on small values tries the
// machine word first (__builtin_*_overflow) and goes to GMP only when it overflows.  Notes from
// GMP's manual: mpz_get_d truncates towards zero (so to_double does not use it: it rounds to
// nearest as before); mpz_sizeinbase in base 10 is exact or 1 too big (digits() corrects it);
// mpz_root truncates (iroot's floor, for a ≥ 0).

static_assert(sizeof(long) == sizeof(long long), "mpz_set_si/mpz_get_si take a long: 64 bits");

struct BigIntAccess {
    static mpz_ptr z(const BigInt& b) noexcept { return static_cast<mpz_ptr>(b.big_); }
    /// out := b
    static void load(mpz_ptr out, const BigInt& b) {
        if (b.big_) mpz_set(out, z(b));
        else mpz_set_si(out, b.s_);
    }
    /// the canonical BigInt of z (a word when it fits)
    static BigInt from(mpz_srcptr v) {
        BigInt r;
        if (mpz_fits_slong_p(v)) {
            r.s_ = mpz_get_si(v);
        } else {
            auto* p = new __mpz_struct;
            mpz_init_set(p, v);
            r.big_ = p;
        }
        return r;
    }
};

namespace {
/// a temporary mpz
struct Z {
    mpz_t v;
    Z() { mpz_init(v); }
    explicit Z(const BigInt& b) {
        mpz_init(v);
        BigIntAccess::load(v, b);
    }
    Z(const Z&) = delete;
    Z& operator=(const Z&) = delete;
    ~Z() { mpz_clear(v); }
    BigInt get() const { return BigIntAccess::from(v); }
};

unsigned long long magnitude(long long v) noexcept {
    return v < 0 ? 0ULL - static_cast<unsigned long long>(v) : static_cast<unsigned long long>(v);
}
}  // namespace

BigInt::BigInt(const BigInt& o) : s_(o.s_) {
    if (o.big_) {
        auto* p = new __mpz_struct;
        mpz_init_set(p, static_cast<mpz_srcptr>(o.big_));
        big_ = p;
    }
}

BigInt& BigInt::operator=(const BigInt& o) {
    if (this == &o) return *this;
    if (o.big_) {
        if (big_) {
            mpz_set(static_cast<mpz_ptr>(big_), static_cast<mpz_srcptr>(o.big_));
        } else {
            auto* p = new __mpz_struct;
            mpz_init_set(p, static_cast<mpz_srcptr>(o.big_));
            big_ = p;
        }
    } else if (big_) {
        mpz_clear(static_cast<mpz_ptr>(big_));
        delete static_cast<mpz_ptr>(big_);
        big_ = nullptr;
    }
    s_ = o.s_;
    return *this;
}

BigInt& BigInt::operator=(BigInt&& o) noexcept {
    if (this == &o) return *this;
    if (big_) {
        mpz_clear(static_cast<mpz_ptr>(big_));
        delete static_cast<mpz_ptr>(big_);
    }
    s_ = o.s_;
    big_ = o.big_;
    o.s_ = 0;
    o.big_ = nullptr;
    return *this;
}

BigInt::~BigInt() {
    if (big_) {
        mpz_clear(static_cast<mpz_ptr>(big_));
        delete static_cast<mpz_ptr>(big_);
    }
}

int BigInt::sign() const noexcept {
    if (big_) return mpz_sgn(static_cast<mpz_srcptr>(big_));
    return (s_ > 0) - (s_ < 0);
}

bool BigInt::is_even() const noexcept {
    if (big_) return mpz_even_p(static_cast<mpz_srcptr>(big_));
    return (s_ & 1) == 0;
}

BigInt BigInt::parse(std::string_view s) {
    std::string_view d = s;
    if (!d.empty() && (d.front() == '-' || d.front() == '+')) d.remove_prefix(1);
    if (d.empty() || !std::all_of(d.begin(), d.end(), [](char c) { return c >= '0' && c <= '9'; }))
        throw std::invalid_argument("BigInt::parse: not an integer");
    const bool neg = s.front() == '-';
    if (d.size() <= 18) {  // < 10^18 < 2^63: a word
        long long v = 0;
        for (char c : d) v = v * 10 + (c - '0');
        return BigInt(neg ? -v : v);
    }
    Z z;
    mpz_set_str(z.v, std::string(d).c_str(), 10);
    if (neg) mpz_neg(z.v, z.v);
    return z.get();
}

std::optional<BigInt> BigInt::from_double(double d) {
    if (!std::isfinite(d) || std::floor(d) != d) return std::nullopt;
    Z z;
    mpz_set_d(z.v, d);  // exact: d is integral
    return z.get();
}

std::size_t BigInt::digits() const noexcept {
    if (!big_) {
        std::size_t n = 1;
        for (unsigned long long m = magnitude(s_); m >= 10; m /= 10) ++n;
        return n;
    }
    const auto z = static_cast<mpz_srcptr>(big_);
    std::size_t n = mpz_sizeinbase(z, 10);  // exact or 1 too big
    mpz_t p;
    mpz_init(p);
    mpz_ui_pow_ui(p, 10, n - 1);
    if (mpz_cmpabs(z, p) < 0) --n;
    mpz_clear(p);
    return n;
}

double BigInt::to_double() const {
    if (!big_) return static_cast<double>(s_);  // rounded as the hardware rounds
    return std::strtod(to_string().c_str(), nullptr);
}

std::string BigInt::to_string() const {
    if (!big_) return std::to_string(s_);
    const auto z = static_cast<mpz_srcptr>(big_);
    std::string out(mpz_sizeinbase(z, 10) + 2, '\0');
    mpz_get_str(out.data(), 10, z);
    out.resize(std::char_traits<char>::length(out.c_str()));
    return out;
}

BigInt BigInt::operator-() const {
    if (!big_ && s_ != std::numeric_limits<long long>::min()) return BigInt(-s_);
    Z z(*this);
    mpz_neg(z.v, z.v);
    return z.get();
}

BigInt BigInt::abs() const { return sign() < 0 ? -*this : *this; }

BigInt operator+(const BigInt& a, const BigInt& b) {
    long long r;
    if (!a.big_ && !b.big_ && !__builtin_add_overflow(a.s_, b.s_, &r)) return BigInt(r);
    Z x(a), y(b);
    mpz_add(x.v, x.v, y.v);
    return x.get();
}

BigInt operator-(const BigInt& a, const BigInt& b) {
    long long r;
    if (!a.big_ && !b.big_ && !__builtin_sub_overflow(a.s_, b.s_, &r)) return BigInt(r);
    Z x(a), y(b);
    mpz_sub(x.v, x.v, y.v);
    return x.get();
}

BigInt operator*(const BigInt& a, const BigInt& b) {
    long long r;
    if (!a.big_ && !b.big_ && !__builtin_mul_overflow(a.s_, b.s_, &r)) return BigInt(r);
    Z x(a), y(b);
    mpz_mul(x.v, x.v, y.v);
    return x.get();
}

std::pair<BigInt, BigInt> BigInt::divmod_trunc(const BigInt& a, const BigInt& b) {
    if (b.is_zero()) throw std::domain_error("BigInt: division by zero");
    if (!a.big_ && !b.big_ && !(a.s_ == std::numeric_limits<long long>::min() && b.s_ == -1))
        return {BigInt(a.s_ / b.s_), BigInt(a.s_ % b.s_)};  // C++ truncates, as mpz_tdiv_qr
    Z x(a), y(b), q, r;
    mpz_tdiv_qr(q.v, r.v, x.v, y.v);
    return {q.get(), r.get()};
}

std::pair<BigInt, BigInt> BigInt::divmod_euclid(const BigInt& a, const BigInt& b) {
    auto [q, r] = divmod_trunc(a, b);
    if (r.is_negative()) {
        if (b.is_negative()) {
            q = q + BigInt(1);
            r = r - b;
        } else {
            q = q - BigInt(1);
            r = r + b;
        }
    }
    return {std::move(q), std::move(r)};
}

BigInt BigInt::gcd(BigInt a, BigInt b) {
    if (!a.big_ && !b.big_) {
        unsigned long long x = magnitude(a.s_), y = magnitude(b.s_);
        while (y) {
            const unsigned long long t = x % y;
            x = y;
            y = t;
        }
        if (x <= static_cast<unsigned long long>(std::numeric_limits<long long>::max())) return BigInt(static_cast<long long>(x));
    }
    Z x(a), y(b);
    mpz_gcd(x.v, x.v, y.v);
    return x.get();
}

BigInt BigInt::pow(const BigInt& base, std::uint64_t exp) {
    Z z(base);
    mpz_pow_ui(z.v, z.v, exp);
    return z.get();
}

BigInt BigInt::iroot(const BigInt& a, std::uint64_t n) {
    if (a.is_negative() || n == 0) throw std::domain_error("BigInt::iroot");
    if (a.is_zero() || n == 1) return a;
    Z z(a);
    mpz_root(z.v, z.v, n);  // truncated: ⌊a^(1/n)⌋
    return z.get();
}

bool operator==(const BigInt& a, const BigInt& b) noexcept {
    if (!a.big_ && !b.big_) return a.s_ == b.s_;
    if (!a.big_ || !b.big_) return false;  // canonical: one fits a word, the other does not
    return mpz_cmp(static_cast<mpz_srcptr>(a.big_), static_cast<mpz_srcptr>(b.big_)) == 0;
}

std::strong_ordering operator<=>(const BigInt& a, const BigInt& b) noexcept {
    int c;
    if (!a.big_ && !b.big_) return a.s_ <=> b.s_;
    if (!a.big_) c = -mpz_cmp_si(static_cast<mpz_srcptr>(b.big_), a.s_);
    else if (!b.big_) c = mpz_cmp_si(static_cast<mpz_srcptr>(a.big_), b.s_);
    else c = mpz_cmp(static_cast<mpz_srcptr>(a.big_), static_cast<mpz_srcptr>(b.big_));
    return c < 0 ? std::strong_ordering::less : (c > 0 ? std::strong_ordering::greater : std::strong_ordering::equal);
}

std::size_t BigInt::hash() const noexcept {
    // as before GMP: the limbs of |x| in base 10^9, least significant first (hashes, and the order
    // of unordered containers, unchanged)
    constexpr unsigned long BASE = 1000000000UL;
    std::size_t h = sign() < 0 ? 0x51ed27 : 0x2545f491;
    if (!big_) {
        for (unsigned long long m = magnitude(s_); m; m /= BASE) h = mix(h, static_cast<std::uint32_t>(m % BASE));
        return h;
    }
    mpz_t m;
    mpz_init(m);
    mpz_abs(m, static_cast<mpz_srcptr>(big_));
    while (mpz_sgn(m) != 0) h = mix(h, static_cast<std::uint32_t>(mpz_tdiv_q_ui(m, m, BASE)));
    mpz_clear(m);
    return h;
}

// =========================================================================== Rational

Rational::Rational(BigInt n) : num_(std::move(n)), den_(1) {}

Rational::Rational(BigInt num, BigInt den) {
    if (den.is_zero()) throw std::domain_error("Rational: zero denominator");
    if (den.is_negative()) {
        num = -num;
        den = -den;
    }
    const BigInt g = BigInt::gcd(num, den);
    if (g != BigInt(1) && !g.is_zero()) {
        num = BigInt::divmod_trunc(num, g).first;
        den = BigInt::divmod_trunc(den, g).first;
    }
    if (num.is_zero()) den = BigInt(1);
    num_ = std::move(num);
    den_ = std::move(den);
}

Rational Rational::parse(std::string_view s) {
    if (auto slash = s.find('/'); slash != std::string_view::npos)
        return Rational(BigInt::parse(s.substr(0, slash)), BigInt::parse(s.substr(slash + 1)));
    // decimal: [sign] digits [. digits] [e|E [sign] digits]
    long long exp10 = 0;
    if (auto e = s.find_first_of("eE"); e != std::string_view::npos) {
        const std::string ex(s.substr(e + 1));
        std::size_t used = 0;
        exp10 = std::stoll(ex, &used);
        if (used != ex.size()) throw std::invalid_argument("Rational::parse: bad exponent");
        s = s.substr(0, e);
    }
    std::string digits;
    bool neg = false;
    if (!s.empty() && (s.front() == '-' || s.front() == '+')) {
        neg = s.front() == '-';
        s.remove_prefix(1);
    }
    if (auto dot = s.find('.'); dot != std::string_view::npos) {
        digits = std::string(s.substr(0, dot)) + std::string(s.substr(dot + 1));
        exp10 -= static_cast<long long>(s.size() - dot - 1);
    } else {
        digits = std::string(s);
    }
    if (digits.empty()) throw std::invalid_argument("Rational::parse: empty");
    BigInt m = BigInt::parse(digits);
    if (neg) m = -m;
    if (exp10 >= 0) return Rational(m * BigInt::pow(BigInt(10), static_cast<std::uint64_t>(exp10)));
    return Rational(m, BigInt::pow(BigInt(10), static_cast<std::uint64_t>(-exp10)));
}

std::optional<Rational> Rational::from_double(double d) {
    if (!std::isfinite(d)) return std::nullopt;
    if (d == 0) return Rational();
    int e = 0;
    const double m = std::frexp(d, &e);  // d = m * 2^e, 0.5 <= |m| < 1
    const long long mi = static_cast<long long>(std::ldexp(m, 53));
    e -= 53;
    const BigInt num(mi);
    if (e >= 0) return Rational(num * BigInt::pow(BigInt(2), static_cast<std::uint64_t>(e)));
    return Rational(num, BigInt::pow(BigInt(2), static_cast<std::uint64_t>(-e)));
}

double Rational::to_double() const {
    if (is_integer()) return num_.to_double();
    // ~25 significant decimal digits of |num/den|, then let strtod round.
    const long long k = std::max<long long>(
        0, 25 + static_cast<long long>(den_.digits()) - static_cast<long long>(num_.digits()));
    const BigInt q = BigInt::divmod_trunc(num_.abs() * BigInt::pow(BigInt(10), static_cast<std::uint64_t>(k)), den_).first;
    const std::string s = (num_.is_negative() ? "-" : "") + q.to_string() + "e-" + std::to_string(k);
    return std::strtod(s.c_str(), nullptr);
}

std::string Rational::to_string() const {
    return is_integer() ? num_.to_string() : num_.to_string() + "/" + den_.to_string();
}

Rational operator+(const Rational& a, const Rational& b) { return Rational(a.num_ * b.den_ + b.num_ * a.den_, a.den_ * b.den_); }
Rational operator-(const Rational& a, const Rational& b) { return Rational(a.num_ * b.den_ - b.num_ * a.den_, a.den_ * b.den_); }
Rational operator*(const Rational& a, const Rational& b) { return Rational(a.num_ * b.num_, a.den_ * b.den_); }
Rational operator/(const Rational& a, const Rational& b) {
    if (b.num_.is_zero()) throw std::domain_error("Rational: division by zero");
    return Rational(a.num_ * b.den_, a.den_ * b.num_);
}

BigInt Rational::floor() const { return BigInt::divmod_euclid(num_, den_).first; }
BigInt Rational::ceil() const { return -(Rational(-num_, den_, true).floor()); }

std::strong_ordering operator<=>(const Rational& a, const Rational& b) { return a.num_ * b.den_ <=> b.num_ * a.den_; }

std::size_t Rational::hash() const noexcept { return mix(num_.hash(), den_.hash()); }

// =========================================================================== Number

Number::Number(Rational q) {
    if (q.is_integer())
        v_ = q.num();
    else
        v_ = std::move(q);
}

Number Number::real(double d) {
    if (!std::isfinite(d)) throw std::domain_error("Number::real: not a finite double");
    Number n;
    n.v_ = d == 0 ? 0.0 : d;  // no negative zero: keeps == and hash consistent
    return n;
}

Number::Kind Number::kind() const noexcept {
    if (is_data()) return Kind::Data;
    if (auto b = std::get_if<BigInt>(&v_)) return b->is_negative() ? Kind::Int : Kind::Nat;
    if (std::holds_alternative<Rational>(v_)) return Kind::Rat;
    return Kind::Real;
}

bool Number::is_integer() const noexcept {
    if (is_data()) return false;
    if (std::holds_alternative<BigInt>(v_)) return true;
    if (std::holds_alternative<Rational>(v_)) return false;
    const double d = std::get<double>(v_);
    return std::floor(d) == d;
}

int Number::sign() const noexcept {
    if (is_data()) return 0;
    if (auto b = std::get_if<BigInt>(&v_)) return b->sign();
    if (auto q = std::get_if<Rational>(&v_)) return q->sign();
    const double d = std::get<double>(v_);
    return d > 0 ? 1 : (d < 0 ? -1 : 0);
}

std::optional<Rational> Number::exact() const {
    if (auto b = std::get_if<BigInt>(&v_)) return Rational(*b);
    if (auto q = std::get_if<Rational>(&v_)) return *q;
    return std::nullopt;
}

double Number::to_double() const {
    if (is_data()) return 0.0;  // (not a number: arithmetic on it is inadmissible)
    if (auto b = std::get_if<BigInt>(&v_)) return b->to_double();
    if (auto q = std::get_if<Rational>(&v_)) return q->to_double();
    return std::get<double>(v_);
}

std::string Number::to_string() const {
    if (const Data* d = data()) {
        std::string s;
        for (const auto& f : d->fields) s += (s.empty() ? "" : ", ") + f.to_string();
        if (d->tag.empty()) return "(" + s + ")";
        return d->fields.empty() ? d->tag : d->tag + "(" + s + ")";
    }
    if (auto b = std::get_if<BigInt>(&v_)) return b->to_string();
    if (auto q = std::get_if<Rational>(&v_)) return q->to_string();
    char buf[64];
    auto res = std::to_chars(buf, buf + sizeof buf, std::get<double>(v_));
    std::string s(buf, res.ptr);
    if (s.find_first_of(".eEn") == std::string::npos) s += ".0";
    return s;
}

bool operator==(const Number& a, const Number& b) { return (a <=> b) == 0; }

Number make_data(std::string tag, std::vector<Number> fields) {
    return Number(std::make_shared<const Data>(Data{std::move(tag), std::move(fields)}));
}

namespace {
Number parse_at(const std::string& s, std::size_t& i) {
    auto skip = [&] {
        while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i;
    };
    auto fields = [&]() {
        std::vector<Number> out;
        ++i;  // (
        skip();
        if (i < s.size() && s[i] == ')') {
            ++i;
            return out;
        }
        while (true) {
            out.push_back(parse_at(s, i));
            skip();
            if (i < s.size() && s[i] == ',') {
                ++i;
                continue;
            }
            if (i < s.size() && s[i] == ')') {
                ++i;
                return out;
            }
            throw std::invalid_argument("not a value: " + s);
        }
    };
    skip();
    if (i >= s.size()) throw std::invalid_argument("not a value: " + s);
    if (s[i] == '(') return make_data("", fields());
    if (std::isalpha(static_cast<unsigned char>(s[i])) && s.compare(i, 3, "inf") != 0) {
        std::size_t j = i;
        while (j < s.size() && (std::isalnum(static_cast<unsigned char>(s[j])) || s[j] == '_' || s[j] == '.')) ++j;
        std::string tag = s.substr(i, j - i);
        i = j;
        skip();
        if (i < s.size() && s[i] == '(') return make_data(tag, fields());
        return make_data(tag, {});
    }
    std::size_t j = i;
    while (j < s.size() && (std::isalnum(static_cast<unsigned char>(s[j])) || s[j] == '.' || s[j] == '/' || s[j] == '-' || s[j] == '+')) ++j;
    const std::string t = s.substr(i, j - i);
    i = j;
    if (t.find_first_of(".eEni") != std::string::npos && t.find('/') == std::string::npos) return Number::real(std::stod(t));
    return Number(Rational::parse(t));
}
}  // namespace

Number parse_value(const std::string& text) {
    std::size_t i = 0;
    Number v = parse_at(text, i);
    while (i < text.size() && std::isspace(static_cast<unsigned char>(text[i]))) ++i;
    if (i != text.size()) throw std::invalid_argument("not a value: " + text);
    return v;
}

std::strong_ordering operator<=>(const Number& a, const Number& b) {
    if (a.v_.index() != b.v_.index()) return a.v_.index() <=> b.v_.index();
    if (auto x = std::get_if<DataP>(&a.v_)) {
        const Data& p = **x;
        const Data& q = *std::get<DataP>(b.v_);
        if (auto c = p.tag <=> q.tag; c != 0) return c;
        if (p.fields.size() != q.fields.size()) return p.fields.size() <=> q.fields.size();
        for (std::size_t i = 0; i < p.fields.size(); ++i)
            if (auto c = p.fields[i] <=> q.fields[i]; c != 0) return c;
        return std::strong_ordering::equal;
    }
    if (auto x = std::get_if<BigInt>(&a.v_)) return *x <=> std::get<BigInt>(b.v_);
    if (auto x = std::get_if<Rational>(&a.v_)) return *x <=> std::get<Rational>(b.v_);
    const double x = std::get<double>(a.v_), y = std::get<double>(b.v_);
    return x < y ? std::strong_ordering::less : (x > y ? std::strong_ordering::greater : std::strong_ordering::equal);
}

std::partial_ordering Number::compare(const Number& a, const Number& b) {
    // structured values: equal or not, never ordered
    if (a.is_data() || b.is_data()) return a == b ? std::partial_ordering::equivalent : std::partial_ordering::unordered;
    if (a.is_exact() && b.is_exact()) return *a.exact() <=> *b.exact();
    return a.to_double() <=> b.to_double();
}

std::size_t Number::hash() const noexcept {
    if (const Data* d = data()) {
        std::size_t h = mix(4, std::hash<std::string>{}(d->tag));
        for (const auto& f : d->fields) h = mix(h, f.hash());
        return h;
    }
    if (auto b = std::get_if<BigInt>(&v_)) return mix(1, b->hash());
    if (auto q = std::get_if<Rational>(&v_)) return mix(2, q->hash());
    return mix(3, std::hash<double>{}(std::get<double>(v_)));
}

const char* kind_name(Number::Kind k) noexcept {
    switch (k) {
        case Number::Kind::Nat: return "Nat";
        case Number::Kind::Int: return "Int";
        case Number::Kind::Rat: return "Rat";
        case Number::Kind::Real: return "Real";
        case Number::Kind::Data: return "Data";
    }
    return "?";
}

}  // namespace mdf
