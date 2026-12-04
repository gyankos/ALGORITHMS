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

namespace mdf {

namespace {
std::size_t mix(std::size_t seed, std::size_t v) noexcept {
    return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}
}  // namespace

// =========================================================================== BigInt

BigInt::BigInt(long long v) {
    neg_ = v < 0;
    unsigned long long m = neg_ ? 0ULL - static_cast<unsigned long long>(v) : static_cast<unsigned long long>(v);
    while (m) {
        mag_.push_back(static_cast<std::uint32_t>(m % BASE));
        m /= BASE;
    }
}

void BigInt::trim() noexcept {
    while (!mag_.empty() && mag_.back() == 0) mag_.pop_back();
    if (mag_.empty()) neg_ = false;
}

BigInt BigInt::parse(std::string_view s) {
    bool neg = false;
    if (!s.empty() && (s.front() == '-' || s.front() == '+')) {
        neg = s.front() == '-';
        s.remove_prefix(1);
    }
    if (s.empty() || !std::all_of(s.begin(), s.end(), [](char c) { return c >= '0' && c <= '9'; }))
        throw std::invalid_argument("BigInt::parse: not an integer");
    BigInt r;
    for (std::size_t end = s.size(); end > 0;) {
        const std::size_t begin = end >= 9 ? end - 9 : 0;
        std::uint32_t limb = 0;
        for (std::size_t k = begin; k < end; ++k) limb = limb * 10 + static_cast<std::uint32_t>(s[k] - '0');
        r.mag_.push_back(limb);
        end = begin;
    }
    r.neg_ = neg;
    r.trim();
    return r;
}

std::optional<BigInt> BigInt::from_double(double d) {
    if (!std::isfinite(d) || std::floor(d) != d) return std::nullopt;
    char buf[400];
    std::snprintf(buf, sizeof buf, "%.0f", d);  // exact for integral doubles (glibc, MSVC)
    return parse(buf);
}

std::size_t BigInt::digits() const noexcept {
    if (mag_.empty()) return 1;
    std::size_t top = 0;
    for (std::uint32_t t = mag_.back(); t; t /= 10) ++top;
    return (mag_.size() - 1) * 9 + top;
}

std::optional<long long> BigInt::to_ll() const noexcept {
    static const BigInt lo(std::numeric_limits<long long>::min()), hi(std::numeric_limits<long long>::max());
    if (*this < lo || *this > hi) return std::nullopt;
    unsigned long long m = 0;  // |value| <= 2^63 fits
    for (std::size_t k = mag_.size(); k-- > 0;) m = m * BASE + mag_[k];
    return neg_ ? static_cast<long long>(0ULL - m) : static_cast<long long>(m);
}

double BigInt::to_double() const { return std::strtod(to_string().c_str(), nullptr); }

std::string BigInt::to_string() const {
    if (mag_.empty()) return "0";
    std::string s = neg_ ? "-" : "";
    s += std::to_string(mag_.back());
    char buf[16];
    for (std::size_t k = mag_.size() - 1; k-- > 0;) {
        std::snprintf(buf, sizeof buf, "%09u", mag_[k]);
        s += buf;
    }
    return s;
}

int BigInt::cmp_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b) {
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    for (std::size_t k = a.size(); k-- > 0;)
        if (a[k] != b[k]) return a[k] < b[k] ? -1 : 1;
    return 0;
}

std::vector<std::uint32_t> BigInt::add_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b) {
    std::vector<std::uint32_t> r;
    r.reserve(std::max(a.size(), b.size()) + 1);
    std::uint32_t carry = 0;
    for (std::size_t k = 0; k < std::max(a.size(), b.size()) || carry; ++k) {
        std::uint64_t cur = carry;
        if (k < a.size()) cur += a[k];
        if (k < b.size()) cur += b[k];
        r.push_back(static_cast<std::uint32_t>(cur % BASE));
        carry = static_cast<std::uint32_t>(cur / BASE);
    }
    return r;
}

// |a| >= |b| required.
std::vector<std::uint32_t> BigInt::sub_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b) {
    std::vector<std::uint32_t> r(a);
    std::int64_t borrow = 0;
    for (std::size_t k = 0; k < r.size(); ++k) {
        std::int64_t cur = static_cast<std::int64_t>(r[k]) - borrow - (k < b.size() ? b[k] : 0);
        borrow = cur < 0;
        if (cur < 0) cur += BASE;
        r[k] = static_cast<std::uint32_t>(cur);
    }
    while (!r.empty() && r.back() == 0) r.pop_back();
    return r;
}

std::vector<std::uint32_t> BigInt::mul_mag(const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b) {
    if (a.empty() || b.empty()) return {};
    std::vector<std::uint64_t> acc(a.size() + b.size(), 0);
    for (std::size_t i = 0; i < a.size(); ++i) {
        std::uint64_t carry = 0;
        for (std::size_t j = 0; j < b.size() || carry; ++j) {
            std::uint64_t cur = acc[i + j] + carry + (j < b.size() ? static_cast<std::uint64_t>(a[i]) * b[j] : 0);
            acc[i + j] = cur % BASE;
            carry = cur / BASE;
        }
    }
    std::vector<std::uint32_t> r(acc.begin(), acc.end());
    while (!r.empty() && r.back() == 0) r.pop_back();
    return r;
}

std::vector<std::uint32_t> BigInt::mul_small(const std::vector<std::uint32_t>& a, std::uint32_t m) {
    if (m == 0 || a.empty()) return {};
    std::vector<std::uint32_t> r;
    r.reserve(a.size() + 1);
    std::uint64_t carry = 0;
    for (std::size_t k = 0; k < a.size() || carry; ++k) {
        std::uint64_t cur = carry + (k < a.size() ? static_cast<std::uint64_t>(a[k]) * m : 0);
        r.push_back(static_cast<std::uint32_t>(cur % BASE));
        carry = cur / BASE;
    }
    return r;
}

std::pair<std::vector<std::uint32_t>, std::vector<std::uint32_t>> BigInt::divmod_mag(
    const std::vector<std::uint32_t>& a, const std::vector<std::uint32_t>& b) {
    if (cmp_mag(a, b) < 0) return {{}, a};
    if (b.size() == 1) {  // short division
        std::vector<std::uint32_t> q(a.size());
        std::uint64_t rem = 0;
        for (std::size_t k = a.size(); k-- > 0;) {
            std::uint64_t cur = a[k] + rem * BASE;
            q[k] = static_cast<std::uint32_t>(cur / b[0]);
            rem = cur % b[0];
        }
        while (!q.empty() && q.back() == 0) q.pop_back();
        std::vector<std::uint32_t> r;
        if (rem) r.push_back(static_cast<std::uint32_t>(rem));
        return {q, r};
    }
    // Schoolbook long division; each quotient digit found by binary search.
    std::vector<std::uint32_t> q(a.size(), 0), r;
    for (std::size_t k = a.size(); k-- > 0;) {
        r.insert(r.begin(), a[k]);
        while (!r.empty() && r.back() == 0) r.pop_back();
        std::uint32_t lo = 0, hi = BASE - 1;
        while (lo < hi) {
            const std::uint32_t mid = lo + (hi - lo + 1) / 2;
            if (cmp_mag(mul_small(b, mid), r) <= 0)
                lo = mid;
            else
                hi = mid - 1;
        }
        q[k] = lo;
        if (lo) r = sub_mag(r, mul_small(b, lo));
    }
    while (!q.empty() && q.back() == 0) q.pop_back();
    return {q, r};
}

BigInt BigInt::operator-() const {
    BigInt r = *this;
    if (!r.is_zero()) r.neg_ = !r.neg_;
    return r;
}

BigInt BigInt::abs() const {
    BigInt r = *this;
    r.neg_ = false;
    return r;
}

BigInt operator+(const BigInt& a, const BigInt& b) {
    BigInt r;
    if (a.neg_ == b.neg_) {
        r.mag_ = BigInt::add_mag(a.mag_, b.mag_);
        r.neg_ = a.neg_;
    } else if (BigInt::cmp_mag(a.mag_, b.mag_) >= 0) {
        r.mag_ = BigInt::sub_mag(a.mag_, b.mag_);
        r.neg_ = a.neg_;
    } else {
        r.mag_ = BigInt::sub_mag(b.mag_, a.mag_);
        r.neg_ = b.neg_;
    }
    r.trim();
    return r;
}

BigInt operator-(const BigInt& a, const BigInt& b) { return a + (-b); }

BigInt operator*(const BigInt& a, const BigInt& b) {
    BigInt r;
    r.mag_ = BigInt::mul_mag(a.mag_, b.mag_);
    r.neg_ = a.neg_ != b.neg_;
    r.trim();
    return r;
}

std::pair<BigInt, BigInt> BigInt::divmod_trunc(const BigInt& a, const BigInt& b) {
    if (b.is_zero()) throw std::domain_error("BigInt: division by zero");
    auto [qm, rm] = divmod_mag(a.mag_, b.mag_);
    BigInt q, r;
    q.mag_ = std::move(qm);
    q.neg_ = a.neg_ != b.neg_;
    q.trim();
    r.mag_ = std::move(rm);
    r.neg_ = a.neg_;
    r.trim();
    return {q, r};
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
    return {q, r};
}

BigInt BigInt::gcd(BigInt a, BigInt b) {
    a = a.abs();
    b = b.abs();
    while (!b.is_zero()) {
        BigInt r = divmod_trunc(a, b).second;
        a = std::move(b);
        b = std::move(r);
    }
    return a;
}

BigInt BigInt::pow(const BigInt& base, std::uint64_t exp) {
    BigInt result(1), b = base;
    while (exp) {
        if (exp & 1) result = result * b;
        exp >>= 1;
        if (exp) b = b * b;
    }
    return result;
}

BigInt BigInt::iroot(const BigInt& a, std::uint64_t n) {
    if (a.is_negative() || n == 0) throw std::domain_error("BigInt::iroot");
    if (a.is_zero() || n == 1) return a;
    // a < 10^digits <= 2^(4·digits): for n >= 4·digits the root is in [1, 2), i.e. 1.
    if (n >= 4 * static_cast<std::uint64_t>(a.digits())) return BigInt(1);
    // Start above the root: 10^ceil(digits/n) > a^(1/n).
    BigInt x = pow(BigInt(10), (a.digits() + n - 1) / n);
    const BigInt nn(static_cast<long long>(n)), n1(static_cast<long long>(n - 1));
    for (;;) {
        BigInt y = divmod_trunc(n1 * x + divmod_trunc(a, pow(x, n - 1)).first, nn).first;
        if (y >= x) return x;
        x = std::move(y);
    }
}

std::strong_ordering operator<=>(const BigInt& a, const BigInt& b) {
    if (a.neg_ != b.neg_) return a.neg_ ? std::strong_ordering::less : std::strong_ordering::greater;
    const int c = BigInt::cmp_mag(a.mag_, b.mag_);
    const int s = a.neg_ ? -c : c;
    return s < 0 ? std::strong_ordering::less : (s > 0 ? std::strong_ordering::greater : std::strong_ordering::equal);
}

std::size_t BigInt::hash() const noexcept {
    std::size_t h = neg_ ? 0x51ed27 : 0x2545f491;
    for (std::uint32_t limb : mag_) h = mix(h, limb);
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
