// Differential tests of BigInt / Rational against vectors computed by Python's
// exact int and fractions.Fraction (tests/numeric/gen_vectors.py), plus a few
// direct checks of Number.
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

#include "mdf/numeric.hpp"
#include "mdf/safe_math.hpp"

#include <cstdint>
#include <limits>
#include <random>

using namespace mdf;

namespace {

int failures = 0;
int checks = 0;

void expect(bool ok, const std::string& line, const std::string& got) {
    ++checks;
    if (!ok) {
        ++failures;
        if (failures <= 20) std::cerr << "FAIL " << line << "\n   got " << got << '\n';
    }
}

int sgn(std::strong_ordering o) { return o < 0 ? -1 : (o > 0 ? 1 : 0); }

void run_vectors(const char* path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "cannot open " << path << '\n';
        ++failures;
        return;
    }
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream is(line);
        std::string op, a, b, c, d;
        is >> op >> a >> b >> c >> d;
        if (op == "add") { auto r = BigInt::parse(a) + BigInt::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "sub") { auto r = BigInt::parse(a) - BigInt::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "mul") { auto r = BigInt::parse(a) * BigInt::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "cmp") { int r = sgn(BigInt::parse(a) <=> BigInt::parse(b)); expect(std::to_string(r) == c, line, std::to_string(r)); }
        else if (op == "gcd") { auto r = BigInt::gcd(BigInt::parse(a), BigInt::parse(b)); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "divt" || op == "dive") {
            auto [q, r] = op == "divt" ? BigInt::divmod_trunc(BigInt::parse(a), BigInt::parse(b))
                                       : BigInt::divmod_euclid(BigInt::parse(a), BigInt::parse(b));
            expect(q.to_string() == c && r.to_string() == d, line, q.to_string() + " " + r.to_string());
        }
        else if (op == "pow") { auto r = BigInt::pow(BigInt::parse(a), std::stoull(b)); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "iroot") { auto r = BigInt::iroot(BigInt::parse(a), std::stoull(b)); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "radd") { auto r = Rational::parse(a) + Rational::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "rsub") { auto r = Rational::parse(a) - Rational::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "rmul") { auto r = Rational::parse(a) * Rational::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "rdiv") { auto r = Rational::parse(a) / Rational::parse(b); expect(r.to_string() == c, line, r.to_string()); }
        else if (op == "rcmp") { int r = sgn(Rational::parse(a) <=> Rational::parse(b)); expect(std::to_string(r) == c, line, std::to_string(r)); }
        else if (op == "rfloor") { auto r = Rational::parse(a).floor(); expect(r.to_string() == b, line, r.to_string()); }
        else if (op == "rceil") { auto r = Rational::parse(a).ceil(); expect(r.to_string() == b, line, r.to_string()); }
        else if (op == "rdouble") {
            const double r = Rational::parse(a).to_double();
            const double e = std::strtod(b.c_str(), nullptr);
            // correctly rounded, or at worst the neighbouring double (truncation before strtod)
            expect(r == e || std::nextafter(r, e) == e, line, std::to_string(r));
        }
        else if (op == "rfromdouble") {
            auto r = Rational::from_double(std::strtod(a.c_str(), nullptr));
            expect(r && r->to_string() == b, line, r ? r->to_string() : "none");
        }
        else if (op == "rparse") { auto r = Rational::parse(a); expect(r.to_string() == b, line, r.to_string()); }
        else if (!op.empty()) { expect(false, line, "unknown op"); }
    }
}

void test_number() {
    expect(Number(BigInt(5)).kind() == Number::Kind::Nat, "kind 5", "");
    expect(Number(BigInt(-5)).kind() == Number::Kind::Int, "kind -5", "");
    expect(Number(Rational(BigInt(6), BigInt(3))).kind() == Number::Kind::Nat, "6/3 is stored as 2", "");
    expect(Number(Rational(BigInt(7), BigInt(2))).kind() == Number::Kind::Rat, "kind 7/2", "");
    expect(Number::real(2.0).kind() == Number::Kind::Real, "kind 2.0", "");
    expect(Number::real(2.0).to_string() == "2.0", "real prints with .0", Number::real(2.0).to_string());
    expect(Number::real(-0.0).to_string() == "0.0", "no negative zero", Number::real(-0.0).to_string());
    expect(Number::compare(Number(Rational(BigInt(1), BigInt(2))), Number::real(0.5)) == 0, "1/2 == 0.5", "");
    expect(Number(BigInt(1)) != Number::real(1.0), "structural: 1 != 1.0", "");
    expect(BigInt::from_double(1e20)->to_string() == "100000000000000000000", "from_double 1e20", "");
    expect(!BigInt::from_double(0.5), "from_double 0.5", "");
    expect(BigInt::parse("-9223372036854775808").to_ll() == -9223372036854775807LL - 1, "to_ll min", "");
    expect(!BigInt::parse("9223372036854775808").to_ll(), "to_ll overflow", "");
    bool threw = false;
    try { (void)Rational(BigInt(1), BigInt(0)); } catch (const std::domain_error&) { threw = true; }
    expect(threw, "1/0 throws", "");
}

/// The machine's numbers: binary64 correctly rounded from exact rationals (the processor's
/// division of two exact doubles is correctly rounded: the reference), int64 truncation and
/// overflow
void test_machine() {
    std::mt19937_64 rng(42);
    const std::uint64_t lim = std::uint64_t{1} << 53;
    for (int i = 0; i < 20000; ++i) {
        const auto p = static_cast<long long>(rng() % lim), q = static_cast<long long>(rng() % (lim - 1) + 1);
        const int shift = static_cast<int>(rng() % 2200) - 1100;  // down to subnormals and up to overflow
        const double want = std::ldexp(static_cast<double>(p) / static_cast<double>(q), 0);
        const Rational r{BigInt(p), BigInt(q)};
        const double got = nearest_double(r);
        expect(got == want, "nearest_double(" + r.to_string() + ")", std::to_string(got));
        // scaled by a power of two: the processor's ldexp is exact on a normal result
        const double scaled = std::ldexp(want, shift);
        if (std::isnormal(scaled) && std::isnormal(want)) {
            const Rational two = shift >= 0 ? Rational(BigInt::pow(BigInt(2), static_cast<std::uint64_t>(shift)), BigInt(1))
                                            : Rational(BigInt(1), BigInt::pow(BigInt(2), static_cast<std::uint64_t>(-shift)));
            expect(nearest_double(r * two) == scaled, "nearest_double(" + r.to_string() + " * 2^" + std::to_string(shift) + ")", "");
        }
    }
    // the least subnormal, half of it (a tie: to even, 0), and a hair above half
    const Rational tiny(BigInt(1), BigInt::pow(BigInt(2), 1074));
    expect(nearest_double(tiny) == std::numeric_limits<double>::denorm_min(), "2^-1074", "");
    expect(nearest_double(tiny * Rational(BigInt(1), BigInt(2))) == 0.0, "2^-1075 (a tie, to even)", "");
    expect(nearest_double(tiny * Rational(BigInt(1000001), BigInt(2000000))) == std::numeric_limits<double>::denorm_min(), "just above 2^-1075", "");
    expect(std::isinf(nearest_double(Rational(BigInt::pow(BigInt(2), 1024), BigInt(1)))), "2^1024 overflows", "");
    // int64: truncation toward zero, the limits, overflow
    auto m = [](const Number& v) { return to_machine(v, Machine::int64); };
    expect(m(Number(Rational(BigInt(-7), BigInt(2)))).value == Number(-3), "-7/2 -> -3 (toward zero, as C++)", "");
    expect(m(Number(BigInt(std::numeric_limits<long long>::max()))).admissible == 1, "2^63 - 1 fits", "");
    const Safe over = m(Number(BigInt::pow(BigInt(2), 63)));
    expect(over.admissible == 0 && over.value == Number(std::numeric_limits<long long>::max()), "2^63 overflows, saturated", "");
    expect(m(Number::real(1e300)).admissible == 0, "1e300 overflows an INTEGER", "");
    // binary64: 1/10 becomes the double nearest it, an exact rational; 3 stays 3
    const Safe tenth = to_machine(Number(Rational(BigInt(1), BigInt(10))), Machine::binary64);
    expect(tenth.admissible == 1 && tenth.value.exact() && tenth.value.to_double() == 0.1 && !(tenth.value == Number(Rational(BigInt(1), BigInt(10)))),
           "1/10 -> the binary64 0.1 (not 1/10)", tenth.value.to_string());
    expect(to_machine(Number(3), Machine::binary64).value == Number(3), "3 stays 3", "");
    expect(to_machine(Number(BigInt::pow(BigInt(2), 1100)), Machine::binary64).admissible == 0, "2^1100 overflows a DOUBLE", "");
    expect(to_machine(Number(BigInt::pow(BigInt(2), 1100)), Machine::exact).admissible == 1, "exact: unbounded", "");
}

}  // namespace

/// The word/GMP boundary of BigInt: values around ±2^63, where a sum, product or quotient
/// leaves the machine word (or comes back to it), against __int128; and the canonical
/// representation (a value that fits a word equals, and hashes as, the same value built otherwise)
void test_word_boundary() {
    using I = __int128;
    auto text = [](I v) {
        if (v == 0) return std::string("0");
        const bool neg = v < 0;
        unsigned __int128 m = neg ? -static_cast<unsigned __int128>(v) : static_cast<unsigned __int128>(v);
        std::string s;
        for (; m; m /= 10) s.insert(s.begin(), static_cast<char>('0' + static_cast<int>(m % 10)));
        return (neg ? "-" : "") + s;
    };
    std::mt19937_64 rng(2026);
    const long long M = std::numeric_limits<long long>::max(), m = std::numeric_limits<long long>::min();
    auto pick = [&]() -> long long {
        switch (rng() % 5) {
            case 0: return M - static_cast<long long>(rng() % 1000);
            case 1: return m + static_cast<long long>(rng() % 1000);
            case 2: return static_cast<long long>(rng() % 2000) - 1000;
            case 3: return static_cast<long long>(rng() >> (rng() % 63));
            default: return -static_cast<long long>(rng() >> 1 >> (rng() % 62));
        }
    };
    for (int k = 0; k < 20000; ++k) {
        const long long x = pick(), y = pick();
        const BigInt a(x), b(y);
        const I X = x, Y = y;
        const std::string at = "boundary " + std::to_string(x) + ", " + std::to_string(y);
        expect((a + b).to_string() == text(X + Y), at + " +", (a + b).to_string());
        expect((a - b).to_string() == text(X - Y), at + " -", (a - b).to_string());
        expect((a * b).to_string() == text(X * Y), at + " *", (a * b).to_string());
        if (y != 0) {
            auto [q, r] = BigInt::divmod_trunc(a, b);
            expect(q.to_string() == text(X / Y) && r.to_string() == text(X % Y), at + " divmod", q.to_string() + " " + r.to_string());
        }
        // back to a word: (a + b) - b is a, equal and hashed as a
        const BigInt c = (a + b) - b, d = (a * b) - (a * b) + a;
        expect(c == a && d == a && c.hash() == a.hash() && (c <=> a) == 0 && c.to_ll() == x, at + " canonical", c.to_string());
        expect(((a + b) <=> (b + a)) == 0 && sgn(a <=> b) == (x < y ? -1 : x > y ? 1 : 0), at + " order", "");
        expect(BigInt::parse(text(X * Y)) == a * b, at + " parse", BigInt::parse(text(X * Y)).to_string());
        expect(BigInt::gcd(a, b).to_string() == BigInt::gcd(BigInt::parse(text(X)), BigInt::parse(text(Y))).to_string(), at + " gcd", "");
    }
    // the decimal digits at the powers of ten (mpz_sizeinbase may be one too big)
    BigInt p(1);
    for (std::size_t n = 1; n < 60; ++n) {
        expect(p.digits() == n && (p - BigInt(1)).digits() == std::max<std::size_t>(1, n - 1), "digits 10^" + std::to_string(n - 1), std::to_string(p.digits()));
        p = p * BigInt(10);
    }
    // -2^63: negating it leaves the word
    expect((-BigInt(m)).to_string() == "9223372036854775808" && -(-BigInt(m)) == BigInt(m), "negating -2^63", (-BigInt(m)).to_string());
    expect(BigInt::gcd(BigInt(m), BigInt(0)).to_string() == "9223372036854775808", "gcd(-2^63, 0)", BigInt::gcd(BigInt(m), BigInt(0)).to_string());
}

int main(int argc, char** argv) {
    run_vectors(argc > 1 ? argv[1] : "tests/numeric/vectors.txt");
    test_number();
    test_machine();
    test_word_boundary();
    std::cout << checks - failures << '/' << checks << " numeric checks passed\n";
    return failures == 0 ? 0 : 1;
}
