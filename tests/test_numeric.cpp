// Differential tests of BigInt / Rational against vectors computed by Python's
// exact int and fractions.Fraction (tests/numeric/gen_vectors.py), plus a few
// direct checks of Number.
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

#include "mdf/numeric.hpp"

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

}  // namespace

int main(int argc, char** argv) {
    run_vectors(argc > 1 ? argv[1] : "tests/numeric/vectors.txt");
    test_number();
    std::cout << checks - failures << '/' << checks << " numeric checks passed\n";
    return failures == 0 ? 0 : 1;
}
