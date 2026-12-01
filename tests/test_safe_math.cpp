// Tests of the safe mathematical functions: explicit cases (including the ones
// in the original request) and a grid of real inputs checked against the real
// parts of Python's cmath principal values (tests/numeric/gen_cmath.py).
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

#include "mdf/safe_math.hpp"

using namespace mdf;

namespace {

int failures = 0;
int checks = 0;
const double PI = 3.14159265358979323846;

Number R(double d) { return Number::real(d); }
Number Q(long long n, long long d) { return Number(Rational(BigInt(n), BigInt(d))); }

/// Exact expectation: same kind and value as `expected`.
void same(const char* what, const Safe& s, const Number& expected, int admissible) {
    ++checks;
    if (!(s.value == expected) || s.admissible != admissible) {
        ++failures;
        std::cerr << "FAIL " << what << ": got " << s.value.to_string() << " [" << kind_name(s.value.kind()) << "] flag "
                  << s.admissible << " (" << s.reason << "), expected " << expected.to_string() << " ["
                  << kind_name(expected.kind()) << "] flag " << admissible << '\n';
    }
}

/// Inexact expectation.
void near(const char* what, const Safe& s, double expected, int admissible, double rel = 1e-12) {
    ++checks;
    const double v = s.value.to_double();
    const bool ok = std::fabs(v - expected) <= rel * std::max(1.0, std::fabs(expected)) && s.admissible == admissible &&
                    std::isfinite(v);
    if (!ok) {
        ++failures;
        std::cerr << "FAIL " << what << ": got " << s.value.to_string() << " flag " << s.admissible << " (" << s.reason
                  << "), expected " << expected << " flag " << admissible << '\n';
    }
}

void test_requested_examples() {
    const Number pi = pi_value(), e = e_value();
    // arcsin(x) outside [-1, 1]: real part of the principal value
    near("asin(2)", apply(Fn::asin, Number(2)), PI / 2, 0);
    near("asin(-3/2)", apply(Fn::asin, Q(-3, 2)), -PI / 2, 0);
    near("asin(1/2)", apply(Fn::asin, Q(1, 2)), PI / 6, 1);
    // atan(0,0)
    same("atan2(0,0)", apply(Fn::atan2, Number(0), Number(0)), Number(0), 0);
    same("atan2(0.0,0.0)", apply(Fn::atan2, R(0), R(0)), R(0), 0);
    near("atan2(1,-1)", apply(Fn::atan2, Number(1), Number(-1)), 3 * PI / 4, 1);
    // tan(π/2)
    const Number half_pi = apply(Fn::div, pi, Number(2)).value;
    same("tan(pi/2)", apply(Fn::tan, half_pi), R(0), 0);
    const Number three_half_pi = apply(Fn::mul, half_pi, Number(3)).value;
    same("tan(3pi/2)", apply(Fn::tan, three_half_pi), R(0), 0);
    near("tan(pi/4)", apply(Fn::tan, apply(Fn::div, pi, Number(4)).value), 1.0, 1);
    // log(x <= 0)
    same("log(0)", apply(Fn::log, Number(0)), Number(0), 0);
    near("log(-e)", apply(Fn::log, apply(Fn::neg, e).value), 1.0, 0);
    same("log(1)", apply(Fn::log, Number(1)), Number(0), 1);
    // sqrt(x < 0)
    same("sqrt(-4)", apply(Fn::sqrt, Number(-4)), Number(0), 0);
    same("sqrt(-4.0)", apply(Fn::sqrt, R(-4)), R(0), 0);
    same("sqrt(4)", apply(Fn::sqrt, Number(4)), Number(2), 1);
    same("sqrt(9/4)", apply(Fn::sqrt, Q(9, 4)), Q(3, 2), 1);
    near("sqrt(2)", apply(Fn::sqrt, Number(2)), std::sqrt(2.0), 1);
    // x / 0
    same("1/0", apply(Fn::div, Number(1), Number(0)), Number(0), 0);
    same("1.5/0.0", apply(Fn::div, R(1.5), R(0)), R(0), 0);
    same("7/2", apply(Fn::div, Number(7), Number(2)), Q(7, 2), 1);
    // e^(-y), y decimal: always a positive real
    near("exp(-0.5)", apply(Fn::exp, R(-0.5)), std::exp(-0.5), 1);
    near("e^(-2.5)", apply(Fn::pow, e, R(-2.5)), std::exp(-2.5), 1, 1e-14);
    // a negative base with a decimal exponent is not real: real part of the principal value
    same("(-e)^0.5", apply(Fn::pow, apply(Fn::neg, e).value, R(0.5)), R(0), 0);
    near("(-8)^(1/3)", apply(Fn::pow, Number(-8), Q(1, 3)), 1.0, 0, 1e-15);
    near("(-8)^0.25", apply(Fn::pow, R(-8), R(0.25)), std::pow(8.0, 0.25) * std::cos(PI / 4), 0);
}

void test_exactness() {
    same("2^-3", apply(Fn::pow, Number(2), Number(-3)), Q(1, 8), 1);
    same("(2/3)^3", apply(Fn::pow, Q(2, 3), Number(3)), Q(8, 27), 1);
    same("8^(2/3)", apply(Fn::pow, Number(8), Q(2, 3)), Number(4), 1);
    same("(27/8)^(-1/3)", apply(Fn::pow, Q(27, 8), Q(-1, 3)), Q(2, 3), 1);
    near("2^(1/2)", apply(Fn::pow, Number(2), Q(1, 2)), std::sqrt(2.0), 1);
    same("0^0", apply(Fn::pow, Number(0), Number(0)), Number(1), 1);
    same("0^-1", apply(Fn::pow, Number(0), Number(-1)), Number(0), 0);
    same("0^(-1/2)", apply(Fn::pow, Number(0), Q(-1, 2)), Number(0), 0);
    same("2^100", apply(Fn::pow, Number(2), Number(100)), Number(BigInt::parse("1267650600228229401496703205376")), 1);
    same("root(-8,3)", apply(Fn::root, Number(-8), Number(3)), Number(-2), 1);
    near("root(-16,4)", apply(Fn::root, Number(-16), Number(4)), std::sqrt(2.0), 0);
    same("root(8,0)", apply(Fn::root, Number(8), Number(0)), Number(0), 0);
    same("root(8,1/2)", apply(Fn::root, Number(8), Q(1, 2)), Number(0), 0);
    same("fact(20)", apply(Fn::fact, Number(20)), Number(BigInt::parse("2432902008176640000")), 1);
    same("fact(30)", apply(Fn::fact, Number(30)), Number(BigInt::parse("265252859812191058636308480000000")), 1);
    same("gamma(5)", apply(Fn::gamma, Number(5)), Number(24), 1);
    near("gamma(0.5)", apply(Fn::gamma, R(0.5)), std::sqrt(PI), 1);
    same("gamma(0)", apply(Fn::gamma, Number(0)), Number(0), 0);
    same("gamma(-2.0)", apply(Fn::gamma, R(-2)), R(0), 0);
    same("fact(-1)", apply(Fn::fact, Number(-1)), Number(0), 0);
    same("exp(0)", apply(Fn::exp, Number(0)), Number(1), 1);
    same("cos(0)", apply(Fn::cos, Number(0)), Number(1), 1);
    same("acos(1)", apply(Fn::acos, Number(1)), Number(0), 1);
    same("sign(-7/2)", apply(Fn::sign, Q(-7, 2)), Number(-1), 1);
    same("abs(-7/2)", apply(Fn::abs, Q(-7, 2)), Q(7, 2), 1);
    same("min(1/2, 0.4)", apply(Fn::min, Q(1, 2), R(0.4)), R(0.4), 1);
    same("max(1/2, 0.4)", apply(Fn::max, Q(1, 2), R(0.4)), Q(1, 2), 1);
}

void test_division_and_rounding() {
    // Euclidean: 0 <= mod(x, y) < |y|
    same("idiv(7,-2)", apply(Fn::idiv, Number(7), Number(-2)), Number(-3), 1);
    same("mod(7,-2)", apply(Fn::mod, Number(7), Number(-2)), Number(1), 1);
    same("idiv(-7,2)", apply(Fn::idiv, Number(-7), Number(2)), Number(-4), 1);
    same("mod(-7,2)", apply(Fn::mod, Number(-7), Number(2)), Number(1), 1);
    same("mod(7/2, 1)", apply(Fn::mod, Q(7, 2), Number(1)), Q(1, 2), 1);
    same("mod(7,0) = 7 (Lean)", apply(Fn::mod, Number(7), Number(0)), Number(7), 0);
    same("idiv(7,0)", apply(Fn::idiv, Number(7), Number(0)), Number(0), 0);
    near("mod(-7.5, 2.0)", apply(Fn::mod, R(-7.5), R(2)), 0.5, 1);
    same("floor(-7/2)", apply(Fn::floor, Q(-7, 2)), Number(-4), 1);
    same("ceil(-7/2)", apply(Fn::ceil, Q(-7, 2)), Number(-3), 1);
    same("trunc(-7/2)", apply(Fn::trunc, Q(-7, 2)), Number(-3), 1);
    same("round(5/2)", apply(Fn::round, Q(5, 2)), Number(3), 1);
    same("round(-5/2)", apply(Fn::round, Q(-5, 2)), Number(-3), 1);
    same("round(-2.5)", apply(Fn::round, R(-2.5)), Number(-3), 1);
    same("floor(1e20)", apply(Fn::floor, R(1e20)), Number(BigInt::parse("100000000000000000000")), 1);
}

void test_edges_and_overflow() {
    same("exp(1000): saturated", apply(Fn::exp, R(1000)), R(1.7976931348623157e308), 0);
    same("-exp(1000)*2", apply(Fn::mul, R(-1e308), R(10)), R(-1.7976931348623157e308), 0);
    near("1/1e-300 is fine", apply(Fn::div, R(1), R(1e-300)), 1e300, 1);
    near("log(1e-300) is fine", apply(Fn::log, R(1e-300)), std::log(1e-300), 1);
    same("sqrt(-1e-17): snapped", apply(Fn::sqrt, R(-1e-17)), R(0), 1);
    same("sqrt(-1e-3)", apply(Fn::sqrt, R(-1e-3)), R(0), 0);
    near("asin(1+1e-15): snapped", apply(Fn::asin, R(1 + 1e-15)), PI / 2, 1);
    same("cot(0)", apply(Fn::cot, Number(0)), Number(0), 0);
    same("cot(pi)", apply(Fn::cot, pi_value()), R(0), 0);
    same("sec(pi/2)", apply(Fn::sec, apply(Fn::div, pi_value(), Number(2)).value), R(0), 0);
    near("tan(1) exact argument: no pole", apply(Fn::tan, Number(1)), std::tan(1.0), 1);
    same("atanh(1)", apply(Fn::atanh, Number(1)), Number(0), 0);
    same("logb(8,1)", apply(Fn::logb, Number(8), Number(1)), Number(0), 0);
    near("logb(8,2)", apply(Fn::logb, Number(8), Number(2)), 3.0, 1, 1e-15);
    near("logb(-8,2)", apply(Fn::logb, Number(-8), Number(2)), 3.0, 0, 1e-15);
    near("log of 10^400 (beyond double)", apply(Fn::log, Number(BigInt::pow(BigInt(10), 400))), 400 * std::log(10.0), 1);
    same("2^(10^9) too big to be exact: Real, saturated", apply(Fn::pow, Number(2), Number(1000000000)),
         R(1.7976931348623157e308), 0);
    MathConfig strict;
    strict.tolerance = 0;
    const Safe t = apply(Fn::tan, apply(Fn::div, pi_value(), Number(2)).value, strict);
    ++checks;
    if (t.admissible != 1 || t.value.to_double() < 1e15) {
        ++failures;
        std::cerr << "FAIL tan(pi/2) with tolerance 0 should be the huge finite double tan gives\n";
    }
}

void test_never_nan_or_inf() {
    const Number samples[] = {Number(0), Number(1), Number(-1), Number(2), Number(-2), Q(1, 2), Q(-1, 2), R(0.0),
                              R(1e-300), R(-1e-300), R(1e300), R(-1e300), R(1.5), R(-7.25), pi_value(),
                              Number(BigInt::pow(BigInt(10), 400))};
    int bad_values = 0;
    for (Fn f : all_fns())
        for (const Number& x : samples)
            for (const Number& y : samples) {
                const Safe s = fn_arity(f) == 1 ? apply(f, x) : apply(f, x, y);
                const double v = s.value.to_double();
                if (s.value.is_exact() ? false : !std::isfinite(v)) ++bad_values;
                if (s.admissible != 0 && s.admissible != 1) ++bad_values;
                if (s.admissible == 0 && s.reason.empty()) ++bad_values;
            }
    ++checks;
    if (bad_values) {
        ++failures;
        std::cerr << "FAIL " << bad_values << " results were NaN/inf or had no reason\n";
    }
}

void test_cmath_vectors(const char* path) {
    std::ifstream in(path);
    if (!in) {
        ++failures;
        std::cerr << "cannot open " << path << '\n';
        return;
    }
    const std::pair<const char*, Fn> names[] = {
        {"sqrt", Fn::sqrt}, {"log", Fn::log}, {"log10", Fn::log10}, {"asin", Fn::asin}, {"acos", Fn::acos},
        {"atan", Fn::atan}, {"asinh", Fn::asinh}, {"acosh", Fn::acosh}, {"atanh", Fn::atanh}, {"exp", Fn::exp},
        {"sin", Fn::sin}, {"cos", Fn::cos}, {"sinh", Fn::sinh}, {"cosh", Fn::cosh}};
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream is(line);
        std::string name;
        is >> name;
        Safe s;
        double expected = 0;
        int flag = 0;
        if (name == "pow") {
            double b, e;
            is >> b >> e >> expected >> flag;
            s = apply(Fn::pow, R(b), R(e));
        } else {
            double x;
            is >> x >> expected >> flag;
            Fn f{};
            for (auto& [n, ff] : names)
                if (name == n) f = ff;
            s = apply(f, R(x));
        }
        near(line.c_str(), s, expected, flag, 1e-12);
    }
}

}  // namespace

int main(int argc, char** argv) {
    test_requested_examples();
    test_exactness();
    test_division_and_rounding();
    test_edges_and_overflow();
    test_never_nan_or_inf();
    test_cmath_vectors(argc > 1 ? argv[1] : "tests/numeric/cmath_vectors.txt");
    std::cout << checks - failures << '/' << checks << " safe-math checks passed\n";
    return failures == 0 ? 0 : 1;
}
