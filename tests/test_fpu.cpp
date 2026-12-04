// formallogic -- SymFPU over our AIGs (src/spec/fpu.hpp), checked against the CPU's IEEE-754.
//
// Each operation is built once as a circuit (inputs: the packed operands; outputs: the packed
// result), then simulated on random and special operands; its bits must equal the CPU's, for
// binary32 and binary64 and every rounding mode the CPU has (the CPU's NaNs may differ in payload:
// a NaN must give a NaN).
// GNU GPL v3 or later (see COPYING).
#include "../src/spec/fpu.hpp"

#include <bit>
#include <cfenv>
#include <cmath>
#include <cstring>
#include <functional>
#include <iostream>
#include <limits>
#include <random>

using namespace spec;

static int failures = 0;
#define CHECK(c)                                                                         \
    do {                                                                                 \
        if (!(c)) {                                                                      \
            ++failures;                                                                  \
            if (failures < 20) std::cerr << __FILE__ << ":" << __LINE__ << ": CHECK failed: " #c "\n"; \
        }                                                                                \
    } while (0)

using T = fpu::traits;
using UF = symfpu::unpackedFloat<T>;

template <class F>
struct Bits;
template <>
struct Bits<float> {
    using U = std::uint32_t;
    static constexpr unsigned e = 8, s = 24;
};
template <>
struct Bits<double> {
    using U = std::uint64_t;
    static constexpr unsigned e = 11, s = 53;
};

/// a circuit of `arity` packed operands
template <class F>
struct Circuit {
    aig::Aig a;
    std::vector<aig::Word> in;
    aig::Word out;
    explicit Circuit(unsigned arity, const std::function<aig::Word(const T::fpt&, const std::vector<UF>&)>& build) {
        fpu::Scope scope(a);
        const T::fpt fmt(Bits<F>::e, Bits<F>::s);
        std::vector<UF> ops;
        for (unsigned i = 0; i < arity; ++i) {
            in.push_back(a.inputs_word(Bits<F>::e + Bits<F>::s));
            ops.push_back(symfpu::unpack<T>(fmt, T::ubv(in.back())));
        }
        out = build(fmt, ops);
    }
    typename Bits<F>::U run(const std::vector<F>& xs) const {
        std::unordered_map<aig::Lit, bool> given;
        for (std::size_t i = 0; i < xs.size(); ++i) {
            const auto u = std::bit_cast<typename Bits<F>::U>(xs[i]);
            for (std::size_t b = 0; b < in[i].size(); ++b) given[in[i][b]] = (u >> b) & 1;
        }
        const auto v = a.simulate(given);
        typename Bits<F>::U r = 0;
        for (std::size_t b = 0; b < out.size(); ++b)
            if (aig::Aig::value(v, out[b])) r |= typename Bits<F>::U{1} << b;
        return r;
    }
};

static T::rm mode(int m) {
    switch (m) {
        case FE_TONEAREST: return T::RNE();
        case FE_UPWARD: return T::RTP();
        case FE_DOWNWARD: return T::RTN();
        default: return T::RTZ();
    }
}

template <class F>
static std::vector<F> samples(std::mt19937_64& rng, std::size_t n) {
    using L = std::numeric_limits<F>;
    std::vector<F> xs = {F(0), -F(0), F(1), F(-1), F(0.1), F(3), L::min(), -L::min(), L::denorm_min(), -L::denorm_min(),
                         L::max(), -L::max(), L::infinity(), -L::infinity(), L::quiet_NaN(), L::epsilon(), F(1) + L::epsilon()};
    std::uniform_int_distribution<typename Bits<F>::U> any;
    std::uniform_real_distribution<F> small(-4, 4);
    while (xs.size() < n) {
        xs.push_back(std::bit_cast<F>(any(rng)));                     // any bit pattern
        xs.push_back(small(rng));                                     // ordinary values
        xs.push_back(std::ldexp(small(rng), -(Bits<F>::s + 120)));    // subnormals
    }
    return xs;
}

template <class F>
static bool same(F cpu, typename Bits<F>::U circuit) {
    const F c = std::bit_cast<F>(circuit);
    if (std::isnan(cpu)) return std::isnan(c);
    return std::bit_cast<typename Bits<F>::U>(cpu) == circuit;
}

template <class F>
static void check_format(const char* name) {
    std::mt19937_64 rng(20261204);
    const auto xs = samples<F>(rng, 60);
    std::size_t checked = 0;
    for (int m : {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO}) {
        auto binary = [&](auto build, auto cpu) {
            Circuit<F> c(2, [&](const T::fpt& f, const std::vector<UF>& o) { return symfpu::pack<T>(f, build(f, mode(m), o[0], o[1])).w; });
            std::fesetround(m);
            for (F x : xs)
                for (std::size_t j = 0; j < xs.size(); j += 3) {
                    const F y = xs[j];
                    volatile F vx = x, vy = y;
                    const F r = cpu(vx, vy);
                    const bool ok = same<F>(r, c.run({x, y}));
                    CHECK(ok);
                    if (!ok && failures < 5) std::cerr << "  " << name << " " << x << ", " << y << " (mode " << m << ")\n";
                    ++checked;
                }
            std::fesetround(FE_TONEAREST);
        };
        binary([](const T::fpt& f, const T::rm& r, const UF& a, const UF& b) { return symfpu::add<T>(f, r, a, b, T::prop(true)); },
               [](F a, F b) { return a + b; });
        binary([](const T::fpt& f, const T::rm& r, const UF& a, const UF& b) { return symfpu::add<T>(f, r, a, b, T::prop(false)); },
               [](F a, F b) { return a - b; });
        binary([](const T::fpt& f, const T::rm& r, const UF& a, const UF& b) { return symfpu::multiply<T>(f, r, a, b); },
               [](F a, F b) { return a * b; });
        binary([](const T::fpt& f, const T::rm& r, const UF& a, const UF& b) { return symfpu::divide<T>(f, r, a, b); },
               [](F a, F b) { return a / b; });
        {
            Circuit<F> c(1, [&](const T::fpt& f, const std::vector<UF>& o) { return symfpu::pack<T>(f, symfpu::sqrt<T>(f, mode(m), o[0])).w; });
            std::fesetround(m);
            for (F x : xs) {
                volatile F vx = x;
                CHECK(same<F>(std::sqrt(vx), c.run({x})));
                ++checked;
            }
            std::fesetround(FE_TONEAREST);
        }
        {
            Circuit<F> c(3, [&](const T::fpt& f, const std::vector<UF>& o) { return symfpu::pack<T>(f, symfpu::fma<T>(f, mode(m), o[0], o[1], o[2])).w; });
            std::fesetround(m);
            for (std::size_t i = 0; i < xs.size(); i += 2)
                for (std::size_t j = 1; j < xs.size(); j += 5)
                    for (std::size_t k = 0; k < xs.size(); k += 7) {
                        volatile F a = xs[i], b = xs[j], d = xs[k];
                        CHECK(same<F>(std::fma(a, b, d), c.run({xs[i], xs[j], xs[k]})));
                        ++checked;
                    }
            std::fesetround(FE_TONEAREST);
        }
    }
    // comparisons
    Circuit<F> lt(2, [](const T::fpt& f, const std::vector<UF>& o) { return aig::Word{symfpu::lessThan<T>(f, o[0], o[1]).l}; });
    Circuit<F> le(2, [](const T::fpt& f, const std::vector<UF>& o) { return aig::Word{symfpu::lessThanOrEqual<T>(f, o[0], o[1]).l}; });
    Circuit<F> eq(2, [](const T::fpt& f, const std::vector<UF>& o) { return aig::Word{symfpu::smtlibEqual<T>(f, o[0], o[1]).l}; });
    for (F x : xs)
        for (F y : xs) {
            CHECK((lt.run({x, y}) != 0) == (x < y));
            CHECK((le.run({x, y}) != 0) == (x <= y));
            // SMT-LIB's = is identity: NaN = NaN, and +0 ≠ -0
            const bool id = (std::isnan(x) && std::isnan(y)) ||
                            (!std::isnan(x) && std::bit_cast<typename Bits<F>::U>(x) == std::bit_cast<typename Bits<F>::U>(y));
            CHECK((eq.run({x, y}) != 0) == id);
            checked += 3;
        }
    std::cout << "  " << name << ": " << checked << " operations, bit for bit as the CPU\n";
}

/// SymFPU's unpacking, as an exact fixed-point value, against the CPU's double as a rational
template <class F>
static void check_exact(fpu::Format f, const char* name) {
    aig::Aig a;
    const aig::Word in = a.inputs_word(f.packed());
    const auto ex = fpu::exact(a, in, f);
    std::mt19937_64 rng(7);
    std::size_t checked = 0;
    const mdf::BigInt scale = mdf::BigInt::pow(mdf::BigInt(2), f.scale());
    for (F x : samples<F>(rng, 3000)) {
        std::unordered_map<aig::Lit, bool> given;
        const auto u = std::bit_cast<typename Bits<F>::U>(x);
        for (std::size_t b = 0; b < in.size(); ++b) given[in[b]] = (u >> b) & 1;
        const auto v = a.simulate(given);
        CHECK(aig::Aig::value(v, ex.finite) == std::isfinite(x));
        if (!std::isfinite(x)) continue;
        const auto q = mdf::Rational::from_double(static_cast<double>(x));
        const mdf::BigInt expect = q->num() * mdf::BigInt::divmod_trunc(scale, q->den()).first;
        // the circuit's word, as a signed integer
        mdf::BigInt got(0), p(1);
        for (std::size_t b = 0; b + 1 < ex.value.size(); ++b, p = p * mdf::BigInt(2))
            if (aig::Aig::value(v, ex.value[b])) got = got + p;
        if (aig::Aig::value(v, ex.value.back())) got = got - p;
        CHECK(got == expect);
        ++checked;
    }
    std::cout << "  " << name << ": " << checked << " finite values unpacked to their exact value\n";
}

int main() {
    check_exact<float>(fpu::binary32, "binary32");
    check_exact<double>(fpu::binary64, "binary64");
    check_format<float>("binary32");
    check_format<double>("binary64");
    if (failures) {
        std::cout << failures << " fpu test(s) failed\n";
        return 1;
    }
    std::cout << "fpu tests passed\n";
}
