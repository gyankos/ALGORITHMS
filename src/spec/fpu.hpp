// formallogic -- SymFPU (Brain, Schanda, Sun, CAV 2019) over our And-Inverter Graphs.
//
// SymFPU writes IEEE-754 once, as templates over a "traits" class: propositions, bit-vectors
// (signed and unsigned) and rounding modes.  These traits make its propositions AIG literals and its
// bit-vectors words of them, so unpacking, classifying, adding, multiplying, dividing, square roots
// and fused multiply-adds of binary32 and binary64 become circuits, bit for bit as the standard
// says (SymFPU's encodings are verified against the SMT-LIB theory and a reference implementation).
// The circuit is built in the Aig `fpu::current`, set by a Scope.
// GNU GPL v3 or later (see COPYING); SymFPU is GPL v3 / BSD (see submodules/symfpu/LICENSE).
#pragma once

#include <cassert>
#include <cstdint>

#include "spec/aig.hpp"

#include "symfpu/baseTypes/shared.h"
#include "symfpu/core/ite.h"

namespace spec::fpu {

inline thread_local aig::Aig* current = nullptr;

/// Builds SymFPU's circuits in `a` while it lives.
struct Scope {
    aig::Aig* saved;
    explicit Scope(aig::Aig& a) : saved(current) { current = &a; }
    ~Scope() { current = saved; }
    Scope(const Scope&) = delete;
    Scope& operator=(const Scope&) = delete;
};

inline aig::Aig& A() {
    assert(current);
    return *current;
}

using bwt = symfpu::shared::bitWidthType;

class prop {
public:
    aig::Lit l;
    prop(bool b) : l(b ? aig::Aig::T : aig::Aig::F) {}  // NOLINT: SymFPU converts bools implicitly
    explicit prop(aig::Lit x, int) : l(x) {}
    prop operator!() const { return prop(aig::Aig::neg(l), 0); }
    prop operator&&(const prop& o) const { return prop(A().AND(l, o.l), 0); }
    prop operator||(const prop& o) const { return prop(A().OR(l, o.l), 0); }
    prop operator==(const prop& o) const { return prop(A().XNOR(l, o.l), 0); }
    prop operator^(const prop& o) const { return prop(A().XOR(l, o.l), 0); }
};

/// A rounding mode: one of five constants, as a 3-bit word.
class rm {
public:
    aig::Word w;
    explicit rm(unsigned v) : w(aig::Aig::constant_u(v, 3)) {}
    explicit rm(aig::Word x) : w(std::move(x)) {}
    prop valid() const { return prop(A().ult_const(w, 5), 0); }
    prop operator==(const rm& o) const { return prop(A().equal(w, o.w), 0); }
};

template <bool isSigned>
class bv {
public:
    aig::Word w;
    bv(bwt width, unsigned long long v) : w(aig::Aig::constant_u(v, static_cast<unsigned>(width))) {}
    explicit bv(aig::Word x) : w(std::move(x)) {}
    explicit bv(const prop& p) : w{p.l} {}
    bwt getWidth() const { return w.size(); }

    static bv one(const bwt& n) { return bv(n, 1); }
    static bv zero(const bwt& n) { return bv(n, 0); }
    static bv allOnes(const bwt& n) { return bv(aig::Word(n, aig::Aig::T)); }
    prop isAllOnes() const { return prop(A().AND(aig::Word(w)), 0); }
    prop isAllZeros() const { return prop(A().is_zero(w), 0); }
    static bv maxValue(const bwt& n) {
        aig::Word x(n, aig::Aig::T);
        if (isSigned) x.back() = aig::Aig::F;
        return bv(x);
    }
    static bv minValue(const bwt& n) {
        aig::Word x(n, aig::Aig::F);
        if (isSigned) x.back() = aig::Aig::T;
        return bv(x);
    }

    bv operator<<(const bv& o) const { return bv(A().shift(w, o.w, true, false)); }
    bv operator>>(const bv& o) const { return bv(A().shift(w, o.w, false, isSigned)); }
    bv operator|(const bv& o) const {
        aig::Word r(w.size());
        for (std::size_t i = 0; i < w.size(); ++i) r[i] = A().OR(w[i], o.w[i]);
        return bv(r);
    }
    bv operator&(const bv& o) const {
        aig::Word r(w.size());
        for (std::size_t i = 0; i < w.size(); ++i) r[i] = A().AND(w[i], o.w[i]);
        return bv(r);
    }
    bv operator+(const bv& o) const { return bv(A().add(w, o.w)); }
    bv operator-(const bv& o) const { return bv(A().sub(w, o.w)); }
    bv operator*(const bv& o) const { return bv(A().mul(w, o.w)); }
    bv operator/(const bv& o) const { return bv(divrem(o).first); }
    bv operator%(const bv& o) const { return bv(divrem(o).second); }
    /// truncating, as C++ (signed: on the magnitudes, the quotient's sign from both, the remainder's from this)
    std::pair<aig::Word, aig::Word> divrem(const bv& o) const {
        if (!isSigned) return A().udivrem(w, o.w);
        auto& a = A();
        const aig::Lit sa = w.back(), sb = o.w.back();
        const aig::Word ma = a.ITE(sa, a.negw(w), w), mb = a.ITE(sb, a.negw(o.w), o.w);
        auto [q, r] = a.udivrem(ma, mb);
        return {a.ITE(a.XOR(sa, sb), a.negw(q), q), a.ITE(sa, a.negw(r), r)};
    }
    bv operator-() const { return bv(A().negw(w)); }
    bv operator~() const { return bv(A().NOT(w)); }
    bv increment() const { return *this + one(getWidth()); }
    bv decrement() const { return *this - one(getWidth()); }
    bv signExtendRightShift(const bv& o) const { return bv(A().shift(w, o.w, false, true)); }

    bv modularLeftShift(const bv& o) const { return *this << o; }
    bv modularRightShift(const bv& o) const { return *this >> o; }
    bv modularIncrement() const { return increment(); }
    bv modularDecrement() const { return decrement(); }
    bv modularAdd(const bv& o) const { return *this + o; }
    bv modularSubtract(const bv& o) const { return *this - o; }
    bv modularNegate() const { return -*this; }

    prop operator==(const bv& o) const { return prop(A().equal(w, o.w), 0); }
    prop operator<(const bv& o) const { return prop(isSigned ? A().slt(w, o.w) : A().ult(w, o.w), 0); }
    prop operator>(const bv& o) const { return o < *this; }
    prop operator<=(const bv& o) const { return !(o < *this); }
    prop operator>=(const bv& o) const { return !(*this < o); }

    bv<true> toSigned() const { return bv<true>(w); }
    bv<false> toUnsigned() const { return bv<false>(w); }

    bv extend(bwt n) const {
        return bv(isSigned ? aig::Aig::sext(w, static_cast<unsigned>(w.size() + n)) : aig::Aig::zext(w, static_cast<unsigned>(w.size() + n)));
    }
    bv contract(bwt n) const { return bv(aig::Word(w.begin(), w.end() - static_cast<long>(n))); }
    bv resize(bwt n) const { return n > getWidth() ? extend(n - getWidth()) : n < getWidth() ? contract(getWidth() - n) : *this; }
    bv matchWidth(const bv& o) const {
        assert(getWidth() <= o.getWidth());
        return extend(o.getWidth() - getWidth());
    }
    /// this, then o below it (o the least significant part)
    bv append(const bv& o) const {
        aig::Word r = o.w;
        r.insert(r.end(), w.begin(), w.end());
        return bv(r);
    }
    bv extract(bwt upper, bwt lower) const {
        assert(upper >= lower && upper < getWidth());
        return bv(aig::Word(w.begin() + static_cast<long>(lower), w.begin() + static_cast<long>(upper) + 1));
    }
};

struct traits {
    using bwt = fpu::bwt;
    using rm = fpu::rm;
    using fpt = symfpu::shared::floatingPointTypeInfo;
    using prop = fpu::prop;
    using sbv = bv<true>;
    using ubv = bv<false>;
    // the encoding of SMT-LIB's rounding modes, as SymFPU's executable back-end numbers them
    static rm RNE() { return rm(0); }
    static rm RNA() { return rm(1); }
    static rm RTP() { return rm(2); }
    static rm RTN() { return rm(3); }
    static rm RTZ() { return rm(4); }
    static void precondition(const bool b) { assert(b); }
    static void postcondition(const bool b) { assert(b); }
    static void invariant(const bool b) { assert(b); }
    static void precondition(const prop&) {}
    static void postcondition(const prop&) {}
    static void invariant(const prop&) {}
};

}  // namespace spec::fpu

namespace symfpu {

template <>
struct ite<spec::fpu::prop, spec::fpu::prop> {
    static const spec::fpu::prop iteOp(const spec::fpu::prop& c, const spec::fpu::prop& l, const spec::fpu::prop& r) {
        return spec::fpu::prop(spec::fpu::A().ITE(c.l, l.l, r.l), 0);
    }
};
template <>
struct ite<spec::fpu::prop, spec::fpu::rm> {
    static const spec::fpu::rm iteOp(const spec::fpu::prop& c, const spec::fpu::rm& l, const spec::fpu::rm& r) {
        return spec::fpu::rm(spec::fpu::A().ITE(c.l, l.w, r.w));
    }
};
template <class T>
struct ite<bool, T> {
    static const T iteOp(bool c, const T& l, const T& r) { return c ? l : r; }
};
template <bool s>
struct ite<spec::fpu::prop, spec::fpu::bv<s>> {
    static const spec::fpu::bv<s> iteOp(const spec::fpu::prop& c, const spec::fpu::bv<s>& l, const spec::fpu::bv<s>& r) {
        assert(l.getWidth() == r.getWidth());
        return spec::fpu::bv<s>(spec::fpu::A().ITE(c.l, l.w, r.w));
    }
};

}  // namespace symfpu

#include "symfpu/core/add.h"
#include "symfpu/core/classify.h"
#include "symfpu/core/compare.h"
#include "symfpu/core/convert.h"
#include "symfpu/core/divide.h"
#include "symfpu/core/fma.h"
#include "symfpu/core/multiply.h"
#include "symfpu/core/packing.h"
#include "symfpu/core/sign.h"
#include "symfpu/core/sqrt.h"
#include "symfpu/core/unpackedFloat.h"

namespace spec::fpu {

/// The format of a binary interchange format (exponent bits, significand bits with the hidden one).
struct Format {
    unsigned e, s;
    unsigned packed() const { return e + s; }
    /// every finite value times 2^scale() is an integer: the least subnormal is 2^-(bias - 1 + s - 1)
    unsigned scale() const { return (1U << (e - 1)) - 2 + 2 * (s - 1); }
    /// the width of a finite value times 2^scale(), signed
    unsigned exact_width() const { return s + ((1U << (e - 1)) - 1) + (1U << (e - 1)) - 2 + (s - 1) + 2; }
};
inline constexpr Format binary32{8, 24}, binary64{11, 53};

/// A packed float, unpacked by SymFPU: whether it is finite, and its exact value times 2^scale(),
/// as a signed word of exact_width() bits (0 when not finite).
struct Exact {
    aig::Lit finite;
    aig::Word value;
};
inline Exact exact(aig::Aig& a, const aig::Word& packed, Format f) {
    Scope scope(a);
    const traits::fpt fmt(f.e, f.s);
    const auto uf = symfpu::unpack<traits>(fmt, traits::ubv(packed));
    const aig::Lit special = a.OR(uf.getNaN().l, uf.getInf().l);
    // value = significand · 2^(exponent - (s - 1)), so value · 2^scale = significand << (exponent + offset)
    const unsigned offset = (1U << (f.e - 1)) - 2 + (f.s - 1);
    const auto& exp = uf.getExponent().w;
    const unsigned ew = static_cast<unsigned>(exp.size()) + 2;
    aig::Word amount = a.add(aig::Aig::sext(exp, ew), aig::Aig::constant(static_cast<long long>(offset), ew));
    amount.pop_back();  // non-negative for every finite non-zero value
    const unsigned w = f.exact_width();
    aig::Word mag = a.shift(aig::Aig::zext(uf.getSignificand().w, w), amount, true, false);
    aig::Word v = a.ITE(uf.getSign().l, a.negw(mag), mag);
    const aig::Lit zero = a.OR(uf.getZero().l, special);
    for (auto& x : v) x = a.AND(aig::Aig::neg(zero), x);
    return {aig::Aig::neg(special), v};
}

}  // namespace spec::fpu
