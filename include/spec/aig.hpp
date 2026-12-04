// formallogic -- And-Inverter Graphs: the circuits of the bit-precise decision (spec/bitprecise.hpp).
//
// Literals as in AIGER: 0 false, 1 true, 2v the variable v, 2v + 1 its negation.  Gates are hashed
// structurally (the same AND of the same literals is one gate) and simplified on constants.  Words
// are vectors of literals, least significant bit first, in two's complement where signed.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstdint>
#include <stdexcept>
#include <unordered_map>
#include <vector>

#include "mdf/numeric.hpp"

namespace spec::aig {

using Lit = unsigned;
using Word = std::vector<Lit>;

struct Aig {
    unsigned maxvar = 0;
    std::vector<Lit> inputs;
    struct Latch {
        Lit lit, next, reset;  // reset: 0, 1, or lit itself (uninitialised)
    };
    std::vector<Latch> latches;
    struct And {
        Lit lhs, a, b;
    };
    std::vector<And> ands;                         // in topological order
    std::vector<int> and_of{-1};                   // variable ↦ index in ands, or -1
    std::unordered_map<unsigned long long, Lit> hash;
    std::vector<Lit> constraints;
    Lit bad = 0;

    static constexpr Lit F = 0, T = 1;
    static Lit neg(Lit a) { return a ^ 1U; }
    static Lit lit(bool b) { return b ? T : F; }

    Lit fresh() {
        and_of.resize(++maxvar + 1, -1);
        return 2 * maxvar;
    }
    Lit input() {
        const Lit l = fresh();
        inputs.push_back(l);
        return l;
    }
    Lit latch() {
        const Lit l = fresh();
        latches.push_back({l, F, l});
        return l;
    }
    Lit AND(Lit a, Lit b) {
        if (a == F || b == F || a == neg(b)) return F;
        if (a == T) return b;
        if (b == T || a == b) return a;
        if (a > b) std::swap(a, b);
        const unsigned long long k = (static_cast<unsigned long long>(a) << 32) | b;
        if (auto it = hash.find(k); it != hash.end()) return it->second;
        const Lit o = fresh();
        and_of[o >> 1] = static_cast<int>(ands.size());
        ands.push_back({o, a, b});
        return hash[k] = o;
    }
    Lit OR(Lit a, Lit b) { return neg(AND(neg(a), neg(b))); }
    Lit XOR(Lit a, Lit b) { return OR(AND(a, neg(b)), AND(neg(a), b)); }
    Lit XNOR(Lit a, Lit b) { return neg(XOR(a, b)); }
    Lit ITE(Lit c, Lit t, Lit e) {
        if (t == e) return t;
        return OR(AND(c, t), AND(neg(c), e));
    }
    Lit OR(const std::vector<Lit>& xs) {
        Lit o = F;
        for (Lit x : xs) o = OR(o, x);
        return o;
    }
    Lit AND(const std::vector<Lit>& xs) {
        Lit o = T;
        for (Lit x : xs) o = AND(o, x);
        return o;
    }

    // ---------------------------------------------------------------- words
    Word inputs_word(unsigned w) {
        Word b(w);
        for (auto& l : b) l = input();
        return b;
    }
    Word latches_word(unsigned w) {
        Word b(w);
        for (auto& l : b) l = latch();
        return b;
    }
    static Word constant(long long v, unsigned w) {
        Word b(w);
        for (unsigned i = 0; i < w; ++i) b[i] = (i < 63 ? ((v >> i) & 1) : (v < 0)) ? T : F;
        return b;
    }
    static Word constant_u(unsigned long long v, unsigned w) {
        Word b(w);
        for (unsigned i = 0; i < w; ++i) b[i] = i < 64 && ((v >> i) & 1) ? T : F;
        return b;
    }
    /// any integer, in w bits of two's complement (it must fit)
    static Word constant(const mdf::BigInt& v, unsigned w) {
        mdf::BigInt m = v.is_negative() ? mdf::BigInt::pow(mdf::BigInt(2), w) + v : v;
        Word b(w, F);
        const mdf::BigInt chunk(1LL << 30);
        for (unsigned i = 0; i < w && !m.is_zero(); i += 30) {
            auto [q, r] = mdf::BigInt::divmod_trunc(m, chunk);
            const long long bits = *r.to_ll();
            for (unsigned j = 0; j < 30 && i + j < w; ++j) b[i + j] = ((bits >> j) & 1) ? T : F;
            m = q;
        }
        if (!m.is_zero()) throw std::overflow_error("a constant wider than its word");
        return b;
    }
    static Word sext(const Word& a, unsigned w) {
        Word b = a;
        while (b.size() < w) b.push_back(a.back());
        return b;
    }
    static Word zext(const Word& a, unsigned w) {
        Word b = a;
        while (b.size() < w) b.push_back(F);
        return b;
    }
    Word NOT(const Word& a) {
        Word r(a.size());
        for (std::size_t i = 0; i < a.size(); ++i) r[i] = neg(a[i]);
        return r;
    }
    Word add(const Word& a, const Word& b, Lit carry = F) {
        Word r(a.size());
        Lit c = carry;
        for (std::size_t i = 0; i < a.size(); ++i) {
            const Lit x = XOR(a[i], b[i]);
            r[i] = XOR(x, c);
            c = OR(AND(a[i], b[i]), AND(x, c));
        }
        return r;
    }
    Word sub(const Word& a, const Word& b) { return add(a, NOT(b), T); }
    Word negw(const Word& a) { return add(NOT(a), constant(0, static_cast<unsigned>(a.size())), T); }
    static Word shl(const Word& a, unsigned k) {
        Word r(a.size(), F);
        for (std::size_t i = k; i < a.size(); ++i) r[i] = a[i - k];
        return r;
    }
    /// a shifted left (right: logically, or arithmetically) by a variable amount; amounts of the
    /// word's width or more give 0 (or the sign)
    Word shift(const Word& a, const Word& amount, bool left, bool arithmetic) {
        Word r = a;
        const Lit fill = arithmetic ? a.back() : F;
        Lit beyond = F;
        for (std::size_t s = 0; s < amount.size(); ++s) {
            const std::size_t k = s < 63 ? (std::size_t{1} << s) : ~std::size_t{0};
            if (k >= a.size()) {
                beyond = OR(beyond, amount[s]);
                continue;
            }
            Word t(a.size());
            for (std::size_t i = 0; i < a.size(); ++i) {
                const Lit moved = left ? (i >= k ? r[i - k] : F) : (i + k < a.size() ? r[i + k] : fill);
                t[i] = ITE(amount[s], moved, r[i]);
            }
            r = std::move(t);
        }
        for (auto& x : r) x = ITE(beyond, fill, x);
        return r;
    }
    Word mul(const Word& a, const Word& b) {
        Word r = constant(0, static_cast<unsigned>(a.size()));
        for (std::size_t k = 0; k < b.size(); ++k) {
            Word p(a.size(), F);
            for (std::size_t i = k; i < a.size(); ++i) p[i] = AND(a[i - k], b[k]);
            r = add(r, p);
        }
        return r;
    }
    /// unsigned division and remainder, restoring; by zero: all ones and a, as SMT-LIB says
    std::pair<Word, Word> udivrem(const Word& a, const Word& b) {
        const unsigned n = static_cast<unsigned>(a.size());
        Word r = constant(0, n + 1), q(n, F);
        const Word d = zext(b, n + 1);
        for (unsigned i = n; i-- > 0;) {
            r = shl(r, 1);
            r[0] = a[i];
            const Lit ge = neg(ult(r, d));
            r = ITE(ge, sub(r, d), r);
            q[i] = ge;
        }
        r.pop_back();
        return {q, r};
    }
    Word mul_const(const Word& a, long long c) {
        const bool negative = c < 0;
        unsigned long long m = negative ? 0ULL - static_cast<unsigned long long>(c) : static_cast<unsigned long long>(c);
        Word r = constant(0, static_cast<unsigned>(a.size()));
        for (unsigned k = 0; m; ++k, m >>= 1)
            if (m & 1) r = add(r, shl(a, k));
        return negative ? negw(r) : r;
    }
    Word ITE(Lit c, const Word& t, const Word& e) {
        Word r(t.size());
        for (std::size_t i = 0; i < t.size(); ++i) r[i] = ITE(c, t[i], e[i]);
        return r;
    }
    Lit is_zero(const Word& a) { return neg(OR(std::vector<Lit>(a.begin(), a.end()))); }
    Lit equal(const Word& a, const Word& b) {
        std::vector<Lit> d;
        for (std::size_t i = 0; i < a.size(); ++i) d.push_back(XOR(a[i], b[i]));
        return neg(OR(d));
    }
    /// a < b, unsigned (from the least significant bit up)
    Lit ult(const Word& a, const Word& b) {
        Lit lt = F;
        for (std::size_t i = 0; i < a.size(); ++i) lt = ITE(XOR(a[i], b[i]), b[i], lt);
        return lt;
    }
    /// a < b, signed: the sign bits swap roles
    Lit slt(const Word& a, const Word& b) {
        Word x = a, y = b;
        x.back() = neg(x.back());
        y.back() = neg(y.back());
        return ult(x, y);
    }
    /// a ≤ 0 (strict: a < 0), signed
    Lit le0(const Word& a, bool strict) {
        if (strict) return a.back();
        return OR(a.back(), is_zero(a));
    }
    /// lo ≤ a ≤ hi, signed, compared in a wider word so the subtraction cannot overflow
    Lit within(const Word& a, long long lo, long long hi, unsigned w) {
        const Word x = sext(a, w + 2);
        return AND(le0(sub(constant(lo, w + 2), x), false), le0(sub(x, constant(hi, w + 2)), false));
    }
    /// a < c, unsigned
    Lit ult_const(const Word& a, unsigned long long c) {
        if (a.size() < 64 && (c >> a.size())) return T;
        return ult(a, constant_u(c, static_cast<unsigned>(a.size())));
    }
    Lit eq_const(const Word& a, unsigned long long c) { return equal(a, constant_u(c, static_cast<unsigned>(a.size()))); }

    // ---------------------------------------------------------------- evaluation
    /// The values of the gates (a combinational circuit: latches and inputs given).
    std::vector<char> simulate(const std::unordered_map<Lit, bool>& given) const {
        std::vector<char> v(maxvar + 1, 0);
        for (const auto& [l, b] : given) v[l >> 1] = b;
        for (const auto& g : ands) v[g.lhs >> 1] = value(v, g.a) && value(v, g.b);
        return v;
    }
    static bool value(const std::vector<char>& v, Lit l) { return l == F ? false : l == T ? true : (v[l >> 1] != 0) != (l & 1U); }
};

}  // namespace spec::aig
