// formallogic -- bit-precise decision (spec/bitprecise.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/bitprecise.hpp"

#include <cadical.hpp>

#include <algorithm>
#include <chrono>
#include <limits>
#include <atomic>
#include <memory>
#include <mutex>
#include <optional>
#include <stdexcept>
#include <thread>

namespace spec::bitprecise {

namespace {

using Lit = int;
using Bits = std::vector<Lit>;  // least significant first, two's complement

/// A CNF builder over a CaDiCaL solver (Tseitin gates).
struct Cnf {
    CaDiCaL::Solver s;
    int vars = 1;
    Lit T;  // the constant true
    /// variant > 0: a portfolio member (another seed and initial phase), set before any clause
    explicit Cnf(int variant = 0) {
        if (variant > 0) {
            s.set("seed", variant);
            s.set("phase", variant % 2);
        }
        T = fresh();
        s.add(T);
        s.add(0);
    }
    Lit fresh() { return ++vars; }
    void clause(std::initializer_list<Lit> c) {
        for (Lit l : c) s.add(l);
        s.add(0);
    }
    void clause(const std::vector<Lit>& c) {
        for (Lit l : c) s.add(l);
        s.add(0);
    }
    Lit AND(Lit a, Lit b) {
        if (a == -T || b == -T) return -T;
        if (a == T) return b;
        if (b == T) return a;
        Lit o = fresh();
        clause({-o, a});
        clause({-o, b});
        clause({o, -a, -b});
        return o;
    }
    Lit OR(Lit a, Lit b) { return -AND(-a, -b); }
    Lit XOR(Lit a, Lit b) {
        if (a == T) return -b;
        if (a == -T) return b;
        if (b == T) return -a;
        if (b == -T) return a;
        Lit o = fresh();
        clause({-o, a, b});
        clause({-o, -a, -b});
        clause({o, -a, b});
        clause({o, a, -b});
        return o;
    }
    Lit OR(const std::vector<Lit>& xs) {
        if (xs.empty()) return -T;
        Lit o = fresh();
        std::vector<Lit> big{-o};
        for (Lit x : xs) {
            clause({o, -x});
            big.push_back(x);
        }
        clause(big);
        return o;
    }
    void at_most_one(const std::vector<Lit>& xs) {  // the sequential counter (Sinz)
        if (xs.size() <= 1) return;
        std::vector<Lit> s_(xs.size());
        for (std::size_t i = 0; i < xs.size(); ++i) s_[i] = fresh();
        for (std::size_t i = 0; i < xs.size(); ++i) {
            clause({-xs[i], s_[i]});
            if (i > 0) {
                clause({-s_[i - 1], s_[i]});
                clause({-xs[i], -s_[i - 1]});
            }
        }
    }
    void exactly_one(const std::vector<Lit>& xs) {
        clause(xs);
        at_most_one(xs);
    }

    // ---- bit-vectors
    Bits constant(long long v, unsigned w) {
        Bits b(w);
        for (unsigned i = 0; i < w; ++i) b[i] = (i < 63 ? ((v >> i) & 1) : (v < 0)) ? T : -T;
        return b;
    }
    Bits word(unsigned w) {
        Bits b(w);
        for (auto& l : b) l = fresh();
        return b;
    }
    static Bits sext(const Bits& a, unsigned w) {
        Bits b = a;
        while (b.size() < w) b.push_back(a.back());
        return b;
    }
    Bits add(const Bits& a, const Bits& b) {
        Bits r(a.size());
        Lit c = -T;
        for (std::size_t i = 0; i < a.size(); ++i) {
            Lit x = XOR(a[i], b[i]);
            r[i] = XOR(x, c);
            c = OR(AND(a[i], b[i]), AND(x, c));
        }
        return r;
    }
    Bits neg(const Bits& a) {
        Bits n(a.size());
        for (std::size_t i = 0; i < a.size(); ++i) n[i] = -a[i];
        return add(n, constant(1, static_cast<unsigned>(a.size())));
    }
    Bits shl(const Bits& a, unsigned k) {
        Bits r(a.size(), -T);
        for (std::size_t i = k; i < a.size(); ++i) r[i] = a[i - k];
        return r;
    }
    Bits mul_const(const Bits& a, long long c) {
        const bool negative = c < 0;
        unsigned long long m = negative ? 0ULL - static_cast<unsigned long long>(c) : static_cast<unsigned long long>(c);
        Bits r = constant(0, static_cast<unsigned>(a.size()));
        for (unsigned k = 0; m; ++k, m >>= 1)
            if (m & 1) r = add(r, shl(a, k));
        return negative ? neg(r) : r;
    }
    /// a ≤ 0 (strict: a < 0)
    Lit le0(const Bits& a, bool strict) {
        const Lit sign = a.back();
        if (strict) return sign;
        std::vector<Lit> any(a.begin(), a.end());
        return OR(sign, -OR(any));  // negative, or zero
    }
    Lit equal(const Bits& a, const Bits& b) {
        std::vector<Lit> diff;
        for (std::size_t i = 0; i < a.size(); ++i) diff.push_back(XOR(a[i], b[i]));
        return -OR(diff);
    }
    /// lo ≤ a ≤ hi, signed (a, lo, hi of one width)
    void within(const Bits& a, long long lo, long long hi, unsigned w) {
        // compare in a wider word so the subtraction cannot overflow
        const Bits x = sext(a, w + 2);
        clause({le0(add(constant(lo, w + 2), neg(x)), false)});
        clause({le0(add(x, neg(constant(hi, w + 2))), false)});
    }
};

/// A linear constraint Σ c·x + k ≤ 0 (or < 0) with integer coefficients.
struct IntConstraint {
    std::vector<std::pair<std::string, long long>> terms;
    long long k = 0;
    bool strict = false;
};

std::optional<IntConstraint> integral(const poly::Constraint& c) {
    // scale by the least common multiple of the denominators
    mdf::BigInt l(1);
    auto lcm = [](const mdf::BigInt& a, const mdf::BigInt& b) {
        const mdf::BigInt g = mdf::BigInt::gcd(a, b);
        return mdf::BigInt::divmod_trunc((a * b).abs(), g).first;
    };
    for (const auto& [x, q] : c.e.coef) l = lcm(l, q.den());
    l = lcm(l, c.e.constant.den());
    IntConstraint out;
    out.strict = c.strict;
    for (const auto& [x, q] : c.e.coef) {
        const mdf::BigInt v = q.num() * mdf::BigInt::divmod_trunc(l, q.den()).first;
        auto ll = v.to_ll();
        if (!ll || *ll > (1LL << 61) || *ll < -(1LL << 61)) return std::nullopt;
        out.terms.emplace_back(x, *ll);
    }
    const mdf::BigInt k = c.e.constant.num() * mdf::BigInt::divmod_trunc(l, c.e.constant.den()).first;
    auto kk = k.to_ll();
    if (!kk || *kk > (1LL << 61) || *kk < -(1LL << 61)) return std::nullopt;
    out.k = *kk;
    return out;
}

struct Problem {
    const declare::Graph& g;
    const Options& o;
    std::vector<std::string> vars;  // the data
    std::map<std::string, std::pair<long long, long long>> bounds;
    std::vector<std::vector<IntConstraint>> cells;  // per letter
    std::vector<std::tuple<std::size_t, std::size_t, std::size_t>> edges;  // (from, letter, to)
    unsigned wide = 0;  // the word the constraints are evaluated in
};

/// One unrolling: the configurations at steps 0..k and the edges between them.
struct Unrolling {
    Cnf c;
    const Problem& p;
    std::vector<std::vector<Lit>> state;               // [t][q]
    std::vector<std::vector<Lit>> edge;                // [t][e]
    std::vector<std::map<std::string, Bits>> value;    // [t][x]
    bool from_initial;

    Unrolling(const Problem& pr, bool initial, int variant = 0) : c(variant), p(pr), from_initial(initial) { frame0(); }

    void configuration() {
        std::vector<Lit> qs;
        for (std::size_t q = 0; q < p.g.states.size(); ++q) qs.push_back(c.fresh());
        c.exactly_one(qs);
        state.push_back(qs);
        std::map<std::string, Bits> vs;
        for (const auto& x : p.vars) {
            Bits b = c.word(p.o.bits);
            const auto [lo, hi] = p.bounds.at(x);
            c.within(b, lo, hi, p.o.bits);
            vs[x] = b;
        }
        value.push_back(std::move(vs));
    }
    void frame0() {
        configuration();
        if (from_initial) c.clause({state[0][p.g.initial]});
    }
    /// one more step: from configuration t = size-1 to a new one
    void step() {
        const std::size_t t = state.size() - 1;
        configuration();
        std::vector<Lit> es;
        std::map<std::string, std::vector<Lit>> writes;
        std::map<std::size_t, Lit> fits;  // per letter: the data after the step satisfies it (encoded once)
        auto fit = [&](std::size_t letter) {
            auto it = fits.find(letter);
            if (it != fits.end()) return it->second;
            Lit all = c.T;
            for (const auto& ic : p.cells[letter]) {
                Bits sum = c.constant(ic.k, p.wide);
                for (const auto& [v, k] : ic.terms) sum = c.add(sum, c.mul_const(Cnf::sext(value[t + 1].at(v), p.wide), k));
                all = c.AND(all, c.le0(sum, ic.strict));
            }
            return fits[letter] = all;
        };
        for (std::size_t e = 0; e < p.edges.size(); ++e) {
            const auto [from, letter, to] = p.edges[e];
            const Lit x = c.fresh();
            es.push_back(x);
            c.clause({-x, state[t][from]});
            c.clause({-x, state[t + 1][to]});
            c.clause({-x, fit(letter)});
            for (const auto& w : p.g.letters[letter].writes)
                if (value[t + 1].contains(w)) writes[w].push_back(x);
        }
        c.exactly_one(es);
        edge.push_back(es);
        // what no step writes keeps its value
        for (const auto& x : p.vars) {
            const Lit written = c.OR(writes[x]);
            const Lit same = c.equal(value[t][x], value[t + 1][x]);
            c.clause({written, same});
        }
    }
    Lit accepting(std::size_t t) {
        std::vector<Lit> acc;
        for (std::size_t q = 0; q < p.g.states.size(); ++q)
            if (p.g.accepting[q]) acc.push_back(state[t][q]);
        return c.OR(acc);
    }
    /// the configurations at i and j differ (state or data)
    Lit differ(std::size_t i, std::size_t j) {
        std::vector<Lit> d;
        for (std::size_t q = 0; q < p.g.states.size(); ++q) d.push_back(c.XOR(state[i][q], state[j][q]));
        for (const auto& x : p.vars) d.push_back(-c.equal(value[i][x], value[j][x]));
        return c.OR(d);
    }
    long long read(const Bits& b) {
        unsigned long long v = 0;
        for (std::size_t i = 0; i < b.size(); ++i)
            if (c.s.val(b[i]) > 0) v |= 1ULL << i;
        if (b.size() < 64 && (v >> (b.size() - 1)) & 1) v |= ~0ULL << b.size();  // sign extension
        return static_cast<long long>(v);
    }
};

struct Stop : CaDiCaL::Terminator {
    std::atomic<bool>& flag;
    explicit Stop(std::atomic<bool>& f) : flag(f) {}
    bool terminate() override { return flag.load(); }
};

}  // namespace

Result decide(const declare::Graph& g, const Options& o) {
    Result res;
    if (g.empty()) {
        res.answer = Result::Answer::unsatisfiable;
        res.engine = "graph";
        res.reason = "the graph accepts no run";
        return res;
    }
    if (o.bits < 2 || o.bits > 64) throw std::invalid_argument("a machine word of 2 to 64 bits");
    Problem p{g, o, {}, {}, {}, {}, 0};
    // the data, its bounds (∞ ↦ the word's limits), the letters' conditions with integer coefficients
    std::set<std::string> vs;
    const long long wmax = o.bits == 64 ? std::numeric_limits<long long>::max() : (1LL << (o.bits - 1)) - 1;
    const long long wmin = o.bits == 64 ? std::numeric_limits<long long>::min() : -(1LL << (o.bits - 1));
    std::size_t terms = 1;
    for (const auto& l : g.letters) {
        std::vector<IntConstraint> cs;
        if (l.cell)
            for (const auto& c : l.cell->constraints()) {
                auto ic = integral(c);
                if (!ic) {
                    res.reason = "a coefficient beyond the machine word: " + c.to_string();
                    return res;
                }
                for (const auto& [x, k] : ic->terms) vs.insert(x);
                terms = std::max(terms, ic->terms.size() + 1);
                cs.push_back(*ic);
            }
        for (const auto& w : l.writes) vs.insert(w);
        p.cells.push_back(std::move(cs));
    }
    for (const auto& x : vs) {
        if (o.reals.contains(x)) {
            res.reason = x + " is a floating-point value: IEEE-754 is not bit-blasted here (unknown)";
            return res;
        }
        long long lo = wmin, hi = wmax;
        if (auto it = o.ranges.find(x); it != o.ranges.end()) {
            const auto& r = it->second;
            if (r.lo().finite()) {
                auto v = (r.lo().open ? r.lo().value.floor() + mdf::BigInt(1) : r.lo().value.ceil()).to_ll();
                if (v) lo = std::max(lo, *v);
            }
            if (r.hi().finite()) {
                auto v = (r.hi().open ? r.hi().value.ceil() - mdf::BigInt(1) : r.hi().value.floor()).to_ll();
                if (v) hi = std::min(hi, *v);
            }
        }
        if (lo > hi) {
            res.answer = Result::Answer::unsatisfiable;
            res.engine = "ranges";
            res.reason = x + " has no value within its range and the machine word";
            return res;
        }
        p.vars.push_back(x);
        p.bounds[x] = {lo, hi};
    }
    // a word wide enough for Σ c·x + k: |c|, |k| < 2^61, |x| < 2^(bits-1)
    unsigned lg = 0;
    while ((1ULL << lg) < terms) ++lg;
    p.wide = o.bits + 62 + lg + 2;
    for (std::size_t q = 0; q < g.edges.size(); ++q)
        for (const auto& [l, to] : g.edges[q]) p.edges.emplace_back(q, l, to);

    std::atomic<bool> done{false};
    std::mutex m;
    std::atomic<std::size_t> base_proved{0};  // no accepting state within this many steps (BMC)
    auto finish = [&](Result r) {
        std::lock_guard<std::mutex> lock(m);
        if (done.load()) return;
        res = std::move(r);
        done.store(true);
    };

    // BMC: is an accepting state reachable in exactly k steps?  (variant: a portfolio member)
    auto bmc = [&](int variant) {
        Unrolling u(p, true, variant);
        Stop stop(done);
        u.c.s.connect_terminator(&stop);
        for (std::size_t k = 0; k <= o.max_depth && !done.load(); ++k) {
            if (k > 0) u.step();
            u.c.s.assume(u.accepting(k));
            const int r = u.c.s.solve();
            if (r == 10) {
                Result out;
                out.answer = Result::Answer::satisfiable;
                out.depth = k;
                out.engine = variant == 0 ? "bounded model checking" : "bounded model checking (portfolio " + std::to_string(variant) + ")";
                for (std::size_t t = 0; t < k; ++t)
                    for (std::size_t e = 0; e < p.edges.size(); ++e)
                        if (u.c.s.val(u.edge[t][e]) > 0) out.trace.push_back(std::get<1>(p.edges[e]));
                for (std::size_t t = 1; t <= k; ++t) {
                    std::map<std::string, long long> vals;
                    for (const auto& x : p.vars) vals[x] = u.read(u.value[t][x]);
                    out.values.push_back(std::move(vals));
                }
                out.reason = "a run of " + std::to_string(k) + " steps, with machine values";
                finish(std::move(out));
                return;
            }
            if (r != 20) return;  // stopped
            if (variant == 0) base_proved.store(k);
        }
    };
    // k-induction, the step: a simple path of k+1 configurations, the first k not accepting, the last accepting
    auto induction = [&]() {
        Unrolling u(p, false);
        Stop stop(done);
        u.c.s.connect_terminator(&stop);
        std::vector<Lit> not_acc;
        for (std::size_t k = 0; k <= o.max_depth && !done.load(); ++k) {
            if (k > 0) {
                u.step();
                for (std::size_t i = 0; i < k; ++i) u.c.clause({u.differ(i, k)});
                u.c.clause({-u.accepting(k - 1)});
            }
            u.c.s.assume(u.accepting(k));
            const int r = u.c.s.solve();
            if (r == 20) {
                // the step holds at k: wait for the base (no accepting state within k steps)
                while (!done.load() && base_proved.load() < k) std::this_thread::sleep_for(std::chrono::milliseconds(1));
                if (done.load()) return;
                Result out;
                out.answer = Result::Answer::unsatisfiable;
                out.depth = k;
                out.engine = "k-induction";
                out.reason = "no accepting configuration within " + std::to_string(k) + " steps, and none reachable by a " +
                             std::to_string(k) + "-step inductive argument";
                finish(std::move(out));
                return;
            }
            if (r != 10) return;
        }
    };
    std::vector<std::thread> ts;
    ts.emplace_back(bmc, 0);
    if (o.threads >= 2) ts.emplace_back(induction);
    for (unsigned i = 2; i < o.threads; ++i) ts.emplace_back(bmc, static_cast<int>(i - 1));
    if (o.threads < 2) induction();  // one thread: after BMC finished its bound
    for (auto& t : ts) t.join();
    if (!done.load()) {
        res.answer = Result::Answer::unknown;
        res.depth = o.max_depth;
        res.reason = "no accepted run within " + std::to_string(o.max_depth) + " steps, and no induction up to that k";
    }
    return res;
}

}  // namespace spec::bitprecise
