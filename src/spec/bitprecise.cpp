// formallogic -- bit-precise decision (spec/bitprecise.hpp).
//
// The requirements' graph and its data become one AIGER 1.9 transition system:
//   latches   the graph's state (one-hot, reset to the initial state) and the data (uninitialised);
//   inputs    `idle` (no step: a stutter), the edge taken, and the values a step writes;
//   invariant constraints   a step leaves the state it is in and its data satisfies the letter's
//             conditions, evaluated in a word wide enough not to overflow; every value is within
//             its range and the machine word; exactly one state;
//   bad       an accepting state.
// The stutter lets a run end in a state with no way out, as the constraints must hold at every step.
// Three engines read the same system:
//   - bounded model checking (Biere et al. 1999), unrolled on CaDiCaL, with portfolio variants;
//   - k-induction over simple paths (Sheeran et al. 2000), also on CaDiCaL;
//   - IC3 (Bradley 2011) as IC3ref, on minisat, in a child process killed when another answers.
// GNU GPL v3 or later (see COPYING).
#include "spec/bitprecise.hpp"

#include "fpu.hpp"
#include "spec/lrat.hpp"
#include "mdf/eval.hpp"

#include <cadical.hpp>

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <cstdlib>
#include <set>
#include <sstream>
#include <fstream>
#include <bit>
#include <atomic>
#include <memory>
#include <chrono>
#include <functional>
#include <limits>
#include <mutex>
#include <optional>
#include <stdexcept>
#include <thread>
#include <unordered_map>

extern "C" {
#include "aiger.h"
}

namespace spec::bitprecise {

int ic3_check(aiger* g, std::vector<std::vector<int>>* invariant);  // ic3_bridge.cpp

namespace {

using aig::Aig;
using ALit = aig::Lit;
using aig::Word;

/// A linear constraint Σ c·x + k ≤ 0 (or < 0) with integer coefficients.
struct IntConstraint {
    std::vector<std::pair<std::string, long long>> terms;
    mdf::BigInt k{0};    ///< the constant: any integer (it is a constant of the circuit)
    unsigned k_bits = 0; ///< the bits it needs, signed
    bool strict = false;
};

/// Scale by the least common multiple of the denominators; nullopt beyond |2^61|.
std::optional<IntConstraint> integral(const poly::Constraint& c) {
    mdf::BigInt l(1);
    auto lcm = [](const mdf::BigInt& a, const mdf::BigInt& b) {
        return mdf::BigInt::divmod_trunc((a * b).abs(), mdf::BigInt::gcd(a, b)).first;
    };
    for (const auto& [x, q] : c.e.coef) l = lcm(l, q.den());
    l = lcm(l, c.e.constant.den());
    auto small = [](const mdf::BigInt& v) -> std::optional<long long> {
        auto ll = v.to_ll();
        if (!ll || *ll > (1LL << 61) || *ll < -(1LL << 61)) return std::nullopt;
        return ll;
    };
    IntConstraint out;
    out.strict = c.strict;
    for (const auto& [x, q] : c.e.coef) {
        auto v = small(q.num() * mdf::BigInt::divmod_trunc(l, q.den()).first);
        if (!v) return std::nullopt;
        out.terms.emplace_back(x, *v);
    }
    out.k = c.e.constant.num() * mdf::BigInt::divmod_trunc(l, c.e.constant.den()).first;
    for (mdf::BigInt m = out.k.abs(); !m.is_zero(); m = mdf::BigInt::divmod_trunc(m, mdf::BigInt(2)).first) ++out.k_bits;
    ++out.k_bits;
    return out;
}

// ================================================================ the transition system

struct System {
    Aig a;
    std::vector<ALit> state;                  // latches, one-hot, per graph state
    std::vector<std::string> vars;
    std::map<std::string, Word> value;        // latches: the data
    ALit idle = 0;                            // input: no step
    std::vector<ALit> edge;                   // per edge: taken
    std::vector<std::tuple<std::size_t, std::size_t, std::size_t>> edges;  // (from, letter, to)
};

/// The system; nullopt with a reason when there is none (a huge coefficient, an empty range --
/// then `empty` is set: no run at all).
///
/// Integers are words of o.bits; floating-point values words of the binary format, finite (a
/// range's ∞ is the largest finite value).  A condition is evaluated exactly, on these values: in
/// a word wide enough that Σ c·x + k cannot overflow, the integers as they are when no
/// floating-point value takes part, otherwise everything times 2^scale (SymFPU unpacks each float
/// to its exact value times 2^scale, an integer).
std::optional<System> build_system(const declare::Graph& g, const Options& o, std::string& why, bool& empty) {
    System s;
    Aig& A = s.a;
    const fpu::Format ff = o.float_bits == 32 ? fpu::binary32 : fpu::binary64;
    const long long wmax = o.bits == 64 ? std::numeric_limits<long long>::max() : (1LL << (o.bits - 1)) - 1;
    const long long wmin = o.bits == 64 ? std::numeric_limits<long long>::min() : -(1LL << (o.bits - 1));
    std::set<std::string> vs;
    std::vector<std::vector<IntConstraint>> cells;  // per letter
    std::size_t terms = 1;
    unsigned k_bits = 0;
    for (const auto& l : g.letters) {
        std::vector<IntConstraint> cs;
        if (l.cell)
            for (const auto& c : l.cell->constraints()) {
                auto ic = integral(c);
                if (!ic) {
                    why = "a coefficient beyond the machine word: " + c.to_string();
                    return std::nullopt;
                }
                for (const auto& [x, k] : ic->terms) vs.insert(x);
                terms = std::max(terms, ic->terms.size() + 1);
                k_bits = std::max(k_bits, ic->k_bits);
                cs.push_back(*ic);
            }
        for (const auto& w : l.writes) vs.insert(w);
        cells.push_back(std::move(cs));
    }
    auto width_of = [&](const std::string& x) { return o.reals.contains(x) ? ff.packed() : o.bits; };
    // the integers' bounds: their range, within the word (∞ ↦ the word's limits)
    std::map<std::string, std::pair<long long, long long>> bounds;
    for (const auto& x : vs) {
        s.vars.push_back(x);
        if (o.reals.contains(x)) continue;
        long long lo = wmin, hi = wmax;
        if (auto it = o.ranges.find(x); it != o.ranges.end()) {
            const auto& r = it->second;
            if (r.lo().finite())
                if (auto v = (r.lo().open ? r.lo().value.floor() + mdf::BigInt(1) : r.lo().value.ceil()).to_ll()) lo = std::max(lo, *v);
            if (r.hi().finite())
                if (auto v = (r.hi().open ? r.hi().value.ceil() - mdf::BigInt(1) : r.hi().value.floor()).to_ll()) hi = std::min(hi, *v);
        }
        if (lo > hi) {
            why = x + " has no value within its range and the machine word";
            empty = true;
            return std::nullopt;
        }
        bounds[x] = {lo, hi};
    }
    // a word wide enough for Σ c·x + k: |c|, |k| ≤ 2^61, |x| ≤ 2^(bits-1); with floats, times 2^scale
    unsigned lg = 0;
    while ((1ULL << lg) < terms) ++lg;
    const unsigned wide = std::max(o.bits + 62, k_bits) + lg + 2;
    const unsigned wide_real = std::max({ff.exact_width(), o.bits + ff.scale(), k_bits + ff.scale()}) + 62 + lg + 2;
    for (std::size_t q = 0; q < g.edges.size(); ++q)
        for (const auto& [l, to] : g.edges[q]) s.edges.emplace_back(q, l, to);

    // latches
    for (std::size_t q = 0; q < g.states.size(); ++q) {
        s.state.push_back(A.latch());
        A.latches.back().reset = q == g.initial ? Aig::T : Aig::F;
    }
    for (const auto& x : s.vars) s.value[x] = A.latches_word(width_of(x));
    // inputs
    s.idle = A.input();
    unsigned cb = 1;
    while ((1ULL << cb) < s.edges.size()) ++cb;
    const Word choice = A.inputs_word(cb);
    std::map<std::string, Word> written;
    for (const auto& x : s.vars) written[x] = A.inputs_word(width_of(x));
    for (std::size_t e = 0; e < s.edges.size(); ++e) s.edge.push_back(A.AND(Aig::neg(s.idle), A.eq_const(choice, e)));

    // a value as a term of a condition: an integer as it is, or times 2^scale; a float exactly
    std::map<ALit, fpu::Exact> exacts;  // per word (by its first bit)
    auto exact = [&](const Word& w) -> const fpu::Exact& {
        auto it = exacts.find(w.front());
        if (it == exacts.end()) it = exacts.emplace(w.front(), fpu::exact(A, w, ff)).first;
        return it->second;
    };
    auto term = [&](const std::string& x, const Word& w, bool real_sum) {
        if (!real_sum) return Aig::sext(w, wide);
        if (o.reals.contains(x)) return Aig::sext(exact(w).value, wide_real);
        return Aig::shl(Aig::sext(w, wide_real), ff.scale());
    };

    // the step: from the state it leaves, its data after it satisfying the letter
    std::vector<ALit> ok;
    std::map<std::size_t, ALit> fits;  // per letter, encoded once
    for (std::size_t e = 0; e < s.edges.size(); ++e) {
        const auto [from, letter, to] = s.edges[e];
        auto it = fits.find(letter);
        if (it == fits.end()) {
            ALit fit = Aig::T;
            const auto& w = g.letters[letter].writes;
            for (const auto& ic : cells[letter]) {
                bool real_sum = false;
                for (const auto& [v, k] : ic.terms) real_sum = real_sum || o.reals.contains(v);
                Word sum = real_sum ? Aig::shl(Aig::constant(ic.k, wide_real), ff.scale()) : Aig::constant(ic.k, wide);
                for (const auto& [v, k] : ic.terms) {
                    const Word& after = w.contains(v) ? written.at(v) : s.value.at(v);
                    sum = A.add(sum, A.mul_const(term(v, after, real_sum), k));
                }
                fit = A.AND(fit, A.le0(sum, ic.strict));
            }
            it = fits.emplace(letter, fit).first;
        }
        ok.push_back(A.AND(s.edge[e], A.AND(s.state[from], it->second)));
    }
    A.constraints.push_back(A.OR(s.idle, A.AND(A.ult_const(choice, s.edges.size()), A.OR(ok))));
    // every value within its bounds: an integer's, or a float finite and within its range (exactly)
    auto real_bound = [&](const Word& w, const mdf::Rational& q, bool lower, bool open) -> std::optional<ALit> {
        // lower: x·den - num·2^scale ≥ 0 (> 0 when open); upper: ≤ 0 (< 0)
        auto den = q.den().to_ll();
        if (!den || *den > (1LL << 61)) return std::nullopt;
        const unsigned width = wide_real + static_cast<unsigned>(q.num().digits() * 4 + 8);
        const Word lhs = A.mul_const(Aig::sext(exact(w).value, width), *den);
        const Word d = A.sub(lhs, Aig::constant(q.num() * mdf::BigInt::pow(mdf::BigInt(2), ff.scale()), width));
        return lower ? Aig::neg(A.le0(d, !open)) : A.le0(d, open);
    };
    for (const auto& x : s.vars) {
        for (const Word* w : {&s.value.at(x), &written.at(x)}) {
            if (!o.reals.contains(x)) {
                const auto [lo, hi] = bounds.at(x);
                A.constraints.push_back(A.within(*w, lo, hi, o.bits));
                continue;
            }
            A.constraints.push_back(exact(*w).finite);
            if (auto it = o.ranges.find(x); it != o.ranges.end()) {
                const auto& r = it->second;
                for (bool lower : {true, false}) {
                    const auto& end = lower ? r.lo() : r.hi();
                    if (!end.finite()) continue;
                    auto b = real_bound(*w, end.value, lower, end.open);
                    if (!b) {
                        why = x + "'s range has a bound with a denominator beyond the machine word";
                        return std::nullopt;
                    }
                    A.constraints.push_back(*b);
                }
            }
        }
    }
    {
        ALit seen = Aig::F, twice = Aig::F;
        for (ALit q : s.state) {
            twice = A.OR(twice, A.AND(seen, q));
            seen = A.OR(seen, q);
        }
        A.constraints.push_back(A.AND(seen, Aig::neg(twice)));
    }
    // next: the state moves along the edge taken (or stays, idle); a value changes when written
    auto latch_at = [&](ALit l) -> Aig::Latch& {
        return A.latches[(l >> 1) - 1];  // the latches are the first variables
    };
    for (std::size_t q = 0; q < s.state.size(); ++q) {
        std::vector<ALit> into;
        for (std::size_t e = 0; e < s.edges.size(); ++e)
            if (std::get<2>(s.edges[e]) == q) into.push_back(s.edge[e]);
        latch_at(s.state[q]).next = A.ITE(s.idle, s.state[q], A.OR(into));
    }
    for (const auto& x : s.vars) {
        std::vector<ALit> writers;
        for (std::size_t e = 0; e < s.edges.size(); ++e)
            if (g.letters[std::get<1>(s.edges[e])].writes.contains(x)) writers.push_back(s.edge[e]);
        const ALit w = A.OR(writers);
        for (std::size_t i = 0; i < s.value[x].size(); ++i) latch_at(s.value[x][i]).next = A.ITE(w, written[x][i], s.value[x][i]);
    }
    std::vector<ALit> acc;
    for (std::size_t q = 0; q < g.states.size(); ++q)
        if (g.accepting[q]) acc.push_back(s.state[q]);
    A.bad = A.OR(acc);
    return s;
}

// ================================================================ unrolling on CaDiCaL

struct Unrolling {
    CaDiCaL::Solver solver;
    const System& s;
    int vars = 1;
    int T;
    std::vector<std::unordered_map<unsigned, int>> frame;  // per frame: AIG variable ↦ solver literal
    std::vector<std::vector<int>>* record = nullptr;       // every clause, for a certificate
    /// the proof, checked as the solver derives it (spec/lrat.hpp): set when the answers are certified
    std::unique_ptr<lrat::Online> proof;

    Unrolling(const System& sys, bool from_initial, int variant, std::vector<std::vector<int>>* rec = nullptr, bool traced = false)
        : s(sys), record(rec) {
        if (variant > 0) {  // a portfolio member: another seed and initial phase, before any clause
            solver.set("seed", variant);
            solver.set("phase", variant % 2);
        }
        if (traced && !rec) {
            proof = std::make_unique<lrat::Online>();
            proof->connect(solver);
        }
        T = ++vars;
        clause({T});
        frame.emplace_back();
        if (from_initial)
            for (const auto& l : s.a.latches)
                if (l.reset < 2) clause({l.reset == Aig::T ? lit(0, l.lit) : -lit(0, l.lit)});
        constrain(0);
    }
    void clause(std::initializer_list<int> c) { add(std::vector<int>(c)); }
    void add(const std::vector<int>& c) {
        if (record) {
            record->push_back(c);
            return;  // (recorded for a certificate: solved elsewhere)
        }
        if (proof) proof->add(c);
        for (int x : c) solver.add(x);
        solver.add(0);
    }
    void assume(int l) {
        solver.assume(l);           // (first: leaving an answer's state resets the assumptions)
        if (proof) proof->assume(l);
    }
    /// after an unsatisfiable answer: its proof, checked (ok without a proof traced: not certified)
    lrat::Check concluded() { return proof ? proof->conclude(solver) : lrat::Check{false, 0, "no proof traced"}; }
    /// the solver literal of an AIG literal at a frame (Tseitin on demand, iteratively: the
    /// adders' carry chains are deep)
    int lit(std::size_t t, ALit a) {
        if (a == Aig::F) return -T;
        if (a == Aig::T) return T;
        auto& f = frame[t];
        std::vector<unsigned> todo{a >> 1};
        while (!todo.empty()) {
            const unsigned v = todo.back();
            if (f.contains(v)) {
                todo.pop_back();
                continue;
            }
            const int gi = s.a.and_of[v];
            if (gi < 0) {  // an input or a latch at this frame
                f[v] = ++vars;
                todo.pop_back();
                continue;
            }
            const auto& g = s.a.ands[static_cast<std::size_t>(gi)];
            bool ready = true;
            for (ALit c : {g.a, g.b})
                if (c > 1 && !f.contains(c >> 1)) {
                    todo.push_back(c >> 1);
                    ready = false;
                }
            if (!ready) continue;
            auto sub = [&](ALit c) { return c == Aig::F ? -T : c == Aig::T ? T : ((c & 1U) ? -f.at(c >> 1) : f.at(c >> 1)); };
            const int x = ++vars, p = sub(g.a), q = sub(g.b);
            clause({-x, p});
            clause({-x, q});
            clause({x, -p, -q});
            f[v] = x;
            todo.pop_back();
        }
        const int x = f.at(a >> 1);
        return (a & 1U) ? -x : x;
    }
    void constrain(std::size_t t) {
        for (ALit c : s.a.constraints) clause({lit(t, c)});
    }
    /// one more frame: its latches are the previous frame's next-state functions
    void step() {
        const std::size_t t = frame.size() - 1;
        std::vector<std::pair<unsigned, int>> nexts;
        for (const auto& l : s.a.latches) nexts.emplace_back(l.lit >> 1, lit(t, l.next));
        frame.emplace_back();
        for (const auto& [v, x] : nexts) frame[t + 1][v] = x;
        constrain(t + 1);
    }
    /// the configurations (latches) at i and j differ
    int differ(std::size_t i, std::size_t j) {
        const int o = ++vars;
        std::vector<int> d;
        for (const auto& l : s.a.latches) {
            const int a = lit(i, l.lit), b = lit(j, l.lit), x = ++vars;
            clause({-x, a, b});
            clause({-x, -a, -b});
            d.push_back(x);
        }
        std::vector<int> c{-o};
        c.insert(c.end(), d.begin(), d.end());
        add(c);
        return o;
    }
    long long read(std::size_t t, const Word& w) {
        unsigned long long v = 0;
        for (std::size_t i = 0; i < w.size(); ++i)
            if (solver.val(lit(t, w[i])) > 0) v |= 1ULL << i;
        if (w.size() < 64 && (v >> (w.size() - 1)) & 1) v |= ~0ULL << w.size();  // sign extension
        return static_cast<long long>(v);
    }
};

struct Stop : CaDiCaL::Terminator {
    std::atomic<bool>& flag;
    std::optional<std::chrono::steady_clock::time_point> deadline;
    Stop(std::atomic<bool>& f, std::optional<std::chrono::steady_clock::time_point> d) : flag(f), deadline(d) {}
    bool terminate() override { return flag.load() || (deadline && std::chrono::steady_clock::now() > *deadline); }
};

// ================================================================ IC3ref, in a child process

/// The system for IC3, without invariant constraints: IC3ref's lifting of a predecessor ignores
/// them (it can lift a state to the empty cube and stop on an assertion), so they become part of the
/// circuit, as aigunconstraint does: a latch `ok` remembers that every step so far met them, and
/// an accepting state counts only when it and the step before it did.  Its last latch is `ok`.
System ic3_system(const System& s) {
    System out;
    out.a = s.a;
    Aig& a = out.a;
    const ALit c = a.AND(a.constraints);
    const ALit ok = a.latch();
    a.latches.back().reset = Aig::T;
    a.latches.back().next = a.AND(ok, c);
    a.bad = a.AND(a.bad, a.AND(c, ok));
    a.constraints.clear();
    return out;
}

aiger* to_aiger(const System& s) {
    const System is = ic3_system(s);
    const Aig& a = is.a;
    aiger* g = aiger_init();
    for (ALit i : a.inputs) aiger_add_input(g, i, nullptr);
    for (const auto& l : a.latches) {
        aiger_add_latch(g, l.lit, l.next, nullptr);
        aiger_add_reset(g, l.lit, l.reset);
    }
    for (const auto& n : a.ands) aiger_add_and(g, n.lhs, n.a, n.b);
    aiger_add_bad(g, a.bad, nullptr);
    return g;
}

// ================================================================ certificates

/// The clauses solved by a fresh CaDiCaL, its proof checked as it is derived by spec/lrat.hpp
/// (which shares nothing with CaDiCaL but the tracer's interface)
lrat::Check certify_unsat(const std::vector<std::vector<int>>& cnf, double seconds) { return lrat::certify(cnf, seconds); }

/// "some cube holds, or the bad state" at a frame, as clauses (y_c -> each literal of c; some y_c
/// or bad): the negation of the invariant, which in IC3 is the property and the clauses
void some_cube(Unrolling& u, std::size_t t, const std::vector<std::vector<int>>& cubes) {
    std::vector<int> any;
    for (const auto& cube : cubes) {
        const int y = ++u.vars;
        for (int l : cube) {
            const ALit latch = u.s.a.latches.at(static_cast<std::size_t>(std::abs(l) - 1)).lit;
            u.clause({-y, l > 0 ? u.lit(t, latch) : -u.lit(t, latch)});
        }
        any.push_back(y);
    }
    any.push_back(u.lit(t, u.s.a.bad));
    u.add(any);
}

/// "no cube holds, and not the bad state" (the invariant) at a frame
void no_cube(Unrolling& u, std::size_t t, const std::vector<std::vector<int>>& cubes) {
    u.clause({-u.lit(t, u.s.a.bad)});
    for (const auto& cube : cubes) {
        std::vector<int> c;
        for (int l : cube) {
            const ALit latch = u.s.a.latches.at(static_cast<std::size_t>(std::abs(l) - 1)).lit;
            c.push_back(l > 0 ? -u.lit(t, latch) : u.lit(t, latch));
        }
        u.add(c);
    }
}

std::string lemmas(const lrat::Check& c) { return std::to_string(c.lemmas) + " lemmas"; }

/// IC3's inductive invariant -- the property (not bad) and its clauses (no cube holds; IC3's frames
/// include the property, Bradley 2011) --: it holds initially, it is kept by every step, and it
/// excludes the accepting configurations -- three LRAT proofs
std::optional<std::string> certify_invariant(const System& s, const std::vector<std::vector<int>>& cubes, double seconds, std::string& why) {
    const System is = ic3_system(s);
    for (const auto& cube : cubes)
        for (int l : cube)
            if (l == 0 || static_cast<std::size_t>(std::abs(l)) > is.a.latches.size()) {
                why = "the invariant names a latch that does not exist";
                return std::nullopt;
            }
    std::vector<std::vector<int>> init, cons, safe;
    {
        Unrolling u(is, true, 0, &init);
        some_cube(u, 0, cubes);
    }
    {
        Unrolling u(is, false, 0, &cons);
        no_cube(u, 0, cubes);
        u.step();
        some_cube(u, 1, cubes);
    }
    {
        Unrolling u(is, false, 0, &safe);
        no_cube(u, 0, cubes);
        u.clause({u.lit(0, is.a.bad)});
    }
    const char* names[] = {"initiation", "consecution", "safety"};
    std::string out = "IC3's invariant (" + std::to_string(cubes.size()) + " clauses) checked by LRAT proofs:";
    int i = 0;
    for (const auto* cnf : {&init, &cons, &safe}) {
        const auto c = certify_unsat(*cnf, seconds);
        if (!c.ok) {
            why = std::string("the invariant's ") + names[i] + " does not check: " + c.error;
            return std::nullopt;
        }
        out += std::string(i ? "," : "") + " " + names[i] + " (" + lemmas(c) + ")";
        ++i;
    }
    return out;
}

/// A run found: replayed on the graph, each step's data checked against its letter's conditions
/// with exact arithmetic (the values as rationals), within the ranges and the machine's words
std::optional<std::string> certify_run(const declare::Graph& g, const Options& o, const Result& r, std::string& why) {
    std::set<std::size_t> at{g.initial};
    std::map<std::string, mdf::Rational> prev;
    const long long wmax = o.bits == 64 ? std::numeric_limits<long long>::max() : (1LL << (o.bits - 1)) - 1;
    const long long wmin = o.bits == 64 ? std::numeric_limits<long long>::min() : -(1LL << (o.bits - 1));
    for (std::size_t t = 0; t < r.trace.size(); ++t) {
        const auto& letter = g.letters.at(r.trace[t]);
        std::map<std::string, mdf::Rational> v;
        for (const auto& [x, n] : r.values.at(t)) {
            if (n < wmin || n > wmax) { why = x + " beyond the machine word"; return std::nullopt; }
            v[x] = mdf::Rational(mdf::BigInt(n));
        }
        if (t < r.real_values.size())
            for (const auto& [x, d] : r.real_values[t]) {
                auto q = mdf::Rational::from_double(d);
                if (!q) { why = x + " is not finite"; return std::nullopt; }
                v[x] = *q;
            }
        for (const auto& [x, q] : v) {
            if (auto it = o.ranges.find(x); it != o.ranges.end() && !it->second.contains(q)) { why = x + " outside its range"; return std::nullopt; }
            if (t > 0 && !letter.writes.contains(x) && prev.contains(x) && !(prev.at(x) == q)) {
                why = x + " changed at a step that does not write it";
                return std::nullopt;
            }
        }
        if (letter.cell)
            for (const auto& c : letter.cell->constraints()) {
                mdf::Rational sum = c.e.constant;
                for (const auto& [x, k] : c.e.coef) {
                    if (!v.contains(x)) { why = "no value of " + x; return std::nullopt; }
                    sum = sum + k * v.at(x);
                }
                if (c.strict ? !(sum.sign() < 0) : (sum.sign() > 0)) { why = "step " + std::to_string(t + 1) + " violates " + c.to_string(); return std::nullopt; }
            }
        std::set<std::size_t> next;
        for (std::size_t q : at)
            for (const auto& [l, to] : g.edges[q])
                if (l == r.trace[t]) next.insert(to);
        if (next.empty()) { why = "step " + std::to_string(t + 1) + " is no edge of the graph"; return std::nullopt; }
        at = std::move(next);
        prev = std::move(v);
    }
    for (std::size_t q : at)
        if (g.accepting[q]) return "the run replayed on the graph, its data checked exactly (" + std::to_string(r.trace.size()) + " steps)";
    why = "the run does not end in an accepting state";
    return std::nullopt;
}

/// IC3 on the system in a child process: its pid and the pipe it answers on
/// ('H': no accepting state is reachable, 'R': one is, 'E': not a model).
std::pair<pid_t, int> start_ic3(const System& s) {
    aiger* g = to_aiger(s);  // built before the fork: the child only reads and solves
    int fd[2];
    if (pipe(fd) != 0) {
        aiger_reset(g);
        return {-1, -1};
    }
    const pid_t pid = fork();
    if (pid == 0) {
        close(fd[0]);
        if (const int null = open("/dev/null", O_WRONLY); null >= 0) dup2(null, STDOUT_FILENO);
        std::vector<std::vector<int>> invariant;
        const int r = ic3_check(g, &invariant);
        // 'H', then the invariant's cubes (a line each), then "end"; 'R'; 'E'
        std::string msg(1, r == 1 ? 'H' : r == 0 ? 'R' : 'E');
        if (r == 1) {
            for (const auto& cube : invariant) {
                for (int l : cube) msg += std::to_string(l) + " ";
                msg += "\n";
            }
            msg += "end\n";
        }
        for (std::size_t off = 0; off < msg.size();) {
            const ssize_t w = write(fd[1], msg.data() + off, msg.size() - off);
            if (w <= 0) break;
            off += static_cast<std::size_t>(w);
        }
        _exit(0);
    }
    aiger_reset(g);
    close(fd[1]);
    if (pid < 0) {
        close(fd[0]);
        return {-1, -1};
    }
    return {pid, fd[0]};
}

}  // namespace

namespace {
/// a satisfiable answer's check: the run replayed (by the front end that built the system)
using CertifyRun = std::function<std::optional<std::string>(const Result&, std::string&)>;
Result engines(const System& s, const Options& o, const CertifyRun& certify_sat);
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
    std::string why;
    bool empty = false;
    const auto sys = build_system(g, o, why, empty);
    if (!sys) {
        res.answer = empty ? Result::Answer::unsatisfiable : Result::Answer::unknown;
        if (empty) res.engine = "ranges";
        res.reason = why;
        return res;
    }
    return engines(*sys, o, [&](const Result& r, std::string& why) { return certify_run(g, o, r, why); });
}

namespace {
Result engines(const System& s, const Options& o, const CertifyRun& certify_sat) {
    Result res;
    // one time budget for the whole decision -- the engines, IC3 among them, and the certificates
    const auto start = std::chrono::steady_clock::now();
    const std::optional<std::chrono::steady_clock::time_point> deadline =
        o.timeout > 0 ? std::optional(start + std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(o.timeout)))
                      : std::nullopt;
    auto left = [&]() -> double {
        if (!deadline) return 0;
        return std::max(0.001, std::chrono::duration<double>(*deadline - std::chrono::steady_clock::now()).count());
    };

    std::atomic<bool> done{false};
    std::mutex m;
    std::atomic<std::size_t> base_proved{0};    // BMC: no accepting state within this many steps
    std::atomic<bool> reachable{false};         // IC3: an accepting state is reachable
    std::vector<std::vector<int>> ic3_invariant;  // IC3's, when it proves
    // the proofs checked as BMC (the base) and k-induction (the step) derived them, in memory
    lrat::Check base_proof, step_proof;
    std::size_t base_k = 0;
    auto finish = [&](Result r) {
        std::lock_guard<std::mutex> lock(m);
        if (done.load()) return;
        res = std::move(r);
        done.store(true);
    };
    // IC3 is forked before this call starts any thread
    std::pair<pid_t, int> ic3{-1, -1};
    if (o.ic3 || o.threads == 0) ic3 = start_ic3(s);

    // BMC: an accepting state within k steps (idle steps make "exactly k" mean "at most k")
    auto bmc = [&](int variant) {
        Unrolling u(s, true, variant, nullptr, o.certify && variant == 0);
        Stop stop(done, deadline);
        u.solver.connect_terminator(&stop);
        for (std::size_t k = 0; k <= o.max_depth && !done.load(); ++k) {
            if (k > 0) u.step();
            u.assume(u.lit(k, s.a.bad));
            const int r = u.solver.solve();
            if (r == 10) {
                Result out;
                out.answer = Result::Answer::satisfiable;
                out.engine = variant == 0 ? "bounded model checking" : "bounded model checking (portfolio " + std::to_string(variant) + ")";
                for (std::size_t t = 0; t < k; ++t) {
                    if (u.solver.val(u.lit(t, s.idle)) > 0) continue;  // a stutter
                    for (std::size_t e = 0; e < s.edges.size(); ++e)
                        if (u.solver.val(u.lit(t, s.edge[e])) > 0) {
                            out.trace.push_back(std::get<1>(s.edges[e]));
                            std::map<std::string, long long> vals;
                            std::map<std::string, double> reals;
                            for (const auto& x : s.vars) {
                                const long long v = u.read(t + 1, s.value.at(x));
                                if (!o.reals.contains(x)) vals[x] = v;
                                else if (o.float_bits == 32)
                                    reals[x] = std::bit_cast<float>(static_cast<std::uint32_t>(v));
                                else
                                    reals[x] = std::bit_cast<double>(v);
                            }
                            out.values.push_back(std::move(vals));
                            out.real_values.push_back(std::move(reals));
                        }
                }
                if (s.edges.empty()) {
                    // a program: its variables at each step, from the first (the inputs)
                    for (std::size_t t = 0; t <= k; ++t) {
                        std::map<std::string, long long> vals;
                        for (const auto& x : s.vars) vals[x] = u.read(t, s.value.at(x));
                        vals["__idle"] = u.solver.val(u.lit(t, s.idle)) > 0 ? 1 : 0;
                        out.values.push_back(std::move(vals));
                    }
                    out.depth = k;
                } else {
                    out.depth = out.trace.size();
                }
                out.reason = "a run of " + std::to_string(out.depth) + " steps, with machine values";
                finish(std::move(out));
                return;
            }
            if (r != 20) return;  // stopped
            if (variant == 0) {
                // (with idle steps, none at k means none within k: the proof of k covers the shorter)
                if (o.certify) {
                    lrat::Check c = u.concluded();
                    std::lock_guard<std::mutex> lock(m);
                    base_proof = std::move(c);
                    base_k = k;
                }
                base_proved.store(k);
            }
        }
    };
    // k-induction, the step: a simple path of k+1 configurations, the first k not accepting, the last accepting
    auto induction = [&]() {
        Unrolling u(s, false, 0, nullptr, o.certify);
        Stop stop(done, deadline);
        u.solver.connect_terminator(&stop);
        for (std::size_t k = 0; k <= o.max_depth && !done.load(); ++k) {
            if (k > 0) {
                u.step();
                for (std::size_t i = 0; i < k; ++i) u.clause({u.differ(i, k)});
                u.clause({-u.lit(k - 1, s.a.bad)});
            }
            u.assume(u.lit(k, s.a.bad));
            const int r = u.solver.solve();
            if (r == 20) {
                lrat::Check c = o.certify ? u.concluded() : lrat::Check{};
                while (!done.load() && base_proved.load() < k && !(deadline && std::chrono::steady_clock::now() > *deadline))
                    std::this_thread::sleep_for(std::chrono::milliseconds(1));
                if (done.load() || base_proved.load() < k) return;
                {
                    std::lock_guard<std::mutex> lock(m);
                    step_proof = std::move(c);
                }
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
    // IC3: a proof ends the search; a reachable state is left to BMC for the run itself
    std::atomic<unsigned> running{0};  // the CaDiCaL engines still searching
    auto ic3_wait = [&]() {
        pollfd p{ic3.second, POLLIN, 0};
        // (IC3 runs until an engine answers or the budget is spent: no grace period of its own)
        while (!done.load()) {
            if (deadline && std::chrono::steady_clock::now() > *deadline) return;
            if (poll(&p, 1, 20) <= 0) continue;
            char a = 0;
            if (read(ic3.second, &a, 1) == 1 && a == 'H') {
                // the invariant: up to "end"
                std::string text;
                char buf[4096];
                while (text.find("end\n") == std::string::npos) {
                    const ssize_t n = read(ic3.second, buf, sizeof buf);
                    if (n <= 0) break;
                    text.append(buf, static_cast<std::size_t>(n));
                }
                std::istringstream in(text);
                std::string line;
                ic3_invariant.clear();
                while (std::getline(in, line) && line != "end") {
                    std::istringstream ls(line);
                    std::vector<int> cube;
                    for (int x; ls >> x;) cube.push_back(x);
                    ic3_invariant.push_back(std::move(cube));
                }
                Result out;
                out.answer = Result::Answer::unsatisfiable;
                out.engine = "IC3, by IC3ref";
                out.reason = "no accepting configuration is reachable: IC3 found an inductive invariant";
                finish(std::move(out));
            } else if (a == 'R')
                reachable.store(true);
            return;
        }
    };
    auto counted = [&](auto f) {
        return [&running, f](auto... args) {
            f(args...);
            running.fetch_sub(1);
        };
    };
    // threads: 0 IC3 alone; 1 BMC, then k-induction; 2 both at once; more: BMC portfolio variants
    const unsigned engines = o.threads == 0 ? 0 : o.threads == 1 ? 1 : o.threads;
    running.store(engines);
    std::vector<std::thread> ts;
    if (o.threads == 1) ts.emplace_back([&] { bmc(0); induction(); running.fetch_sub(1); });
    if (o.threads >= 2) {
        ts.emplace_back(counted(bmc), 0);
        ts.emplace_back(counted(induction));
    }
    for (unsigned i = 2; i < o.threads; ++i) ts.emplace_back(counted(bmc), static_cast<int>(i - 1));
    if (ic3.first >= 0) ic3_wait();
    for (auto& t : ts) t.join();
    if (ic3.first >= 0) {
        kill(ic3.first, SIGKILL);
        waitpid(ic3.first, nullptr, 0);
        close(ic3.second);
    }
    // IC3 found an accepting configuration reachable, and no run is known yet: bounded model
    // checking looks for it (a reachable configuration has a run; its length is the only limit)
    if (!done.load() && reachable.load()) bmc(0);
    if (!done.load()) {
        res.depth = o.max_depth;
        if (reachable.load()) {
            // no run to check: not certified, so not an answer
            res.answer = Result::Answer::unknown;
            res.engine = "IC3, by IC3ref";
            res.reason = "IC3 finds an accepting configuration reachable, but gives no run to check (none found within " +
                         std::to_string(o.max_depth) + " steps): not certified";
        } else {
            res.answer = Result::Answer::unknown;
            res.reason = "no accepted run within " + std::to_string(o.max_depth) + " steps, and no induction up to that k";
        }
    }
    // the certificate: an answer that does not check is not an answer
    if (o.certify && res.answer != Result::Answer::unknown) {
        std::string why;
        std::optional<std::string> cert;
        if (res.answer == Result::Answer::satisfiable) cert = certify_sat(res, why);
        else if (res.engine == "k-induction") {
            // the proofs the engines derived, checked as they were derived: no second solve
            if (!base_proof.ok) why = "the base's proof does not check: " + base_proof.error;
            else if (!step_proof.ok) why = "the step's proof does not check: " + step_proof.error;
            else
                cert = "LRAT proofs checked as derived: the base at " + std::to_string(base_k) + " (" + lemmas(base_proof) + "), the step at " +
                       std::to_string(res.depth) + " (" + lemmas(step_proof) + ")";
        } else if (res.engine == "IC3, by IC3ref")
            cert = certify_invariant(s, ic3_invariant, deadline ? left() : 0, why);
        if (cert) {
            res.certified = true;
            res.certificate = *cert;
        } else {
            res.reason = "not certified (" + why + "); the " + res.engine + " said: " + res.reason;
            res.answer = Result::Answer::unknown;
        }
    }
    return res;
}
}  // namespace

}  // namespace spec::bitprecise

// ================================================================ a function's program

namespace spec::bitprecise {

namespace {

struct Unsupported : std::runtime_error {
    using std::runtime_error::runtime_error;
};

constexpr unsigned WORD = 64, WIDEST = 520;

/// the control of a statement: each block's label and its successors (true, false for a test)
struct Control {
    struct Node {
        enum class K { assign, test, skip } k = K::skip;
        mdf::nat var = 0;
        std::optional<mdf::Expr> value;
        std::optional<mdf::BExpr> cond;
        mdf::nat next = 0, other = 0;  ///< 0: the end
    };
    std::map<mdf::nat, Node> nodes;
    mdf::nat init = 0;

    static mdf::nat first(const mdf::IdxStm& s) {
        const auto& n = s.node();
        if (auto a = std::get_if<mdf::IdxStm::Assign>(&n)) return a->label;
        if (auto k = std::get_if<mdf::IdxStm::Skip>(&n)) return k->label;
        if (auto c = std::get_if<mdf::IdxStm::Concat>(&n)) return first(c->first);
        if (auto i = std::get_if<mdf::IdxStm::Ifte>(&n)) return i->label;
        return std::get<mdf::IdxStm::While>(n).label;
    }
    void build(const mdf::IdxStm& s, mdf::nat next) {
        const auto& n = s.node();
        if (auto a = std::get_if<mdf::IdxStm::Assign>(&n)) {
            Node x;
            x.k = Node::K::assign;
            x.var = a->var;
            x.value = a->value;
            x.next = next;
            nodes[a->label] = x;
        } else if (auto k = std::get_if<mdf::IdxStm::Skip>(&n)) {
            Node x;
            x.next = next;
            nodes[k->label] = x;
        } else if (auto c = std::get_if<mdf::IdxStm::Concat>(&n)) {
            build(c->first, first(c->second));
            build(c->second, next);
        } else if (auto i = std::get_if<mdf::IdxStm::Ifte>(&n)) {
            Node x;
            x.k = Node::K::test;
            x.cond = i->cond;
            x.next = first(i->then_branch);
            x.other = first(i->else_branch);
            nodes[i->label] = x;
            build(i->then_branch, next);
            build(i->else_branch, next);
        } else {
            const auto& w = std::get<mdf::IdxStm::While>(n);
            Node x;
            x.k = Node::K::test;
            x.cond = w.cond;
            x.next = first(w.body);
            x.other = next;
            nodes[w.label] = x;
            build(w.body, w.label);
        }
    }
};

const mdf::Rational& int64_min() {
    static const mdf::Rational r(mdf::BigInt(std::numeric_limits<long long>::min()));
    return r;
}
const mdf::Rational& int64_max() {
    static const mdf::Rational r(mdf::BigInt(std::numeric_limits<long long>::max()));
    return r;
}

/// the exact value of an expression, as a signed word of its own width
struct Encoder {
    Aig& A;
    const std::map<mdf::nat, Word>& vars;

    Word fit(const Word& a, unsigned w) const { return a.size() >= w ? a : Aig::sext(a, w); }
    Word value(const mdf::Expr& e) {
        const auto& n = e.node();
        if (auto v = std::get_if<mdf::Expr::Var>(&n)) {
            auto it = vars.find(v->id);
            if (it == vars.end()) throw Unsupported("a variable that is no INTEGER (x" + std::to_string(v->id) + ")");
            return it->second;
        }
        if (auto k = std::get_if<mdf::Expr::Nat>(&n)) return constant(mdf::Rational(mdf::BigInt::parse(std::to_string(k->value))));
        if (auto k = std::get_if<mdf::Expr::Num>(&n)) {
            auto q = k->value.exact();
            if (!q || !q->is_integer()) throw Unsupported("a number that is no integer (" + k->value.to_string() + ")");
            return constant(*q);
        }
        if (std::get_if<mdf::Expr::Const>(&n)) throw Unsupported("π or e");
        if (auto v = std::get_if<mdf::Expr::Val>(&n)) {
            const Word a = value(v->lhs), b = value(v->rhs);
            if (v->op == mdf::Aop::tim) {
                const unsigned w = static_cast<unsigned>(a.size() + b.size());
                if (w > WIDEST) throw Unsupported("a product too wide");
                return A.mul(fit(a, w), fit(b, w));
            }
            const unsigned w = static_cast<unsigned>(std::max(a.size(), b.size()) + 1);
            return v->op == mdf::Aop::sum ? A.add(fit(a, w), fit(b, w)) : A.sub(fit(a, w), fit(b, w));
        }
        const auto& app = std::get<mdf::Expr::App>(n);
        if (app.ext) throw Unsupported("an external function (" + app.ext->name + ")");
        std::vector<Word> xs;
        for (const auto& x : app.args) xs.push_back(value(x));
        switch (app.fn) {
            case mdf::Fn::add:
            case mdf::Fn::sub: {
                const unsigned w = static_cast<unsigned>(std::max(xs[0].size(), xs[1].size()) + 1);
                return app.fn == mdf::Fn::add ? A.add(fit(xs[0], w), fit(xs[1], w)) : A.sub(fit(xs[0], w), fit(xs[1], w));
            }
            case mdf::Fn::mul: {
                const unsigned w = static_cast<unsigned>(xs[0].size() + xs[1].size());
                if (w > WIDEST) throw Unsupported("a product too wide");
                return A.mul(fit(xs[0], w), fit(xs[1], w));
            }
            case mdf::Fn::neg: {
                const unsigned w = static_cast<unsigned>(xs[0].size() + 1);
                return A.negw(fit(xs[0], w));
            }
            case mdf::Fn::abs: {
                const unsigned w = static_cast<unsigned>(xs[0].size() + 1);
                const Word x = fit(xs[0], w);
                return A.ITE(x.back(), A.negw(x), x);
            }
            case mdf::Fn::min:
            case mdf::Fn::max: {
                const unsigned w = static_cast<unsigned>(std::max(xs[0].size(), xs[1].size()));
                const Word a = fit(xs[0], w), b = fit(xs[1], w);
                const ALit lt = A.slt(a, b);
                return app.fn == mdf::Fn::min ? A.ITE(lt, a, b) : A.ITE(lt, b, a);
            }
            case mdf::Fn::floor:
            case mdf::Fn::ceil:
            case mdf::Fn::round:
            case mdf::Fn::trunc: return xs[0];  // (integers)
            case mdf::Fn::int64: return saturate(xs[0]);
            default: throw Unsupported(std::string("the function ") + mdf::fn_name(app.fn));
        }
    }
    Word constant(const mdf::Rational& q) {
        const unsigned w = static_cast<unsigned>(q.num().digits() * 4 + 4);  // (≥ the bits of a decimal number, and its sign)
        if (w > WIDEST) throw Unsupported("a constant too wide");
        return Aig::constant(q.num(), w);
    }
    /// x ≤ q (strict: <), x a signed word, q an integer
    ALit le(const Word& x, const mdf::Rational& q, bool strict) {
        const Word c = constant(q);
        const unsigned w = static_cast<unsigned>(std::max(x.size(), c.size()) + 1);
        return A.le0(A.sub(fit(x, w), fit(c, w)), strict);
    }
    ALit ge(const Word& x, const mdf::Rational& q, bool strict) {
        const Word c = constant(q);
        const unsigned w = static_cast<unsigned>(std::max(x.size(), c.size()) + 1);
        return A.le0(A.sub(fit(c, w), fit(x, w)), strict);
    }
    /// int64's conversion of an integer: kept within the word, saturated beyond (mdf::to_machine)
    Word saturate(const Word& x) {
        if (x.size() <= WORD) return fit(x, WORD);
        const ALit below = A.neg(ge(x, int64_min(), false)), above = A.neg(le(x, int64_max(), false));
        const Word low(x.begin(), x.begin() + WORD);
        return A.ITE(below, Aig::constant(std::numeric_limits<long long>::min(), WORD),
                     A.ITE(above, Aig::constant(std::numeric_limits<long long>::max(), WORD), low));
    }
    /// x within an interval (its integer points)
    ALit within(const Word& x, const Interval& r) {
        ALit in = Aig::T;
        if (r.lo().finite()) in = A.AND(in, ge(x, r.lo().open ? r.lo().value.floor() + mdf::BigInt(1) : r.lo().value.ceil(), false));
        if (r.hi().finite()) in = A.AND(in, le(x, r.hi().open ? r.hi().value.ceil() - mdf::BigInt(1) : r.hi().value.floor(), false));
        return in;
    }
    ALit cond(const mdf::BExpr& be) {
        const auto& n = be.node();
        if (std::holds_alternative<mdf::BExpr::TT>(n)) return Aig::T;
        if (std::holds_alternative<mdf::BExpr::FF>(n)) return Aig::F;
        if (auto x = std::get_if<mdf::BExpr::Not>(&n)) return A.neg(cond(x->arg));
        if (auto x = std::get_if<mdf::BExpr::BVal>(&n)) {
            const ALit l = cond(x->lhs), r = cond(x->rhs);
            return x->op == mdf::Bop::aand ? A.AND(l, r) : A.OR(l, r);
        }
        const auto& c = std::get<mdf::BExpr::AVal>(n);
        const Word a = value(c.lhs), b = value(c.rhs);
        const unsigned w = static_cast<unsigned>(std::max(a.size(), b.size()) + 1);
        const Word d = A.sub(fit(a, w), fit(b, w));  // a - b, exact
        switch (c.op) {
            case mdf::Rop::Lt: return A.le0(d, true);
            case mdf::Rop::Le: return A.le0(d, false);
            case mdf::Rop::Gt: return A.neg(A.le0(d, false));
            case mdf::Rop::Ge: return A.neg(A.le0(d, true));
            case mdf::Rop::Eq: return A.is_zero(d);
            case mdf::Rop::Ne: return A.neg(A.is_zero(d));
        }
        return Aig::F;
    }
};

/// the subexpression `e` of the block, if it is in it (an operation's obligation)
bool contains(const mdf::Expr& in, const mdf::Expr& e) {
    if (in == e) return true;
    const auto& n = in.node();
    if (auto v = std::get_if<mdf::Expr::Val>(&n)) return contains(v->lhs, e) || contains(v->rhs, e);
    if (auto a = std::get_if<mdf::Expr::App>(&n))
        for (const auto& x : a->args)
            if (contains(x, e)) return true;
    return false;
}
bool contains(const mdf::BExpr& in, const mdf::Expr& e) {
    const auto& n = in.node();
    if (auto x = std::get_if<mdf::BExpr::Not>(&n)) return contains(x->arg, e);
    if (auto x = std::get_if<mdf::BExpr::BVal>(&n)) return contains(x->lhs, e) || contains(x->rhs, e);
    if (auto x = std::get_if<mdf::BExpr::AVal>(&n)) return contains(x->lhs, e) || contains(x->rhs, e);
    return false;
}

}  // namespace

Result decide_program(const ProgramQuestion& q, const Options& o) {
    Result res;
    if (!q.program) throw std::invalid_argument("no program");
    Control ctl;
    ctl.build(q.program->labelled(), 0);
    ctl.init = Control::first(q.program->labelled());
    auto at = ctl.nodes.find(q.label);
    if (at == ctl.nodes.end()) {
        res.reason = "no block " + std::to_string(q.label);
        return res;
    }
    System s;
    Aig& A = s.a;
    std::vector<mdf::nat> labels;
    for (const auto& [l, n] : ctl.nodes) labels.push_back(l);
    try {
        // latches first (the AIG's numbering): the control (one-hot; the end is none of them), the
        // first step's flag, the INTEGER variables
        std::map<mdf::nat, ALit> pc;
        for (mdf::nat l : labels) {
            pc[l] = A.latch();
            A.latches.back().reset = l == ctl.init ? Aig::T : Aig::F;
        }
        const ALit first = A.latch();
        A.latches.back().reset = Aig::T;
        A.latches.back().next = Aig::F;
        std::map<mdf::nat, Word> vars;
        for (mdf::nat x : q.words) {
            const std::string name = q.name ? q.name(x) : "x" + std::to_string(x);
            s.vars.push_back(name);
            vars[x] = A.latches_word(WORD);
            s.value[name] = vars[x];
            if (!q.inputs.contains(x) && !q.havoc.contains(x))
                for (ALit b : vars[x]) A.latches[(b >> 1) - 1].reset = Aig::F;  // (unset: 0, as read before written)
        }
        s.idle = A.input();
        std::map<mdf::nat, Word> fresh;  // a havoc variable's value at the next step
        for (const auto& [x, r] : q.havoc)
            if (vars.contains(x)) fresh[x] = A.inputs_word(WORD);
        Encoder E{A, vars};
        // the inputs within their ranges at the first step; a havoc variable's within its range always
        for (const auto& [x, r] : q.inputs)
            if (vars.contains(x)) A.constraints.push_back(A.OR(A.neg(first), E.within(vars[x], r)));
        for (const auto& [x, w] : fresh) A.constraints.push_back(E.within(w, q.havoc.at(x)));
        for (const auto& [x, r] : q.havoc)
            if (vars.contains(x)) A.constraints.push_back(A.OR(A.neg(first), E.within(vars[x], r)));
        // the step: the block at the control runs (unless idle)
        std::map<mdf::nat, std::vector<std::pair<ALit, Word>>> writes;  // var ↦ (when, value)
        std::map<mdf::nat, std::vector<ALit>> into;                     // label ↦ when the control moves there
        for (const auto& [l, n] : ctl.nodes) {
            const ALit go = A.AND(pc[l], A.neg(s.idle));
            if (n.k == Control::Node::K::assign) {
                if (!vars.contains(n.var)) throw Unsupported("an assignment to a variable that is no INTEGER (x" + std::to_string(n.var) + ")");
                writes[n.var].emplace_back(go, E.saturate(E.value(*n.value)));
                if (n.next) into[n.next].push_back(go);
            } else if (n.k == Control::Node::K::test) {
                const ALit c = E.cond(*n.cond);
                if (n.next) into[n.next].push_back(A.AND(go, c));
                if (n.other) into[n.other].push_back(A.AND(go, A.neg(c)));
            } else if (n.next) {
                into[n.next].push_back(go);
            }
        }
        for (const auto& [l, n] : ctl.nodes) {
            auto& latch = A.latches[(pc[l] >> 1) - 1];
            const std::vector<ALit>& in = into[l];
            latch.next = A.OR(A.AND(s.idle, pc[l]), A.OR(in));
        }
        for (const auto& [x, w] : vars) {
            Word next = fresh.contains(x) ? fresh[x] : w;
            if (!fresh.contains(x))
                for (const auto& [when, v] : writes[x]) next = A.ITE(when, v, next);
            for (std::size_t i = 0; i < w.size(); ++i) A.latches[(w[i] >> 1) - 1].next = next[i];
        }
        // the question: at the label, the value outside what is required
        ALit out;
        const auto& n = at->second;
        if (q.var) {
            if (n.k != Control::Node::K::assign || n.var != *q.var) throw Unsupported("the obligation's block assigns another variable");
            out = A.neg(E.within(E.saturate(E.value(*n.value)), q.required));
        } else if (q.operand) {
            const bool there = n.k == Control::Node::K::assign ? contains(*n.value, *q.operand) : n.k == Control::Node::K::test && contains(*n.cond, *q.operand);
            if (!there) throw Unsupported("the operation is not in its block");
            const auto& app = std::get_if<mdf::Expr::App>(&q.operand->node());
            const mdf::Expr& arg = app && app->args.size() == 1 && (app->fn == mdf::Fn::int64) ? app->args[0] : *q.operand;
            out = A.neg(E.within(E.value(arg), q.required));
        } else {
            throw Unsupported("no obligation");
        }
        A.bad = A.AND(pc[q.label], out);
    } catch (const Unsupported& e) {
        res.reason = std::string("beyond the bit-precise encoding of programs: ") + e.what();
        return res;
    }
    // a counterexample is replayed by mdf's own interpreter, from its inputs, step by step
    auto replay = [&](const Result& r, std::string& why) -> std::optional<std::string> {
        if (r.values.empty()) {
            why = "no values";
            return std::nullopt;
        }
        auto name = [&](mdf::nat x) { return q.name ? q.name(x) : "x" + std::to_string(x); };
        mdf::Store st;
        for (mdf::nat x : q.words)
            if (q.inputs.contains(x) || q.havoc.contains(x)) st[x] = mdf::Number(r.values[0].at(name(x)));
        mdf::nat pcl = ctl.init;
        for (std::size_t t = 0; t < r.values.size(); ++t) {
            for (const auto& [x, rg] : q.havoc) st[x] = mdf::Number(r.values[t].at(name(x)));
            if (t + 1 == r.values.size()) break;
            if (r.values[t].count("__idle") && r.values[t].at("__idle")) continue;
            if (!pcl) break;
            const auto& n = ctl.nodes.at(pcl);
            if (n.k == Control::Node::K::assign) {
                const mdf::Safe v = mdf::eval(*n.value, st);
                st[n.var] = mdf::to_machine(v.value, mdf::Machine::int64).value;
                pcl = n.next;
            } else if (n.k == Control::Node::K::test) {
                pcl = mdf::eval(*n.cond, st).value ? n.next : n.other;
            } else {
                pcl = n.next;
            }
        }
        if (pcl != q.label) {
            why = "the replay does not reach block " + std::to_string(q.label);
            return std::nullopt;
        }
        const auto& n = ctl.nodes.at(pcl);
        mdf::Number v;
        if (q.var) v = mdf::to_machine(mdf::eval(*n.value, st).value, mdf::Machine::int64).value;
        else {
            const auto& app = std::get_if<mdf::Expr::App>(&q.operand->node());
            v = mdf::eval(app && app->args.size() == 1 && app->fn == mdf::Fn::int64 ? app->args[0] : *q.operand, st).value;
        }
        const auto e = v.exact();
        if (!e || q.required.contains(*e)) {
            why = "the replay's value " + v.to_string() + " is within " + q.required.to_string();
            return std::nullopt;
        }
        std::string inputs;
        for (const auto& [x, rg] : q.inputs) inputs += (inputs.empty() ? "" : ", ") + name(x) + " = " + std::to_string(r.values[0].at(name(x)));
        return "replayed by mdf's interpreter: with " + inputs + ", block " + std::to_string(q.label) + " gives " + v.to_string() +
               ", outside " + q.required.to_string();
    };
    return engines(s, o, replay);
}

}  // namespace spec::bitprecise
