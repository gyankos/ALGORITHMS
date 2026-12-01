// formallogic -- ordered sets, lattices, closure operators, Galois connections
// and fixpoints, as a generic header-only library.
// GNU GPL v3 or later (see COPYING).
//
// Terminology and numbering follow H. A. Priestley, "Ordered Sets and Complete
// Lattices: A Primer for Computer Science" (lattices-for-CS.pdf):
//   partial order (po1–po3), lattice (4.1), complete lattice (4.8),
//   closure operator (5.7: clo1 x ≤ c(x), clo2 monotone, clo3 c∘c = c),
//   Galois connection (6.1, Gal):  F(p) ≤ q  ⇔  p ≤ G(q),
//     F: P → Q the lower adjoint (α in abstract interpretation), G: Q → P the upper adjoint (γ);
//   basic rules (6.7): Gal1 p ≤ GF(p), FG(q) ≤ q;  Gal2 F, G monotone;  Gal3 FGF = F, GFG = G;
//   F preserves joins, G preserves meets (6.10);
//   uniqueness of adjoints (6.11): G(q) = max{p : F(p) ≤ q}, F(p) = min{q : p ≤ G(q)};
//   retraction / Galois insertion (6.12): FG = id_Q;  GF is a closure operator (7.1);
//   Method II (6.6): the Galois connection between powersets induced by a relation.
// Fixpoints: Kleene iteration from ⊥, the Knaster–Tarski characterisation
// lfp f = ⋀{x : f(x) ≤ x} on finite lattices, and widening / narrowing.
//
// A lattice is any type L with
//     using value_type = …;
//     bool leq(const value_type&, const value_type&) const;
//     value_type join(const value_type&, const value_type&) const;
//     value_type meet(const value_type&, const value_type&) const;
// and, for a bounded lattice, value_type bottom() const and value_type top() const.
// The law checkers work on finite samples of elements: on a finite lattice,
// pass all its elements and the checks are proofs.
#pragma once

#include <concepts>
#include <cstddef>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace lattice {

// =========================================================================== concepts

template <class L>
concept Poset = requires(const L& l, const typename L::value_type& a) {
    { l.leq(a, a) } -> std::convertible_to<bool>;
};

template <class L>
concept Lattice = Poset<L> && requires(const L& l, const typename L::value_type& a) {
    { l.join(a, a) } -> std::convertible_to<typename L::value_type>;
    { l.meet(a, a) } -> std::convertible_to<typename L::value_type>;
};

template <class L>
concept BoundedLattice = Lattice<L> && requires(const L& l) {
    { l.bottom() } -> std::convertible_to<typename L::value_type>;
    { l.top() } -> std::convertible_to<typename L::value_type>;
};

template <Poset L>
bool equiv(const L& l, const typename L::value_type& a, const typename L::value_type& b) {
    return l.leq(a, b) && l.leq(b, a);
}

// =========================================================================== common lattices

/// ⟨℘(U), ⊆⟩ for a finite universe U.
template <class T>
struct PowersetLattice {
    using value_type = std::set<T>;
    value_type universe;

    bool leq(const value_type& a, const value_type& b) const {
        for (const T& x : a)
            if (!b.count(x)) return false;
        return true;
    }
    value_type join(const value_type& a, const value_type& b) const {
        value_type r = a;
        r.insert(b.begin(), b.end());
        return r;
    }
    value_type meet(const value_type& a, const value_type& b) const {
        value_type r;
        for (const T& x : a)
            if (b.count(x)) r.insert(x);
        return r;
    }
    value_type bottom() const { return {}; }
    value_type top() const { return universe; }
    /// All 2^|U| subsets (for exhaustive checks on small universes).
    std::vector<value_type> elements() const {
        std::vector<T> u(universe.begin(), universe.end());
        std::vector<value_type> out;
        for (std::size_t mask = 0; mask < (std::size_t{1} << u.size()); ++mask) {
            value_type s;
            for (std::size_t k = 0; k < u.size(); ++k)
                if (mask & (std::size_t{1} << k)) s.insert(u[k]);
            out.push_back(std::move(s));
        }
        return out;
    }
};

/// The dual P^∂: the same elements, the reversed order (3.4).
template <Lattice L>
struct DualLattice {
    using value_type = typename L::value_type;
    L base;
    bool leq(const value_type& a, const value_type& b) const { return base.leq(b, a); }
    value_type join(const value_type& a, const value_type& b) const { return base.meet(a, b); }
    value_type meet(const value_type& a, const value_type& b) const { return base.join(a, b); }
    value_type bottom() const requires BoundedLattice<L> { return base.top(); }
    value_type top() const requires BoundedLattice<L> { return base.bottom(); }
};

/// P × Q with the componentwise order (3.7).
template <Lattice L1, Lattice L2>
struct ProductLattice {
    using value_type = std::pair<typename L1::value_type, typename L2::value_type>;
    L1 first;
    L2 second;
    bool leq(const value_type& a, const value_type& b) const {
        return first.leq(a.first, b.first) && second.leq(a.second, b.second);
    }
    value_type join(const value_type& a, const value_type& b) const {
        return {first.join(a.first, b.first), second.join(a.second, b.second)};
    }
    value_type meet(const value_type& a, const value_type& b) const {
        return {first.meet(a.first, b.first), second.meet(a.second, b.second)};
    }
    value_type bottom() const requires(BoundedLattice<L1> && BoundedLattice<L2>) {
        return {first.bottom(), second.bottom()};
    }
    value_type top() const requires(BoundedLattice<L1> && BoundedLattice<L2>) { return {first.top(), second.top()}; }
};

/// K → L with the pointwise order (3.9), finitely represented: a key absent from the map
/// stands for `default_value` (⊥ of L for the usual non-relational abstractions).
template <class K, BoundedLattice L>
struct PointwiseLattice {
    using value_type = std::map<K, typename L::value_type>;
    L base;
    std::set<K> keys;  ///< the domain K (finite)

    typename L::value_type at(const value_type& f, const K& k) const {
        auto it = f.find(k);
        return it == f.end() ? base.bottom() : it->second;
    }
    bool leq(const value_type& a, const value_type& b) const {
        for (const K& k : keys)
            if (!base.leq(at(a, k), at(b, k))) return false;
        return true;
    }
    value_type join(const value_type& a, const value_type& b) const { return combine(a, b, true); }
    value_type meet(const value_type& a, const value_type& b) const { return combine(a, b, false); }
    value_type bottom() const { return {}; }
    value_type top() const {
        value_type r;
        for (const K& k : keys) r[k] = base.top();
        return r;
    }

private:
    value_type combine(const value_type& a, const value_type& b, bool is_join) const {
        value_type r;
        for (const K& k : keys) {
            auto v = is_join ? base.join(at(a, k), at(b, k)) : base.meet(at(a, k), at(b, k));
            if (!equiv(base, v, base.bottom())) r[k] = v;
        }
        return r;
    }
};

// =========================================================================== law checkers

/// The outcome of a law check: ok, or the first counterexample found.
struct Check {
    bool ok = true;
    std::string counterexample;
    explicit operator bool() const noexcept { return ok; }
    Check& fail(std::string why) {
        if (ok) {
            ok = false;
            counterexample = std::move(why);
        }
        return *this;
    }
};

/// po1 reflexivity, po2 antisymmetry (w.r.t. ==), po3 transitivity, on the samples.
template <Poset L>
Check check_partial_order(const L& l, const std::vector<typename L::value_type>& xs) {
    Check c;
    for (std::size_t i = 0; i < xs.size(); ++i) {
        if (!l.leq(xs[i], xs[i])) c.fail("po1: x ≤ x fails for sample " + std::to_string(i));
        for (std::size_t j = 0; j < xs.size(); ++j) {
            if (l.leq(xs[i], xs[j]) && l.leq(xs[j], xs[i]) && !(xs[i] == xs[j]))
                c.fail("po2: samples " + std::to_string(i) + ", " + std::to_string(j));
            for (std::size_t k = 0; k < xs.size(); ++k)
                if (l.leq(xs[i], xs[j]) && l.leq(xs[j], xs[k]) && !l.leq(xs[i], xs[k]))
                    c.fail("po3: samples " + std::to_string(i) + ", " + std::to_string(j) + ", " + std::to_string(k));
        }
    }
    return c;
}

/// x ∨ y is the least upper bound and x ∧ y the greatest lower bound, among the samples.
template <Lattice L>
Check check_lattice(const L& l, const std::vector<typename L::value_type>& xs) {
    Check c = check_partial_order(l, xs);
    for (std::size_t i = 0; i < xs.size(); ++i)
        for (std::size_t j = 0; j < xs.size(); ++j) {
            const auto j_ = l.join(xs[i], xs[j]);
            const auto m_ = l.meet(xs[i], xs[j]);
            if (!l.leq(xs[i], j_) || !l.leq(xs[j], j_)) c.fail("join is not an upper bound");
            if (!l.leq(m_, xs[i]) || !l.leq(m_, xs[j])) c.fail("meet is not a lower bound");
            for (const auto& z : xs) {
                if (l.leq(xs[i], z) && l.leq(xs[j], z) && !l.leq(j_, z)) c.fail("join is not least");
                if (l.leq(z, xs[i]) && l.leq(z, xs[j]) && !l.leq(z, m_)) c.fail("meet is not greatest");
            }
        }
    return c;
}

/// x ≤ y ⇒ f(x) ≤ f(y) on the samples (3.8).
template <Poset LP, Poset LQ, class F>
Check check_monotone(const LP& p, const LQ& q, F f, const std::vector<typename LP::value_type>& xs) {
    Check c;
    for (const auto& x : xs)
        for (const auto& y : xs)
            if (p.leq(x, y) && !q.leq(f(x), f(y))) c.fail("not monotone");
    return c;
}

/// clo1 x ≤ c(x), clo2 monotone, clo3 c(c(x)) = c(x)  (5.7).
template <Poset L, class C>
Check check_closure(const L& l, C c, const std::vector<typename L::value_type>& xs) {
    Check r = check_monotone(l, l, c, xs);
    for (const auto& x : xs) {
        if (!l.leq(x, c(x))) r.fail("clo1: x ≤ c(x) fails");
        if (!equiv(l, c(c(x)), c(x))) r.fail("clo3: c(c(x)) ≠ c(x)");
    }
    return r;
}

/// Interior (dual closure) operator: i(x) ≤ x, monotone, idempotent.
template <Poset L, class I>
Check check_interior(const L& l, I i, const std::vector<typename L::value_type>& xs) {
    Check r = check_monotone(l, l, i, xs);
    for (const auto& x : xs) {
        if (!l.leq(i(x), x)) r.fail("i(x) ≤ x fails");
        if (!equiv(l, i(i(x)), i(x))) r.fail("i(i(x)) ≠ i(x)");
    }
    return r;
}

// =========================================================================== Galois connections

/// A pair of maps F: P → Q (lower adjoint, α) and G: Q → P (upper adjoint, γ).
/// Whether it is a Galois connection is checked by check_galois.
template <Lattice LP, Lattice LQ>
struct GaloisConnection {
    using P = typename LP::value_type;
    using Q = typename LQ::value_type;
    LP p_lattice;
    LQ q_lattice;
    std::function<Q(const P&)> lower;  ///< F, α
    std::function<P(const Q&)> upper;  ///< G, γ

    /// GF: a closure operator on P (7.1).
    P closure(const P& p) const { return upper(lower(p)); }
    /// FG: an interior operator on Q.
    Q interior(const Q& q) const { return lower(upper(q)); }
    /// The best abstract counterpart of f: P → P, i.e. F ∘ f ∘ G.
    template <class Fn>
    std::function<Q(const Q&)> best_transformer(Fn f) const {
        auto self = *this;
        return [self, f](const Q& q) { return self.lower(f(self.upper(q))); };
    }
};

/// Everything 6.1–6.12 says about a Galois connection, checked on samples.
struct GaloisReport {
    Check gal;          ///< F(p) ≤ q ⇔ p ≤ G(q)
    Check gal1;         ///< p ≤ GF(p) and FG(q) ≤ q
    Check gal2;         ///< F and G monotone
    Check gal3;         ///< FGF = F and GFG = G
    Check joins_meets;  ///< F(p ∨ p') = F(p) ∨ F(p'), G(q ∧ q') = G(q) ∧ G(q')
    Check closure;      ///< GF is a closure operator, FG an interior operator
    bool ok() const { return gal && gal1 && gal2 && gal3 && joins_meets && closure; }
    std::string summary() const {
        std::ostringstream os;
        auto line = [&](const char* n, const Check& c) {
            os << n << ": " << (c ? "ok" : "FAILS (" + c.counterexample + ")") << '\n';
        };
        line("Gal", gal);
        line("Gal1", gal1);
        line("Gal2", gal2);
        line("Gal3", gal3);
        line("F preserves joins, G preserves meets", joins_meets);
        line("GF closure, FG interior", closure);
        return os.str();
    }
};

template <Lattice LP, Lattice LQ>
GaloisReport check_galois(const GaloisConnection<LP, LQ>& g, const std::vector<typename LP::value_type>& ps,
                          const std::vector<typename LQ::value_type>& qs) {
    const LP& P = g.p_lattice;
    const LQ& Q = g.q_lattice;
    GaloisReport r;
    for (std::size_t i = 0; i < ps.size(); ++i)
        for (std::size_t j = 0; j < qs.size(); ++j)
            if (Q.leq(g.lower(ps[i]), qs[j]) != P.leq(ps[i], g.upper(qs[j])))
                r.gal.fail("F(p" + std::to_string(i) + ") ≤ q" + std::to_string(j) + " differs from p ≤ G(q)");
    for (const auto& p : ps) {
        if (!P.leq(p, g.closure(p))) r.gal1.fail("p ≤ GF(p) fails");
        if (!equiv(Q, g.lower(g.closure(p)), g.lower(p))) r.gal3.fail("FGF ≠ F");
    }
    for (const auto& q : qs) {
        if (!Q.leq(g.interior(q), q)) r.gal1.fail("FG(q) ≤ q fails");
        if (!equiv(P, g.upper(g.interior(q)), g.upper(q))) r.gal3.fail("GFG ≠ G");
    }
    if (!check_monotone(P, Q, g.lower, ps)) r.gal2.fail("F is not monotone");
    if (!check_monotone(Q, P, g.upper, qs)) r.gal2.fail("G is not monotone");
    for (const auto& a : ps)
        for (const auto& b : ps)
            if (!equiv(Q, g.lower(P.join(a, b)), Q.join(g.lower(a), g.lower(b)))) r.joins_meets.fail("F(p ∨ p') ≠ F(p) ∨ F(p')");
    for (const auto& a : qs)
        for (const auto& b : qs)
            if (!equiv(P, g.upper(Q.meet(a, b)), P.meet(g.upper(a), g.upper(b)))) r.joins_meets.fail("G(q ∧ q') ≠ G(q) ∧ G(q')");
    if (auto c = check_closure(P, [&](const auto& p) { return g.closure(p); }, ps); !c) r.closure.fail("GF: " + c.counterexample);
    if (auto c = check_interior(Q, [&](const auto& q) { return g.interior(q); }, qs); !c) r.closure.fail("FG: " + c.counterexample);
    return r;
}

/// Galois insertion (retraction, 6.12): FG = id_Q, i.e. no two abstract elements mean the same.
template <Lattice LP, Lattice LQ>
Check check_insertion(const GaloisConnection<LP, LQ>& g, const std::vector<typename LQ::value_type>& qs) {
    Check c;
    for (const auto& q : qs)
        if (!equiv(g.q_lattice, g.interior(q), q)) c.fail("FG(q) ≠ q");
    return c;
}

/// The upper adjoint determined by F (6.11): G(q) = max{p : F(p) ≤ q}, over the finite set `ps`
/// (all elements of a finite P). Returns nullopt for a q where that maximum does not exist,
/// which means F has no upper adjoint.
template <BoundedLattice LP, Lattice LQ>
std::optional<std::function<typename LP::value_type(const typename LQ::value_type&)>> upper_adjoint(
    const LP& P, const LQ& Q, std::function<typename LQ::value_type(const typename LP::value_type&)> F,
    const std::vector<typename LP::value_type>& ps, const std::vector<typename LQ::value_type>& qs) {
    std::vector<std::pair<typename LQ::value_type, typename LP::value_type>> table;
    for (const auto& q : qs) {
        auto best = P.bottom();
        for (const auto& p : ps)
            if (Q.leq(F(p), q)) best = P.join(best, p);
        if (!Q.leq(F(best), q)) return std::nullopt;  // the join of the candidates is not one: no max
        table.emplace_back(q, best);
    }
    return [P, Q, table](const typename LQ::value_type& q) {
        for (const auto& [k, v] : table)
            if (equiv(Q, k, q)) return v;
        return P.top();
    };
}

/// The lower adjoint determined by G (6.11): F(p) = min{q : p ≤ G(q)}, over the finite set `qs`.
template <Lattice LP, BoundedLattice LQ>
std::optional<std::function<typename LQ::value_type(const typename LP::value_type&)>> lower_adjoint(
    const LP& P, const LQ& Q, std::function<typename LP::value_type(const typename LQ::value_type&)> G,
    const std::vector<typename LP::value_type>& ps, const std::vector<typename LQ::value_type>& qs) {
    std::vector<std::pair<typename LP::value_type, typename LQ::value_type>> table;
    for (const auto& p : ps) {
        auto best = Q.top();
        for (const auto& q : qs)
            if (P.leq(p, G(q))) best = Q.meet(best, q);
        if (!P.leq(p, G(best))) return std::nullopt;
        table.emplace_back(p, best);
    }
    return [P, Q, table](const typename LP::value_type& p) {
        for (const auto& [k, v] : table)
            if (equiv(P, k, p)) return v;
        return Q.bottom();
    };
}

/// Composition (6.1): from F1 ⊣ G1 : P ⇄ Q and F2 ⊣ G2 : Q ⇄ R, the connection F2F1 ⊣ G1G2 : P ⇄ R.
template <Lattice LP, Lattice LQ, Lattice LR>
GaloisConnection<LP, LR> compose(const GaloisConnection<LP, LQ>& a, const GaloisConnection<LQ, LR>& b) {
    return {a.p_lattice, b.q_lattice, [a, b](const typename LP::value_type& p) { return b.lower(a.lower(p)); },
            [a, b](const typename LR::value_type& r) { return a.upper(b.upper(r)); }};
}

/// Product of two connections, componentwise: P1 × P2 ⇄ Q1 × Q2.
template <Lattice LP1, Lattice LQ1, Lattice LP2, Lattice LQ2>
GaloisConnection<ProductLattice<LP1, LP2>, ProductLattice<LQ1, LQ2>> product(const GaloisConnection<LP1, LQ1>& a,
                                                                              const GaloisConnection<LP2, LQ2>& b) {
    using PP = ProductLattice<LP1, LP2>;
    using QQ = ProductLattice<LQ1, LQ2>;
    return {PP{a.p_lattice, b.p_lattice}, QQ{a.q_lattice, b.q_lattice},
            [a, b](const typename PP::value_type& p) { return std::pair{a.lower(p.first), b.lower(p.second)}; },
            [a, b](const typename QQ::value_type& q) { return std::pair{a.upper(q.first), b.upper(q.second)}; }};
}

/// Method II (6.6): a relation R ⊆ G × M induces the Galois connection between ⟨℘(G), ⊆⟩ and ⟨℘(M), ⊆⟩
///   F_R(A) = {m : ∃a ∈ A. a R m}      G_R(B) = {g : ∀m. g R m ⇒ m ∈ B}.
template <class Gt, class Mt, class Rel>
GaloisConnection<PowersetLattice<Gt>, PowersetLattice<Mt>> from_relation(const std::set<Gt>& G, const std::set<Mt>& M, Rel r) {
    return {PowersetLattice<Gt>{G}, PowersetLattice<Mt>{M},
            [M, r](const std::set<Gt>& A) {
                std::set<Mt> out;
                for (const Mt& m : M)
                    for (const Gt& a : A)
                        if (r(a, m)) {
                            out.insert(m);
                            break;
                        }
                return out;
            },
            [G, M, r](const std::set<Mt>& B) {
                std::set<Gt> out;
                for (const Gt& g : G) {
                    bool all = true;
                    for (const Mt& m : M)
                        if (r(g, m) && !B.count(m)) {
                            all = false;
                            break;
                        }
                    if (all) out.insert(g);
                }
                return out;
            }};
}

// =========================================================================== fixpoints

template <class T>
struct Fixpoint {
    T value;
    std::size_t iterations = 0;  ///< applications of f (and of widening / narrowing)
    bool converged = false;
};

/// Kleene iteration x0 = start (⊥ by default), x_{k+1} = f(x_k), until x_{k+1} ≤ x_k.
/// For a monotone f on a lattice of finite height this reaches lfp f.
template <BoundedLattice L, class F>
Fixpoint<typename L::value_type> lfp(const L& l, F f, std::size_t max_iterations = 100000) {
    Fixpoint<typename L::value_type> r{l.bottom(), 0, false};
    for (; r.iterations < max_iterations; ++r.iterations) {
        auto next = f(r.value);
        if (l.leq(next, r.value)) {
            r.converged = true;
            return r;
        }
        r.value = l.join(r.value, next);
    }
    return r;
}

/// The dual: iteration from ⊤ down to gfp f.
template <BoundedLattice L, class F>
Fixpoint<typename L::value_type> gfp(const L& l, F f, std::size_t max_iterations = 100000) {
    Fixpoint<typename L::value_type> r{l.top(), 0, false};
    for (; r.iterations < max_iterations; ++r.iterations) {
        auto next = f(r.value);
        if (l.leq(r.value, next)) {
            r.converged = true;
            return r;
        }
        r.value = l.meet(r.value, next);
    }
    return r;
}

/// Knaster–Tarski: lfp f = ⋀{x : f(x) ≤ x}, computed over all the elements of a finite lattice.
template <BoundedLattice L, class F>
typename L::value_type lfp_tarski(const L& l, F f, const std::vector<typename L::value_type>& all) {
    auto r = l.top();
    for (const auto& x : all)
        if (l.leq(f(x), x)) r = l.meet(r, x);
    return r;
}

/// Ascending iteration with widening (after `delay` plain joins), then `narrowing_steps`
/// descending iterations with narrowing: a post-fixpoint of f, i.e. an over-approximation
/// of lfp f, also on lattices of infinite height.
template <BoundedLattice L, class F, class Widen, class Narrow>
Fixpoint<typename L::value_type> lfp_widening(const L& l, F f, Widen widen, Narrow narrow, std::size_t delay = 3,
                                              std::size_t narrowing_steps = 2, std::size_t max_iterations = 100000) {
    Fixpoint<typename L::value_type> r{l.bottom(), 0, false};
    for (; r.iterations < max_iterations; ++r.iterations) {
        auto next = f(r.value);
        if (l.leq(next, r.value)) {
            r.converged = true;
            break;
        }
        r.value = r.iterations < delay ? l.join(r.value, next) : widen(r.value, l.join(r.value, next));
    }
    for (std::size_t k = 0; r.converged && k < narrowing_steps; ++k, ++r.iterations) {
        auto next = narrow(r.value, f(r.value));
        if (equiv(l, next, r.value)) break;
        r.value = next;
    }
    return r;
}

}  // namespace lattice
