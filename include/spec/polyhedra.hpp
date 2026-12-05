// formallogic -- convex polyhedra over named rational variables (the
// H-representation: a conjunction of linear constraints Σ aᵢxᵢ + c ≤ 0 or
// < 0), the abstract domain for the data conditions of the specification
// graph.  The Galois connection is the usual one: α maps a set of stores to
// the least polyhedron containing it, γ a polyhedron to its points; for the
// conditions the graph uses (conjunctions of linear constraints, after
// splitting negations and disjunctions into convex pieces) α∘γ is exact.
//
// The operations are those of the transformers:
//   post(P, W, C) = (∃W. P) ∧ C       a step writes the variables W, then its condition C holds
//   pre(Q, W, C)  = ∃W. (C ∧ Q)       what must hold before such a step for Q to hold after it
// (the backward one is the adjoint used to generate code), with Fourier-Motzkin
// elimination for ∃ and for emptiness, exactly, on rationals.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "mdf/numeric.hpp"
#include "spec/spec.hpp"

namespace spec::poly {

using Q = mdf::Rational;

/// Σ coef[x]·x + constant.
struct Linear {
    std::map<std::string, Q> coef;
    Q constant;
    std::string to_string() const;
    friend bool operator==(const Linear&, const Linear&) = default;
    std::size_t hash() const noexcept;
};

/// e ≤ 0, or e < 0 (strict).
struct Constraint {
    Linear e;
    bool strict = false;
    std::string to_string() const;
    friend bool operator==(const Constraint&, const Constraint&) = default;
    std::size_t hash() const noexcept;
};

class Polyhedron {
public:
    static Polyhedron top() { return Polyhedron(); }
    static Polyhedron bottom();
    Polyhedron() = default;
    explicit Polyhedron(std::vector<Constraint> cs);

    bool empty() const;
    Polyhedron meet(const Polyhedron& o) const;
    /// ∃vars: the variables become unconstrained.
    Polyhedron forget(const std::set<std::string>& vars) const;
    /// o ⊆ this.
    bool includes(const Polyhedron& o) const;
    /// A point, preferring integers; nullopt if empty.
    std::optional<std::map<std::string, Q>> point() const;
    std::set<std::string> vars() const;
    const std::vector<Constraint>& constraints() const noexcept { return cs_; }
    /// A canonical text: equal polyhedra written the same way (after normalisation and
    /// removal of the redundant constraints).  For printing: to compare or hash, == and hash().
    std::string key() const;
    /// equal constraint sets (canonical after normalisation: equal polyhedra compare equal)
    friend bool operator==(const Polyhedron&, const Polyhedron&) = default;
    std::size_t hash() const noexcept;
    std::string to_string() const;

private:
    std::vector<Constraint> cs_;
    bool bottom_ = false;
    void normalise();
};

/// The linear form of an expression (variables by Target::to_string); nullopt if not linear.
std::optional<Linear> linear(const Expr& e);

/// A condition (or its negation) as a union of convex pieces (the empty ones dropped);
/// nullopt if some comparison is not linear.
std::optional<std::vector<Polyhedron>> pieces(const Cond& c, bool positive = true);

Polyhedron post(const Polyhedron& p, const std::set<std::string>& writes, const Polyhedron& c);
Polyhedron pre(const Polyhedron& q, const std::set<std::string>& writes, const Polyhedron& c);

}  // namespace spec::poly

template <> struct std::hash<spec::poly::Linear> {
    std::size_t operator()(const spec::poly::Linear& l) const noexcept { return l.hash(); }
};
template <> struct std::hash<spec::poly::Constraint> {
    std::size_t operator()(const spec::poly::Constraint& c) const noexcept { return c.hash(); }
};
template <> struct std::hash<spec::poly::Polyhedron> {
    std::size_t operator()(const spec::poly::Polyhedron& p) const noexcept { return p.hash(); }
};
