// formallogic -- LTLf over finite traces, in negation normal form, with atoms
// that are indices into a vector of arguments (activities with an optional data
// condition: LTLf modulo theories when the conditions are linear constraints).
// The Declare templates as LTLf (Bergami, GRADES-NDA 2023, Table 1), and
// Poly-DECLARE's reading of the precedences.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <cstddef>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace spec::ltlf {

/// LTLf in negation normal form: X is the strong next (a next position exists), X̃ the weak one
/// (no next position, or φ there); U and R as usual, on finite traces.
struct Ltl {
    enum class K { tt, ff, prop, nprop, conj, disj, next, wnext, until, release };
    K k = K::tt;
    std::size_t p = 0;  ///< prop, nprop: the atom
    std::vector<Ltl> kids;
    bool operator==(const Ltl&) const = default;
};

inline Ltl tt_() { return Ltl{Ltl::K::tt, 0, {}}; }
inline Ltl ff_() { return Ltl{Ltl::K::ff, 0, {}}; }
inline Ltl prop(std::size_t i) { return Ltl{Ltl::K::prop, i, {}}; }
inline Ltl nprop(std::size_t i) { return Ltl{Ltl::K::nprop, i, {}}; }
inline Ltl conj(Ltl a, Ltl b) { return Ltl{Ltl::K::conj, 0, {std::move(a), std::move(b)}}; }
inline Ltl disj(Ltl a, Ltl b) { return Ltl{Ltl::K::disj, 0, {std::move(a), std::move(b)}}; }
inline Ltl next(Ltl a) { return Ltl{Ltl::K::next, 0, {std::move(a)}}; }
inline Ltl wnext(Ltl a) { return Ltl{Ltl::K::wnext, 0, {std::move(a)}}; }
inline Ltl until(Ltl a, Ltl b) { return Ltl{Ltl::K::until, 0, {std::move(a), std::move(b)}}; }
inline Ltl release(Ltl a, Ltl b) { return Ltl{Ltl::K::release, 0, {std::move(a), std::move(b)}}; }

/// ¬φ, pushed to the atoms (X and X̃, U and R are dual)
inline Ltl neg(const Ltl& a) {
    switch (a.k) {
        case Ltl::K::tt: return ff_();
        case Ltl::K::ff: return tt_();
        case Ltl::K::prop: return nprop(a.p);
        case Ltl::K::nprop: return prop(a.p);
        case Ltl::K::conj: return disj(neg(a.kids[0]), neg(a.kids[1]));
        case Ltl::K::disj: return conj(neg(a.kids[0]), neg(a.kids[1]));
        case Ltl::K::next: return wnext(neg(a.kids[0]));
        case Ltl::K::wnext: return next(neg(a.kids[0]));
        case Ltl::K::until: return release(neg(a.kids[0]), neg(a.kids[1]));
        case Ltl::K::release: return until(neg(a.kids[0]), neg(a.kids[1]));
    }
    return tt_();
}
inline Ltl F(Ltl a) { return until(tt_(), std::move(a)); }
inline Ltl G(Ltl a) { return release(ff_(), std::move(a)); }
inline Ltl W(Ltl a, Ltl b) { return release(b, disj(a, b)); }  // a W b = b R (a ∨ b)
inline Ltl imp(const Ltl& a, Ltl b) { return disj(neg(a), std::move(b)); }
inline Ltl iff(const Ltl& a, const Ltl& b) { return conj(imp(a, b), imp(b, a)); }

inline Ltl existence(std::size_t n, std::size_t a = 0) {
    return n <= 1 ? F(prop(a)) : F(conj(prop(a), next(existence(n - 1, a))));
}

/// The LTLf of each template (A = argument 0, B = argument 1).  Polyadic
/// (Poly-DECLARE): a step may have several constituents, and a B together
/// with the first A does not count as after it -- the precedences require
/// the A strictly before (¬B W (A ∧ ¬B)).
inline Ltl declare(const std::string& t, std::size_t n, bool polyadic) {
    const Ltl A = prop(0), B = prop(1);
    const Ltl first = polyadic ? conj(A, neg(B)) : A;  // what releases a precedence
    if (t == "Init") return A;
    if (t == "End") return F(conj(A, next(wnext(ff_()))));  // the last step is A
    if (t == "Existence") return existence(n);
    if (t == "Absence") return neg(existence(n));
    if (t == "Exactly") return conj(existence(n), neg(existence(n + 1)));
    if (t == "Precedence") return W(neg(B), first);          // no B before an A
    if (t == "ChainPrecedence") return G(imp(next(A), B));   // an A is immediately preceded by a B
    if (t == "Response") return G(imp(A, F(B)));
    if (t == "ChainResponse") return G(imp(A, next(B)));
    if (t == "RespExistence") return imp(F(A), F(B));
    if (t == "CoExistence") return conj(imp(F(A), F(B)), imp(F(B), F(A)));
    if (t == "Succession") return conj(W(neg(B), first), G(imp(A, F(B))));
    if (t == "ChainSuccession") return G(iff(A, next(B)));
    if (t == "AltResponse") return G(imp(A, next(until(neg(A), B))));
    // every B preceded by an A, with no other B between: (¬B W A) ∧ G(B → X̃(¬B W A)); the weak next
    // lets a B be the last step (a precedence never asks for more steps)
    if (t == "AltPrecedence") return conj(W(neg(B), first), G(imp(B, wnext(W(neg(B), first)))));
    if (t == "Choice") return disj(F(A), F(B));
    if (t == "ExclChoice") return conj(disj(F(A), F(B)), neg(conj(F(A), F(B))));
    if (t == "NotCoExistence") return neg(conj(F(A), F(B)));
    if (t == "NotSuccession") return G(imp(A, neg(F(B))));
    throw std::invalid_argument("unknown Declare template " + t);
}

/// φ with its atoms renamed: atom i becomes to[i]
inline Ltl rename(const Ltl& f, const std::vector<std::size_t>& to) {
    Ltl g = f;
    if (g.k == Ltl::K::prop || g.k == Ltl::K::nprop) g.p = to.at(g.p);
    for (auto& k : g.kids) k = rename(k, to);
    return g;
}

/// the formula, with atom i written names[i]
inline std::string to_string(const Ltl& f, const std::vector<std::string>& names) {
    auto atom = [&](std::size_t i) { return i < names.size() ? names[i] : "p" + std::to_string(i); };
    switch (f.k) {
        case Ltl::K::tt: return "true";
        case Ltl::K::ff: return "false";
        case Ltl::K::prop: return atom(f.p);
        case Ltl::K::nprop: return "!" + atom(f.p);
        case Ltl::K::conj: return "(" + to_string(f.kids[0], names) + " & " + to_string(f.kids[1], names) + ")";
        case Ltl::K::disj: return "(" + to_string(f.kids[0], names) + " | " + to_string(f.kids[1], names) + ")";
        case Ltl::K::next: return "X " + to_string(f.kids[0], names);
        case Ltl::K::wnext: return "WX " + to_string(f.kids[0], names);
        case Ltl::K::until:
            if (f.kids[0].k == Ltl::K::tt) return "F " + to_string(f.kids[1], names);
            return "(" + to_string(f.kids[0], names) + " U " + to_string(f.kids[1], names) + ")";
        case Ltl::K::release:
            if (f.kids[0].k == Ltl::K::ff) return "G " + to_string(f.kids[1], names);
            return "(" + to_string(f.kids[0], names) + " R " + to_string(f.kids[1], names) + ")";
    }
    return "?";
}

}  // namespace spec::ltlf
