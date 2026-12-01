// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Pretty printing, close to the notation declared in dataflow.ma:
//   expr    Var 1, Nat 2, (Var 1 + Nat 2)
//   bexpr   ⊤, ⊥, ¬b, (a ∧ b), (a ∨ b), (x ≥ y), (x ≤ y)
//   stm     x <- e, skip, (s1; s2), (se b allora s1 altri s2), (While b do s done)
//   idxstm  ⌊x <- e⌋^l, ⌊skip⌋^l, (s1 ;; s2), (se ⌊b⌋^l allora …), (While ⌊b⌋^l do s done)
//   asset   ⌈x <- e⌉^l, ⌈b⌉^l, ⌈skip⌉^l
//   lists   [a; b; c]     pairs 〈a,b〉     LabelExt  n or ?
#pragma once

#include <ostream>
#include <set>
#include <sstream>
#include <string>

#include "mdf/analyses.hpp"

namespace mdf {

std::ostream& operator<<(std::ostream& os, Aop op);
std::ostream& operator<<(std::ostream& os, Bop op);
std::ostream& operator<<(std::ostream& os, Rop op);
/// ">=", "<=", "<", ">", "==", "!=".
const char* rop_source(Rop op) noexcept;
std::ostream& operator<<(std::ostream& os, const Expr& e);
std::ostream& operator<<(std::ostream& os, const BExpr& b);
std::ostream& operator<<(std::ostream& os, const Stm& s);
std::ostream& operator<<(std::ostream& os, const IdxStm& s);
std::ostream& operator<<(std::ostream& os, const Block& b);
std::ostream& operator<<(std::ostream& os, const LabelExt& l);

/// Source-like rendering: x1+x4, (x1+x4)*(x2-x1), x1/(7/2), sqrt(x1), -x2, x1^x2, pi, x2>=x1, !(b), b&&c.
std::string to_source(const Expr& e);
std::string to_source(const BExpr& b);

template <class A>
std::ostream& operator<<(std::ostream& os, const List<A>& l);
template <class A>
std::ostream& operator<<(std::ostream& os, const std::set<A>& s);

template <class A, class B>
std::ostream& operator<<(std::ostream& os, const std::pair<A, B>& p) {
    return os << "〈" << p.first << ',' << p.second << "〉";
}

template <class A>
std::ostream& operator<<(std::ostream& os, const List<A>& l) {
    os << '[';
    for (std::size_t k = 0; k < l.size(); ++k) os << (k ? "; " : "") << l[k];
    return os << ']';
}

/// Sets (used by mdf::fixed and to_set) print as {a, b, c}.
template <class A>
std::ostream& operator<<(std::ostream& os, const std::set<A>& s) {
    os << '{';
    bool first = true;
    for (const A& x : s) {
        os << (first ? "" : ", ") << x;
        first = false;
    }
    return os << '}';
}

template <class T>
std::string show(const T& x) {
    std::ostringstream os;
    os << x;
    return os.str();
}

/// One line per label: "  l: entry=[…] exit=[…]".
template <class A>
void print_state(std::ostream& os, const State<A>& st) {
    for (std::size_t l = 0; l < st.size(); ++l)
        os << "  " << l << ": entry=" << st[l].first << " exit=" << st[l].second << '\n';
}

/// The result of approx_XY: every iterate, headed "iteration k:".
template <class A>
void print_approx(std::ostream& os, const List<State<A>>& approx) {
    for (std::size_t k = 0; k < approx.size(); ++k) {
        os << "iteration " << k << ":\n";
        print_state(os, approx[k]);
    }
}

/// A mdf::fixed::Solution (anything indexed by label with .entry / .exit sets).
template <class Sol>
void print_solution(std::ostream& os, const Sol& s) {
    for (std::size_t l = 0; l < s.size(); ++l)
        os << "  " << l << ": entry=" << s[l].entry << " exit=" << s[l].exit << '\n';
}

}  // namespace mdf
