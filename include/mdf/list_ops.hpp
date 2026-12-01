// Matita Dataflow Library -- C++ port
// Original Matita code: Giacomo Bergami (c) 2013. GNU GPL v3 or later (see COPYING).
//
// Port of the generic list helpers at the top of dataflow/dataflow.ma
// (memf, intersect, union, difference, meta_funb, meta_fun, Intersect, Union)
// and of the few Matita standard-library functions the library relies on
// (make_list, nth_opt, natural subtraction).
//
// Matita `list A` is ported as std::vector<A>.  The "set" operations below are
// *list* operations parameterised by an explicit equality function, exactly as
// in Matita: they keep the list order and call the equality with the same
// argument order as the original.  That matters because some of the original
// equality functions (expr_e) are not symmetric.
#pragma once

#include <cstdint>
#include <functional>
#include <optional>
#include <set>
#include <utility>
#include <vector>

namespace mdf {

/// Matita `nat`.
using nat = std::uint64_t;

/// Matita `list A`.
template <class A>
using List = std::vector<A>;

/// Equality predicate `A → A → bool` as passed around in the Matita code.
template <class A>
using Eq = std::function<bool(const A&, const A&)>;

/// Matita natural subtraction (truncated: n - m = 0 when m ≥ n).
constexpr nat minus(nat n, nat m) noexcept { return n > m ? n - m : 0; }

/// Matita `eqb` on naturals.
constexpr bool eqb(nat a, nat b) noexcept { return a == b; }

/// basics/lists/list.ma `make_list A a n`: n copies of a.
template <class A>
List<A> make_list(const A& a, nat n) {
    return List<A>(static_cast<std::size_t>(n), a);
}

/// framework.ma `make_len_n n` = [0; 1; ...; n] (n + 1 elements).
List<nat> make_len_n(nat n);

/// basics/lists/list.ma `nth_opt A n l`.
template <class A>
std::optional<std::reference_wrapper<const A>> nth_opt(nat n, const List<A>& l) {
    if (n < l.size()) return std::cref(l[static_cast<std::size_t>(n)]);
    return std::nullopt;
}

/// `memf A f l n`: true iff f(a, n) holds for some a in l (note the argument order).
template <class A, class F>
bool memf(const F& f, const List<A>& l, const A& n) {
    for (const A& a : l)
        if (f(a, n)) return true;
    return false;
}

/// `intersect A f l m`: elements of l (in order, duplicates kept) that are in m.
template <class A, class F>
List<A> intersect(const F& f, const List<A>& l, const List<A>& m) {
    List<A> out;
    for (const A& a : l)
        if (memf(f, m, a)) out.push_back(a);
    return out;
}

/// `union A f l cup`: elements of l not in cup (in order), followed by cup.
template <class A, class F>
List<A> union_(const F& f, const List<A>& l, const List<A>& cup) {
    List<A> out;
    out.reserve(l.size() + cup.size());
    for (const A& a : l)
        if (!memf(f, cup, a)) out.push_back(a);
    out.insert(out.end(), cup.begin(), cup.end());
    return out;
}

/// `difference A f l diff`: elements of l (in order) not in diff.
template <class A, class F>
List<A> difference(const F& f, const List<A>& l, const List<A>& diff) {
    List<A> out;
    for (const A& a : l)
        if (!memf(f, diff, a)) out.push_back(a);
    return out;
}

/// Binary list operation used by meta_fun (`intersect A f` or `union A f`).
template <class A>
using BinOp = std::function<List<A>(const List<A>&, const List<A>&)>;

/// `meta_funb A f acc l fun`, reproduced literally:
///
///   nil      ⇒ nil
///   a :: b   ⇒ if |hd b []| = 0 then fun acc a
///               else meta_funb (intersect a acc) b fun
///
/// i.e. the fold always *intersects* the intermediate lists, applies `fun`
/// only on the last step, and stops as soon as the next list is empty.
template <class A, class F>
List<A> meta_funb(const F& f, List<A> acc, const List<List<A>>& l, std::size_t from,
                  const BinOp<A>& fun) {
    for (std::size_t k = from; k < l.size(); ++k) {
        const List<A>& a = l[k];
        const bool next_is_empty = (k + 1 >= l.size()) || l[k + 1].empty();
        if (next_is_empty) return fun(acc, a);
        acc = intersect(f, a, acc);
    }
    return {};
}

/// `meta_fun A f l fun`.
template <class A, class F>
List<A> meta_fun(const F& f, const List<List<A>>& l, const BinOp<A>& fun) {
    if (l.size() == 1) return l.front();
    List<A> head = l.empty() ? List<A>{} : l.front();
    return meta_funb(f, std::move(head), l, 1, fun);
}

/// `Intersect A f l` (the ⊓ of the must-analyses).
template <class A>
List<A> Intersect(const Eq<A>& f, const List<List<A>>& l) {
    BinOp<A> op = [&f](const List<A>& x, const List<A>& y) { return intersect(f, x, y); };
    return meta_fun(f, l, op);
}

/// `Union A f l` (the ⊔ of the may-analyses).
template <class A>
List<A> Union(const Eq<A>& f, const List<List<A>>& l) {
    BinOp<A> op = [&f](const List<A>& x, const List<A>& y) { return union_(f, x, y); };
    return meta_fun(f, l, op);
}

/// Convenience (not in the original): view a result list as an ordered set,
/// using the element type's structural ordering.  Use it to inspect or compare
/// results; the analyses themselves always work on lists, like Matita.
template <class A>
std::set<A> to_set(const List<A>& l) {
    return std::set<A>(l.begin(), l.end());
}

}  // namespace mdf
