// formallogic -- the kernel of Matita (include/matita/kernel.hpp), ported from Matita 0.99.3's
// components/ng_kernel.  The OCaml functions keep their names, their order and their comments
// where they say something the code does not; a "(Matita: …)" note marks the few places where
// the port departs from the original, and why.
// GNU GPL v3 or later (see COPYING); ported from Matita, GNU GPL v2 or later.
#include "matita/kernel.hpp"

#include <algorithm>
#include <cctype>
#include <climits>
#include <sstream>
#include <unordered_map>

namespace matita {

// ================================================================ URIs, terms (NCic, NUri)

namespace {
struct Uris {
    std::unordered_map<std::string, Uri> ids;
    std::vector<std::string> names;
};
Uris& uris() {
    static Uris u;
    return u;
}
}  // namespace

Uri uri_of_string(const std::string& s) {
    auto& u = uris();
    if (auto it = u.ids.find(s); it != u.ids.end()) return it->second;
    u.names.push_back(s);
    return u.ids[s] = static_cast<Uri>(u.names.size() - 1);
}
const std::string& string_of_uri(Uri u) { return uris().names.at(static_cast<std::size_t>(u)); }

namespace {
std::string name_of_uri(Uri u) {
    const std::string& s = string_of_uri(u);
    const auto slash = s.rfind('/');
    std::string b = slash == std::string::npos ? s : s.substr(slash + 1);
    const auto dot = b.find('.');
    return dot == std::string::npos ? b : b.substr(0, dot);
}
T mk(Term t) { return std::make_shared<const Term>(std::move(t)); }
}  // namespace

T rel(int n) {
    Term t;
    t.k = Term::K::Rel;
    t.n = n;
    return mk(std::move(t));
}
T appl(std::vector<T> l) {
    Term t;
    t.k = Term::K::Appl;
    t.args = std::move(l);
    return mk(std::move(t));
}
T prod(std::string n, T s, T b) {
    Term t;
    t.k = Term::K::Prod;
    t.name = std::move(n);
    t.a = std::move(s);
    t.b = std::move(b);
    return mk(std::move(t));
}
T lambda(std::string n, T s, T b) {
    Term t;
    t.k = Term::K::Lambda;
    t.name = std::move(n);
    t.a = std::move(s);
    t.b = std::move(b);
    return mk(std::move(t));
}
T letin(std::string n, T ty, T te, T bo) {
    Term t;
    t.k = Term::K::LetIn;
    t.name = std::move(n);
    t.a = std::move(ty);
    t.b = std::move(te);
    t.c = std::move(bo);
    return mk(std::move(t));
}
T cnst(const Ref& r) {
    Term t;
    t.k = Term::K::Const;
    t.ref = r;
    return mk(std::move(t));
}
T sort(Sort s) {
    Term t;
    t.k = Term::K::Sort;
    t.sort = std::move(s);
    return mk(std::move(t));
}
T match(const Ref& r, T outtype, T term, std::vector<T> pl) {
    Term t;
    t.k = Term::K::Match;
    t.ref = r;
    t.a = std::move(outtype);
    t.b = std::move(term);
    t.args = std::move(pl);
    return mk(std::move(t));
}

bool equal(const T& x, const T& y) {
    if (x == y) return true;
    if (!x || !y || x->k != y->k) return false;
    switch (x->k) {
        case Term::K::Rel: return x->n == y->n;
        case Term::K::Const: return x->ref == y->ref;
        case Term::K::Sort: return x->sort == y->sort;
        case Term::K::Implicit: return true;
        case Term::K::Appl:
            if (x->args.size() != y->args.size()) return false;
            for (std::size_t i = 0; i < x->args.size(); ++i)
                if (!equal(x->args[i], y->args[i])) return false;
            return true;
        case Term::K::Prod:
        case Term::K::Lambda: return x->name == y->name && equal(x->a, y->a) && equal(x->b, y->b);
        case Term::K::LetIn: return x->name == y->name && equal(x->a, y->a) && equal(x->b, y->b) && equal(x->c, y->c);
        case Term::K::Match:
            if (!(x->ref == y->ref) || x->args.size() != y->args.size() || !equal(x->a, y->a) || !equal(x->b, y->b)) return false;
            for (std::size_t i = 0; i < x->args.size(); ++i)
                if (!equal(x->args[i], y->args[i])) return false;
            return true;
    }
    return false;
}

std::string to_string(const Ref& r) {
    std::string s = name_of_uri(r.uri);
    switch (r.k) {
        case Ref::K::Decl: return s;
        case Ref::K::Def: return s;
        case Ref::K::Fix: return s + "#" + std::to_string(r.a);
        case Ref::K::CoFix: return s + "#" + std::to_string(r.a);
        case Ref::K::Ind: return s + "#" + std::to_string(r.a);
        case Ref::K::Con: return s + "#" + std::to_string(r.a) + "." + std::to_string(r.b);
    }
    return s;
}

namespace {
std::string sort_string(const Sort& s) {
    if (s.prop) return "Prop";
    if (s.u.empty()) return "Type0";
    std::string out = s.u.size() > 1 ? "Max(" : "";
    for (std::size_t i = 0; i < s.u.size(); ++i) {
        const auto& [alg, u] = s.u[i];
        out += (i ? "," : "") + std::string(alg == Alg::Succ ? "S(" : alg == Alg::CProp ? "P(" : "") + name_of_uri(u) + (alg == Alg::Type ? "" : ")");
    }
    return out + (s.u.size() > 1 ? ")" : "");
}
}  // namespace

std::string to_string(const T& t) {
    if (!t) return "?";
    switch (t->k) {
        case Term::K::Rel: return "#" + std::to_string(t->n);
        case Term::K::Const: return to_string(t->ref);
        case Term::K::Sort: return sort_string(t->sort);
        case Term::K::Implicit: return "?";
        case Term::K::Appl: {
            std::string s = "(";
            for (std::size_t i = 0; i < t->args.size(); ++i) s += (i ? " " : "") + to_string(t->args[i]);
            return s + ")";
        }
        case Term::K::Prod: return "(Π" + t->name + ":" + to_string(t->a) + "." + to_string(t->b) + ")";
        case Term::K::Lambda: return "(λ" + t->name + ":" + to_string(t->a) + "." + to_string(t->b) + ")";
        case Term::K::LetIn: return "(let " + t->name + ":" + to_string(t->a) + " ≝ " + to_string(t->b) + " in " + to_string(t->c) + ")";
        case Term::K::Match: {
            std::string s = "match " + to_string(t->b) + " return " + to_string(t->a) + " with [";
            for (std::size_t i = 0; i < t->args.size(); ++i) s += (i ? " | " : "") + to_string(t->args[i]);
            return s + "]";
        }
    }
    return "?";
}

// ================================================================ contexts

namespace {

/// a context entry: a declaration (x : ty) or a definition (x : ty ≝ bo)
struct Entry {
    std::string name;
    bool def = false;
    T ty, bo;
};
Entry decl(std::string n, T ty) { return Entry{std::move(n), false, std::move(ty), nullptr}; }

/// a persistent list, innermost first (Rel 1 is nth(0)), as OCaml's
class Ctx {
public:
    Ctx() = default;
    Ctx push(Entry e) const {
        Ctx c;
        c.head_ = std::make_shared<const Node>(Node{std::move(e), head_, size() + 1});
        return c;
    }
    std::size_t size() const { return head_ ? head_->len : 0; }
    const Entry* nth(std::size_t i) const {  // 0-based; nullptr beyond
        const Node* n = head_.get();
        while (n && i > 0) {
            n = n->next.get();
            --i;
        }
        return n ? &n->e : nullptr;
    }
    std::vector<Entry> items() const {  // innermost first
        std::vector<Entry> out;
        for (const Node* n = head_.get(); n; n = n->next.get()) out.push_back(n->e);
        return out;
    }
    /// innermost first
    static Ctx of(const std::vector<Entry>& items) {
        Ctx c;
        for (auto it = items.rbegin(); it != items.rend(); ++it) c = c.push(*it);
        return c;
    }
    /// this @ outer (outer's entries are the outermost)
    Ctx append(const std::vector<Entry>& outer) const {
        std::vector<Entry> all = items();
        all.insert(all.end(), outer.begin(), outer.end());
        return of(all);
    }
    /// the context without its n innermost entries
    Ctx drop(std::size_t n) const {
        Ctx c = *this;
        while (n-- > 0 && c.head_) c.head_ = c.head_->next;
        return c;
    }

private:
    struct Node {
        Entry e;
        std::shared_ptr<const Node> next;
        std::size_t len;
    };
    std::shared_ptr<const Node> head_;
};

// ================================================================ NCicUtils, NCicSubstitution

/// NCicUtils.map: f applied to the immediate subterms (k updated under binders by `g`); the
/// term itself when nothing changed
template <class K, class G, class F>
T map_term(const T& t, const K& k, const G& g, const F& f) {
    switch (t->k) {
        case Term::K::Rel:
        case Term::K::Const:
        case Term::K::Sort:
        case Term::K::Implicit: return t;
        case Term::K::Appl: {
            std::vector<T> l;
            l.reserve(t->args.size());
            bool same = true;
            for (const auto& x : t->args) {
                l.push_back(f(k, x));
                same = same && l.back() == x;
            }
            if (same) return t;
            if (l[0]->k == Term::K::Appl) {  // no Appl applied to an Appl
                std::vector<T> m = l[0]->args;
                m.insert(m.end(), l.begin() + 1, l.end());
                return appl(std::move(m));
            }
            return appl(std::move(l));
        }
        case Term::K::Prod:
        case Term::K::Lambda: {
            T s1 = f(k, t->a);
            T t1 = f(g(decl(t->name, t->a), k), t->b);
            if (s1 == t->a && t1 == t->b) return t;
            return t->k == Term::K::Prod ? prod(t->name, s1, t1) : lambda(t->name, s1, t1);
        }
        case Term::K::LetIn: {
            T ty1 = f(k, t->a), t1 = f(k, t->b);
            T b1 = f(g(Entry{t->name, true, t->a, t->b}, k), t->c);
            if (ty1 == t->a && t1 == t->b && b1 == t->c) return t;
            return letin(t->name, ty1, t1, b1);
        }
        case Term::K::Match: {
            T o1 = f(k, t->a), t1 = f(k, t->b);
            std::vector<T> pl;
            bool same = o1 == t->a && t1 == t->b;
            for (const auto& p : t->args) {
                pl.push_back(f(k, p));
                same = same && pl.back() == p;
            }
            if (same) return t;
            return match(t->ref, o1, t1, std::move(pl));
        }
    }
    return t;
}

/// NCicUtils.fold: f k acc on the immediate subterms, in order
template <class K, class G, class F, class A>
A fold_term(const T& t, const K& k, const G& g, const F& f, A acc) {
    switch (t->k) {
        case Term::K::Rel:
        case Term::K::Const:
        case Term::K::Sort:
        case Term::K::Implicit: return acc;
        case Term::K::Appl:
            for (const auto& x : t->args) acc = f(k, acc, x);
            return acc;
        case Term::K::Prod:
        case Term::K::Lambda: {
            acc = f(k, acc, t->a);
            return f(g(decl(t->name, t->a), k), acc, t->b);
        }
        case Term::K::LetIn: {
            acc = f(k, acc, t->a);
            acc = f(k, acc, t->b);
            return f(g(Entry{t->name, true, t->a, t->b}, k), acc, t->c);
        }
        case Term::K::Match:
            acc = f(k, acc, t->a);
            acc = f(k, acc, t->b);
            for (const auto& p : t->args) acc = f(k, acc, p);
            return acc;
    }
    return acc;
}

[[noreturn]] void implicit_found() { throw AssertFailure("Implicit found"); }

T lift_from(int k, int n, const T& t) {
    std::function<T(int, const T&)> aux = [&](int k, const T& t) -> T {
        if (t->k == Term::K::Rel) return t->n < k ? t : rel(t->n + n);
        if (t->k == Term::K::Implicit) implicit_found();
        return map_term(t, k, [](const Entry&, int k) { return k + 1; }, aux);
    };
    return aux(k, t);
}
T lift_(int n, const T& t) { return n == 0 ? t : lift_from(1, n, t); }

/// psubst: args[i] (computed by `arg(i)`) for Rel k+i, the others shifted down; avoid_beta:
/// no new β-redex (the substitution can diverge on an ill-typed term)
T psubst(bool avoid_beta, std::size_t nargs, const std::function<T(std::size_t)>& arg, const T& t0);

T subst(const T& a, const T& t, bool avoid_beta = false) {
    return psubst(avoid_beta, 1, [&](std::size_t) { return a; }, t);
}

T psubst(bool avoid_beta, std::size_t nargs_, const std::function<T(std::size_t)>& arg, const T& t0) {
    const int nargs = static_cast<int>(nargs_);
    std::function<T(int, const T&)> aux = [&](int k, const T& t) -> T {
        switch (t->k) {
            case Term::K::Rel: {
                const int n = t->n;
                if (n >= k + nargs) return nargs != 0 ? rel(n - nargs) : t;
                if (n < k) return t;
                return lift_(k - 1, arg(static_cast<std::size_t>(n - k)));
            }
            case Term::K::Implicit: implicit_found();
            case Term::K::Appl: {
                const T& he = t->args[0];
                std::vector<T> tl;
                bool same_tl = true;
                for (std::size_t i = 1; i < t->args.size(); ++i) {
                    tl.push_back(aux(k, t->args[i]));
                    same_tl = same_tl && tl.back() == t->args[i];
                }
                T he1 = aux(k, he);
                // avoid
                std::size_t from = 0;
                while (true) {
                    if (from == tl.size()) return he1;
                    if (he1->k == Term::K::Appl) {
                        std::vector<T> l = he1->args;
                        l.insert(l.end(), tl.begin() + static_cast<std::ptrdiff_t>(from), tl.end());
                        return appl(std::move(l));
                    }
                    if (he1->k == Term::K::Lambda && avoid_beta) {
                        he1 = psubst(true, 1, [&, a = tl[from]](std::size_t) { return a; }, he1->b);
                        ++from;
                        continue;
                    }
                    if (he1 == he && from == 0 && same_tl) return t;
                    std::vector<T> l{he1};
                    l.insert(l.end(), tl.begin() + static_cast<std::ptrdiff_t>(from), tl.end());
                    return appl(std::move(l));
                }
            }
            default: return map_term(t, k, [](const Entry&, int k) { return k + 1; }, aux);
        }
    };
    return aux(1, t0);
}

}  // namespace

// ================================================================ the universes (NCicEnvironment)

Universe Environment::max(const Universe& l1, const Universe& l2) {
    if (!l2.empty()) {
        const auto x = l2[0];
        Universe rest;
        for (const auto& y : l1)
            if (y != x) rest.push_back(y);
        for (std::size_t i = 1; i < l2.size(); ++i)
            if (l2[i] != x) rest.push_back(l2[i]);
        std::sort(rest.begin(), rest.end(), [](const auto& a, const auto& b) {
            if (a.first != b.first) return static_cast<int>(a.first) < static_cast<int>(b.first);
            return string_of_uri(a.second) < string_of_uri(b.second);
        });
        rest.erase(std::unique(rest.begin(), rest.end()), rest.end());
        Universe out{x};
        out.insert(out.end(), rest.begin(), rest.end());
        return out;
    }
    if (l1.empty()) return {};
    if (l1[0].first == Alg::CProp) {
        Universe out = l1;
        out[0].first = Alg::Type;
        return out;
    }
    return l1;
}

bool Environment::lt_path_uri(std::vector<Uri> avoid, Uri a, Uri b) const {
    for (const auto& [x, y] : lt_)
        if (y == b && (a == x || (std::find(avoid.begin(), avoid.end(), x) == avoid.end() && [&] {
                                      auto av = avoid;
                                      av.push_back(x);
                                      return lt_path_uri(av, a, x);
                                  }())))
            return true;
    return false;
}
bool Environment::lt_path(Uri a, Uri b) const { return lt_path_uri({b}, a, b); }

namespace {
bool type_or_cprop(Alg a) { return a == Alg::Type || a == Alg::CProp; }
[[noreturn]] void bad_constraint(const std::string& why) { throw TypeCheckerFailure("BadConstraint: " + why); }
}  // namespace

bool Environment::universe_eq(const Universe& a, const Universe& b) const {
    if (a.size() == 1 && b.size() == 1 && type_or_cprop(a[0].first) && type_or_cprop(b[0].first))
        return a[0].first == b[0].first && a[0].second == b[0].second;
    if ((b.size() == 1 && type_or_cprop(b[0].first)) || (a.size() == 1 && type_or_cprop(a[0].first))) return false;
    bad_constraint("trying to check if two inferred universes are equal");
}

bool Environment::universe_leq(const Universe& a, const Universe& b) const {
    if ((a.empty() || a[0].first != Alg::CProp) && b.size() == 1 && b[0].first == Alg::CProp) return false;
    if (b.size() == 1 && type_or_cprop(b[0].first)) {
        const Uri bu = b[0].second;
        for (const auto& [alg, x] : a)
            if (alg == Alg::Succ ? !lt_path(x, bu) : !(x == bu || lt_path(x, bu))) return false;
        return true;
    }
    bad_constraint("trying to check if " + sort_string(Sort{false, a}) + " is leq than the inferred universe " + sort_string(Sort{false, b}));
}

std::optional<Universe> Environment::sup(const Universe& l) const {
    if (l.size() == 1 && type_or_cprop(l[0].first)) return l;
    const Alg fam = !l.empty() && l[0].first == Alg::CProp ? Alg::CProp : Alg::Type;
    std::vector<Uri> solutions = universes_;
    for (const auto& [s1, n1] : l) {
        std::vector<Uri> keep;
        for (Uri x : solutions)
            if (lt_path_uri({}, n1, x) || (s1 != Alg::Succ && n1 == x)) keep.push_back(x);
        solutions = keep;
    }
    for (Uri u : solutions) {
        bool smaller_exists = false;
        for (Uri x : solutions)
            if (lt_path_uri({}, x, u)) smaller_exists = true;
        if (!smaller_exists) return Universe{{fam, u}};
    }
    return std::nullopt;
}

bool Environment::universe_lt(const Universe& a, const Universe& b) const {
    if ((a.empty() || a[0].first != Alg::CProp) && b.size() == 1 && b[0].first == Alg::CProp) return false;
    if (b.size() == 1 && type_or_cprop(b[0].first)) {
        for (const auto& e : a) {
            if (e.first == Alg::Succ) {
                auto s = sup({e});
                if (!s || !universe_lt(*s, b)) return false;
            } else if (!lt_path(e.second, b[0].second)) {
                return false;
            }
        }
        return true;
    }
    bad_constraint("trying to check if " + sort_string(Sort{false, a}) + " is lt than the inferred universe " + sort_string(Sort{false, b}));
}

bool Environment::are_sorts_convertible(bool test_eq_only, const Sort& s1, const Sort& s2) const {
    if (!s1.prop && !s2.prop) return test_eq_only ? universe_eq(s1.u, s2.u) : universe_leq(s1.u, s2.u);
    if (s1.prop && !s2.prop) return !test_eq_only;
    return s1.prop && s2.prop;
}

Sort Environment::typeof_sort(const Sort& s) const {
    if (s.prop) return Sort{false, {}};
    if (s.u.size() == 1 && type_or_cprop(s.u[0].first)) {
        const Uri u = s.u[0].second;
        if (std::find(universes_.begin(), universes_.end(), u) != universes_.end()) return Sort{false, {{Alg::Succ, u}}};
        throw TypeCheckerFailure("undeclared universe " + string_of_uri(u));
    }
    throw AssertFailure("Cannot type an inferred type: " + sort_string(s));
}

void Environment::add_lt_constraint(Uri a, Uri b, bool acyclic) {
    if (lt_path_uri({}, a, b)) return;
    if (acyclic && (lt_path_uri({}, b, a) || a == b))
        throw TypeCheckerFailure("universe inconsistency adding " + name_of_uri(a) + " < " + name_of_uri(b));
    std::vector<Uri> us{a, b};
    for (Uri x : universes_)
        if (x != a && x != b) us.push_back(x);
    universes_ = us;
    lt_.emplace_back(a, b);
}

void Environment::declare_levels(int top, const std::string& prefix) {
    for (int i = 0; i < top; ++i)
        add_lt_constraint(uri_of_string(prefix + "Type" + std::to_string(i) + ".univ"), uri_of_string(prefix + "Type" + std::to_string(i + 1) + ".univ"));
    if (top == 0) {  // Type[0] alone: declared, with no constraint
        const Uri u = uri_of_string(prefix + "Type0.univ");
        if (std::find(universes_.begin(), universes_.end(), u) == universes_.end()) universes_.push_back(u);
    }
}

namespace {
/// …/TypeN.univ: (the prefix, N)
std::optional<std::pair<std::string, int>> level_of(Uri u) {
    const std::string& s = string_of_uri(u);
    const auto slash = s.rfind('/');
    const std::string base = s.substr(slash == std::string::npos ? 0 : slash + 1);
    if (base.size() < 10 || base.rfind("Type", 0) != 0 || base.substr(base.size() - 5) != ".univ") return std::nullopt;
    const std::string digits = base.substr(4, base.size() - 9);
    if (digits.empty() || !std::all_of(digits.begin(), digits.end(), [](char c) { return std::isdigit(static_cast<unsigned char>(c)); })) return std::nullopt;
    return std::make_pair(s.substr(0, slash + 1), std::stoi(digits));
}
void levels_in(const T& t, std::map<std::string, int>& top) {
    if (!t) return;
    if (t->k == Term::K::Sort)
        for (const auto& [alg, u] : t->sort.u)
            if (auto l = level_of(u)) top[l->first] = std::max(top.count(l->first) ? top[l->first] : 0, l->second);
    for (const T* k : {&t->a, &t->b, &t->c}) levels_in(*k, top);
    for (const auto& x : t->args) levels_in(x, top);
}
}  // namespace

namespace {
enum class Elim { Yes, UnitOnly };
Elim allowed_sort_elimination(const Sort& s1, const Sort& s2) {
    auto type_like = [](const Sort& s) { return !s.prop && (s.u.empty() || s.u[0].first != Alg::CProp); };
    auto cprop = [](const Sort& s) { return !s.prop && !s.u.empty() && s.u[0].first == Alg::CProp; };
    if (type_like(s1) && type_like(s2)) return Elim::Yes;
    if (!s1.prop && cprop(s2)) return Elim::Yes;
    if (!s1.prop && s2.prop) return Elim::Yes;
    if (s1.prop && s2.prop) return Elim::Yes;
    return Elim::UnitOnly;  // CProp towards Type; Prop towards Type
}
}  // namespace

// ================================================================ the environment's objects

void Environment::add(Obj o) {
    std::map<std::string, int> top;
    levels_in(o.body, top);
    levels_in(o.type, top);
    for (const auto& f : o.funs) levels_in(f.type, top), levels_in(f.body, top);
    for (const auto& it : o.types) {
        levels_in(it.arity, top);
        for (const auto& c : it.constructors) levels_in(c.type, top);
    }
    for (const auto& [prefix, n] : top) declare_levels(n, prefix);
    const Uri u = o.uri;
    if (!objs_.count(u)) order_.push_back(u);
    objs_[u] = std::move(o);
}

const Obj& Environment::get_checked_obj(Uri u) {
    if (std::find(frozen_.begin(), frozen_.end(), u) != frozen_.end())
        throw TypeCheckerFailure("CircularDependency: " + string_of_uri(u));
    if (auto it = ok_.find(u); it != ok_.end()) return *it->second;
    if (auto it = bad_.find(u); it != bad_.end())
        throw TypeCheckerFailure("BadDependency: " + string_of_uri(u) + " is not well-typed (" + it->second + ")");
    auto it = objs_.find(u);
    if (it == objs_.end()) throw TypeCheckerFailure("ObjectNotFound: " + string_of_uri(u));
    frozen_.push_back(u);
    try {
        typecheck_obj(*this, it->second);
    } catch (const std::exception& e) {
        frozen_.pop_back();
        bad_[u] = e.what();
        if (!frozen_.empty())
            throw TypeCheckerFailure("BadDependency: " + string_of_uri(frozen_.back()) + " depends on " + string_of_uri(u) +
                                     " which is not well-typed: " + e.what());
        throw;
    }
    frozen_.pop_back();
    ok_[u] = &it->second;
    return it->second;
}

std::vector<std::pair<Uri, std::string>> Environment::check_all() {
    std::vector<std::pair<Uri, std::string>> out;
    for (Uri u : order_) {
        try {
            get_checked_obj(u);
        } catch (const std::exception& e) {
            out.emplace_back(u, e.what());
        }
    }
    return out;
}

// ================================================================ the kernel (NCicReduction, NCicTypeChecker)

namespace {

constexpr int MAX_DELTA = INT_MAX;

struct Closure;
using ClosureP = std::shared_ptr<Closure>;

/// an environment of the machine: a persistent list, innermost first
struct EnvNode {
    ClosureP head;
    std::shared_ptr<const EnvNode> next;
};
using MEnv = std::shared_ptr<const EnvNode>;
MEnv cons(ClosureP c, MEnv e) { return std::make_shared<const EnvNode>(EnvNode{std::move(c), std::move(e)}); }
const ClosureP& env_nth(const MEnv& e, int i) {
    const EnvNode* n = e.get();
    while (i-- > 0) {
        if (!n) throw AssertFailure("environment: list_nth");
        n = n->next.get();
    }
    if (!n) throw AssertFailure("environment: list_nth");
    return n->head;
}

/// a configuration of the machine (k, e, t, s): t under the k entries of e, applied to s
struct Config {
    int k = 0;
    MEnv e;
    T t;
    std::vector<ClosureP> s;
};

/// CallByValueByNameForUnwind': a configuration with its reduction at delta 0 (by need), at any
/// delta (by value), and its unwinding (by name)
struct Closure {
    Config c;
    Ctx ctx;
    std::optional<Config> red0;
    T unwound;
};

class Kernel {
public:
    explicit Kernel(Environment& env) : E(env) {}
    Environment& E;

    // ------------------------------------------------ environment accessors (NCicEnvironment)

    const Obj& obj(Uri u) { return E.get_checked_obj(u); }
    const Obj& checked_def(const Ref& r) {
        const Obj& o = obj(r.uri);
        if (o.k != Obj::K::Constant || !o.body) throw AssertFailure("get_checked_def on a non def");
        return o;
    }
    const Obj& checked_indtys(const Ref& r) {
        const Obj& o = obj(r.uri);
        if (o.k != Obj::K::Inductive) throw AssertFailure("get_checked_indtys on a non ind");
        return o;
    }
    const Obj& checked_fixes(const Ref& r) {
        const Obj& o = obj(r.uri);
        if (o.k != Obj::K::Fixpoint) throw AssertFailure("get_checked_(co)fix on a non (co)fix");
        return o;
    }
    std::vector<bool> relevance_of(const Ref& r) {
        switch (r.k) {
            case Ref::K::Def:
            case Ref::K::Decl: return obj(r.uri).relevance;
            case Ref::K::Ind: return checked_indtys(r).types.at(static_cast<std::size_t>(r.a)).relevance;
            case Ref::K::Con:
                return checked_indtys(r).types.at(static_cast<std::size_t>(r.a)).constructors.at(static_cast<std::size_t>(r.b - 1)).relevance;
            case Ref::K::Fix:
            case Ref::K::CoFix: return checked_fixes(r).funs.at(static_cast<std::size_t>(r.a)).relevance;
        }
        return {};
    }

    // ------------------------------------------------ the machine (NCicReduction)

    ClosureP closure(Config c, const Ctx& ctx) {
        auto cl = std::make_shared<Closure>();
        cl->c = std::move(c);
        cl->ctx = ctx;
        return cl;
    }
    Config from_env(int delta, const ClosureP& cl) {
        if (delta == 0) {
            if (!cl->red0) cl->red0 = reduce(0, cl->ctx, cl->c).first;
            return *cl->red0;
        }
        return reduce(delta, cl->ctx, cl->c).first;
    }
    T from_env_for_unwind(const ClosureP& cl) {
        if (!cl->unwound) cl->unwound = unwind(cl->c);
        return cl->unwound;
    }

    T unwind(const Config& c) {
        T t = c.t;
        if (c.k != 0) {
            std::vector<ClosureP> es;
            for (const EnvNode* n = c.e.get(); n && static_cast<int>(es.size()) < c.k; n = n->next.get()) es.push_back(n->head);
            t = psubst(true, es.size(), [&](std::size_t i) { return from_env_for_unwind(es[i]); }, t);
        }
        if (c.s.empty()) return t;
        std::vector<T> l{t};
        for (const auto& x : c.s) l.push_back(from_env_for_unwind(x));
        return appl(std::move(l));
    }

    std::pair<Config, bool> reduce(int delta, const Ctx& ctx, Config c) {
        while (true) {
            const T& t = c.t;
            switch (t->k) {
                case Term::K::Rel: {
                    if (t->n <= c.k) {
                        Config d = from_env(delta, env_nth(c.e, t->n - 1));
                        d.s.insert(d.s.end(), c.s.begin(), c.s.end());
                        c = std::move(d);
                        continue;
                    }
                    const Entry* x = ctx.nth(static_cast<std::size_t>(t->n - 1 - c.k));
                    if (x && x->def) {
                        c = Config{0, nullptr, lift_(t->n - c.k, x->bo), std::move(c.s)};
                        continue;
                    }
                    return {c, true};
                }
                case Term::K::Implicit: throw AssertFailure("reduce: Implicit");
                case Term::K::Sort:
                case Term::K::Prod: return {c, true};
                case Term::K::Lambda: {
                    if (c.s.empty()) return {c, true};
                    ClosureP p = c.s.front();
                    c.s.erase(c.s.begin());
                    c = Config{c.k + 1, cons(p, c.e), t->b, std::move(c.s)};
                    continue;
                }
                case Term::K::LetIn: {
                    ClosureP m = closure(Config{c.k, c.e, t->b, {}}, ctx);
                    c = Config{c.k + 1, cons(m, c.e), t->c, std::move(c.s)};
                    continue;
                }
                case Term::K::Appl: {
                    std::vector<ClosureP> tl;
                    for (std::size_t i = 1; i < t->args.size(); ++i) tl.push_back(closure(Config{c.k, c.e, t->args[i], {}}, ctx));
                    tl.insert(tl.end(), c.s.begin(), c.s.end());
                    c = Config{c.k, c.e, t->args[0], std::move(tl)};
                    continue;
                }
                case Term::K::Const: {
                    const Ref& r = t->ref;
                    if (r.k == Ref::K::Def) {
                        if (delta >= r.a) return {c, false};
                        c = Config{0, nullptr, checked_def(r).body, std::move(c.s)};
                        continue;
                    }
                    if (r.k != Ref::K::Fix) return {c, true};  // Decl, Ind, Con, CoFix
                    const int recindex = r.b;
                    if (static_cast<int>(c.s.size()) <= recindex) return {c, true};
                    const ClosureP arg = c.s[static_cast<std::size_t>(recindex)];
                    const Obj& fixes = checked_fixes(r);
                    if (delta >= r.c) {
                        if (fixes.projection) {
                            Config a = from_env(MAX_DELTA, arg);
                            if (a.t->k == Term::K::Const && a.t->ref.k == Ref::K::Con && !a.s.empty()) {
                                c = Config{0, nullptr, fixes.funs.at(static_cast<std::size_t>(r.a)).body, std::move(c.s)};
                                continue;
                            }
                        }
                        return {c, false};
                    }
                    Config a = from_env(0, arg);
                    if (a.t->k == Term::K::Const && a.t->ref.k == Ref::K::Con) {
                        std::vector<ClosureP> s = c.s;
                        s[static_cast<std::size_t>(recindex)] = closure(a, ctx);
                        c = Config{0, nullptr, fixes.funs.at(static_cast<std::size_t>(r.a)).body, std::move(s)};
                        continue;
                    }
                    return {c, true};
                }
                case Term::K::Match: {
                    Config head = reduce(0, ctx, Config{c.k, c.e, t->b, {}}).first;
                    // decofix
                    if (head.t->k == Term::K::Const && head.t->ref.k == Ref::K::CoFix) {
                        const Obj& cofixes = checked_fixes(head.t->ref);
                        head = reduce(0, ctx, Config{0, nullptr, cofixes.funs.at(static_cast<std::size_t>(head.t->ref.a)).body, head.s}).first;
                    }
                    if (head.t->k == Term::K::Const && head.t->ref.k == Ref::K::Con) {
                        const int j = head.t->ref.b, lno = head.t->ref.c;
                        if (j - 1 >= static_cast<int>(t->args.size())) throw AssertFailure("reduce: a match with too few branches");
                        std::vector<ClosureP> s;
                        if (!head.s.empty()) {
                            if (static_cast<int>(head.s.size()) < lno) throw AssertFailure("split_nth");
                            s.assign(head.s.begin() + lno, head.s.end());
                        }
                        s.insert(s.end(), c.s.begin(), c.s.end());
                        c = Config{c.k, c.e, t->args[static_cast<std::size_t>(j - 1)], std::move(s)};
                        continue;
                    }
                    return {c, true};
                }
            }
        }
    }

    T whd(const Ctx& ctx, const T& t, int delta = 0) { return unwind(reduce(delta, ctx, Config{0, nullptr, t, {}}).first); }

    // ------------------------------------------------ conversion

    std::vector<bool> get_relevance(const Ctx& ctx, const T& t, const std::vector<T>& args);

    using Aux = std::function<bool(bool, const Ctx&, const T&, const T&)>;

    bool alpha_eq(bool test_lambda_source, const Aux& aux, bool test_eq_only, const Ctx& ctx, const T& t1, const T& t2) {
        if (equal(t1, t2)) return true;
        if (t1->k == Term::K::Sort && t2->k == Term::K::Sort) return E.are_sorts_convertible(test_eq_only, t1->sort, t2->sort);
        if (t1->k == Term::K::Prod && t2->k == Term::K::Prod)
            return aux(true, ctx, t1->a, t2->a) && aux(test_eq_only, ctx.push(decl(t1->name, t1->a)), t1->b, t2->b);
        if (t1->k == Term::K::Lambda && t2->k == Term::K::Lambda) {
            if (test_lambda_source) return aux(test_eq_only, ctx, t1->b, t2->b);  // (Matita: as written)
            // thanks to inversion of well typedness, the source of these lambdas must be already convertible
            return aux(test_eq_only, ctx.push(decl(t1->name, t1->a)), t1->b, t2->b);
        }
        if (t1->k == Term::K::LetIn && t2->k == Term::K::LetIn)
            return aux(test_eq_only, ctx, t1->a, t2->a) && aux(test_eq_only, ctx, t1->b, t2->b) &&
                   aux(test_eq_only, ctx.push(Entry{t1->name, true, t1->a, t1->b}), t1->c, t2->c);
        if (t1->k == Term::K::Appl && t2->k == Term::K::Appl && t1->args[0]->k == Term::K::Const && t2->args[0]->k == Term::K::Const &&
            t1->args[0]->ref == t2->args[0]->ref) {
            const std::vector<bool> relevance = relevance_of(t1->args[0]->ref);
            const std::size_t n1 = t1->args.size() - 1, n2 = t2->args.size() - 1;
            if (relevance.size() >= n1) {
                if (n1 != n2) return false;
                for (std::size_t i = 0; i < n1; ++i) {
                    const bool b = relevance[i];
                    if (!b || aux(true, ctx, t1->args[i + 1], t2->args[i + 1])) continue;
                    // FailureAt i: the relevance of the arguments from i, as the types say
                    std::vector<T> tl1(t1->args.begin() + 1, t1->args.end());
                    const std::vector<bool> rel2 = get_relevance(ctx, t1->args[0], tl1);
                    if (i >= rel2.size()) throw AssertFailure("alpha_eq: relevance");
                    if (rel2[i]) return false;
                    for (std::size_t j = i + 1; j < n1; ++j) {
                        const bool bj = j < rel2.size() ? rel2[j] : true;
                        if (bj && !aux(true, ctx, t1->args[j + 1], t2->args[j + 1])) return false;
                    }
                    return true;
                }
                return true;
            }
        }
        if (t1->k == Term::K::Appl && t2->k == Term::K::Appl) {
            if (!aux(test_eq_only, ctx, t1->args[0], t2->args[0])) return false;
            std::vector<T> tl1(t1->args.begin() + 1, t1->args.end());
            const std::vector<bool> relevance = get_relevance(ctx, t1->args[0], tl1);
            if (t1->args.size() != t2->args.size()) return false;
            for (std::size_t i = 1; i < t1->args.size(); ++i) {
                const bool b = i - 1 < relevance.size() ? relevance[i - 1] : true;
                if (b && !aux(true, ctx, t1->args[i], t2->args[i])) return false;
            }
            return true;
        }
        if (t1->k == Term::K::Match && t2->k == Term::K::Match && t1->ref.k == Ref::K::Ind) {
            const Obj& ind = checked_indtys(t1->ref);
            T ty = ind.types.at(static_cast<std::size_t>(t1->ref.a)).arity;
            Ctx c;
            while (true) {  // remove_prods
                ty = whd(c, ty);
                if (ty->k == Term::K::Sort) break;
                if (ty->k != Term::K::Prod) throw AssertFailure("alpha_eq: remove_prods");
                c = c.push(decl(ty->name, ty->a));
                ty = ty->b;
            }
            const bool is_prop = ty->sort.prop;
            if (!(t1->ref == t2->ref) || !aux(test_eq_only, ctx, t1->a, t2->a)) return false;
            if (!is_prop && !aux(test_eq_only, ctx, t1->b, t2->b)) return false;
            if (t1->args.size() != t2->args.size()) return false;
            for (std::size_t i = 0; i < t1->args.size(); ++i)
                if (!aux(test_eq_only, ctx, t1->args[i], t2->args[i])) return false;
            return true;
        }
        if (t1->k == Term::K::Implicit || t2->k == Term::K::Implicit) return true;
        return false;
    }

    static int height_of(const T& t) {
        const T& h = t->k == Term::K::Appl ? t->args[0] : t;
        if (h->k == Term::K::Const) {
            if (h->ref.k == Ref::K::Def) return h->ref.a;
            if (h->ref.k == Ref::K::Fix) return h->ref.c;
        }
        return 0;
    }

    /// t1, t2 must be well-typed
    bool are_convertible(const Ctx& ctx0, const T& t1_, const T& t2_) {
        Aux aux = [&](bool test_eq_only, const Ctx& ctx, const T& t1, const T& t2) -> bool {
            if (alpha_eq(false, aux, test_eq_only, ctx, t1, t2)) return true;
            using M = std::pair<Config, bool>;
            auto put_in_whd = [&](const Config& m1, const Config& m2) {
                return std::make_pair(reduce(MAX_DELTA, ctx, m1), reduce(MAX_DELTA, ctx, m2));
            };
            auto small_delta_step = [&](const M& x1, const M& x2) -> std::pair<M, M> {
                if (x1.second && x2.second) throw AssertFailure("small_delta_step");
                if (x1.second) return {x1, reduce(height_of(x2.first.t) - 1, ctx, x2.first)};
                if (x2.second) return {reduce(height_of(x1.first.t) - 1, ctx, x1.first), x2};
                const int h1 = height_of(x1.first.t), h2 = height_of(x2.first.t);
                const int delta = h1 == h2 ? std::max(0, h1 - 1) : std::min(h1, h2);
                return {reduce(delta, ctx, x1.first), reduce(delta, ctx, x2.first)};
            };
            std::function<bool(bool, std::pair<M, M>)> convert_machines = [&](bool teo, std::pair<M, M> mm) -> bool {
                while (true) {
                    const auto& [m1, m2] = mm;
                    const Config& c1 = m1.first;
                    const Config& c2 = m2.first;
                    bool ok = alpha_eq(false, aux, teo, ctx, unwind(Config{c1.k, c1.e, c1.t, {}}), unwind(Config{c2.k, c2.e, c2.t, {}}));
                    if (ok) {
                        std::vector<bool> relevance;
                        if (c1.t->k == Term::K::Const) relevance = relevance_of(c1.t->ref);
                        if (c1.s.size() != c2.s.size()) ok = false;
                        else
                            for (std::size_t i = 0; i < c1.s.size() && ok; ++i) {
                                const bool b = i < relevance.size() ? relevance[i] : true;
                                if (!b) continue;
                                const Config a1 = from_env(MAX_DELTA, c1.s[i]);
                                const Config a2 = from_env(MAX_DELTA, c2.s[i]);
                                ok = convert_machines(true, put_in_whd(a1, a2));
                            }
                    }
                    if (ok) return true;
                    if (m1.second && m2.second) return false;
                    mm = small_delta_step(m1, m2);
                }
            };
            return convert_machines(test_eq_only, put_in_whd(Config{0, nullptr, t1, {}}, Config{0, nullptr, t2, {}}));
        };
        return aux(false, ctx0, t1_, t2_);
    }

    T head_beta_reduce(const T& t0) {
        // delta = max_int (no definition unfolded), upto = -1 (all)
        T t = t0;
        std::vector<T> l;
        while (true) {
            if (t->k == Term::K::Appl) {
                std::vector<T> m(t->args.begin() + 1, t->args.end());
                m.insert(m.end(), l.begin(), l.end());
                l = std::move(m);
                t = t->args[0];
                continue;
            }
            if (t->k == Term::K::Lambda && !l.empty()) {
                t = subst(l.front(), t->b);
                l.erase(l.begin());
                continue;
            }
            break;
        }
        if (l.empty()) return t;
        l.insert(l.begin(), t);
        return appl(std::move(l));
    }

    /// if n < 0, splits all prods from an arity, returning a sort
    std::pair<Ctx, T> split_prods(Ctx ctx, int n, T te) {
        while (true) {
            if (n == 0) return {ctx, te};
            te = whd(ctx, te);
            if (n < 0 && te->k == Term::K::Sort) return {ctx, te};
            if (te->k != Term::K::Prod) throw AssertFailure("split_prods");
            ctx = ctx.push(decl(te->name, te->a));
            te = te->b;
            --n;
        }
    }

    // ------------------------------------------------ the type checker (NCicTypeChecker)

    struct RecEntry {
        enum class K { Evil, UnfFix, Safe } k;
        int rno = 0;
        std::vector<bool> fixed;
    };
    using RecFuns = std::vector<std::pair<int, RecEntry>>;
    struct GK {  // (context, recfuns, x)
        Ctx ctx;
        RecFuns rf;
        int x = 0;
    };
    static GK shift_k(const Entry& e, const GK& k) {
        GK out{k.ctx.push(e), k.rf, k.x + 1};
        for (auto& [i, v] : out.rf) ++i;
        return out;
    }
    static const RecEntry* find_rf(int i, const RecFuns& l, RecEntry::K kind) {
        for (const auto& [j, v] : l)
            if (j == i && v.k == kind) return &v;
        return nullptr;
    }
    static bool is_dangerous(int i, const RecFuns& l) { return find_rf(i, l, RecEntry::K::Evil) != nullptr; }
    static bool is_unfolded(int i, const RecFuns& l) { return find_rf(i, l, RecEntry::K::UnfFix) != nullptr; }
    static bool is_safe(int i, const RecFuns& l) { return find_rf(i, l, RecEntry::K::Safe) != nullptr; }
    static const RecEntry& assoc(int i, const RecFuns& l) {
        for (const auto& [j, v] : l)
            if (j == i) return v;
        throw AssertFailure("recfuns: not found");
    }

    std::vector<bool> fixed_args(const std::vector<T>& bos, int j, int n, int nn) {
        std::function<std::vector<bool>(int, std::vector<bool>, const T&)> aux = [&](int k, std::vector<bool> acc, const T& t) -> std::vector<bool> {
            if (t->k == Term::K::Appl && t->args[0]->k == Term::K::Rel) {
                const int i = t->args[0]->n;
                if (i - k > n && i - k <= nn) {
                    const std::size_t nargs = t->args.size() - 1;
                    const std::size_t m = std::min(static_cast<std::size_t>(j), nargs);
                    std::vector<bool> out;
                    for (std::size_t idx = 0; idx < acc.size(); ++idx) {
                        if (idx < m) {
                            const T& x = t->args[idx + 1];
                            out.push_back(acc[idx] && x->k == Term::K::Rel && x->n == k - static_cast<int>(idx));
                        } else {
                            out.push_back(false);  // (combine: a missing argument)
                        }
                    }
                    return out;
                }
            }
            return fold_term(t, k, [](const Entry&, int k) { return k + 1; },
                             [&](int k, std::vector<bool> a, const T& x) { return aux(k, std::move(a), x); }, std::move(acc));
        };
        std::vector<bool> acc(static_cast<std::size_t>(j), true);
        for (const auto& bo : bos) acc = aux(0, std::move(acc), bo);
        return acc;
    }

    T debruijn(Uri uri, int number_of_types, const Ctx& ctx, const T& t0) {
        std::function<T(int, const T&)> aux = [&](int k, const T& t) -> T {
            if (t->k == Term::K::Const && t->ref.uri == uri &&
                (t->ref.k == Ref::K::Fix || t->ref.k == Ref::K::CoFix || t->ref.k == Ref::K::Ind))
                return rel(k + number_of_types - t->ref.a);
            return map_term(t, k, [](const Entry&, int k) { return k + 1; }, aux);
        };
        return aux(static_cast<int>(ctx.size()), t0);
    }

    T sort_of_prod(const Ctx& ctx, const std::string& name, const T& s, const T& t, const T& t1_, const T& t2_) {
        const T t1 = whd(ctx, t1_);
        const T t2 = whd(ctx.push(decl(name, s)), t2_);
        if (t1->k == Term::K::Sort && t2->k == Term::K::Sort) {
            if (t2->sort.prop) return t2;
            if (!t1->sort.prop) return sort(Sort{false, Environment::max(t1->sort.u, t2->sort.u)});
            return t2;
        }
        const bool first = t1->k != Term::K::Sort;
        throw TypeCheckerFailure(to_string(first ? s : t) + " is expected to be a type, but its type is " + to_string(first ? t1 : t2) +
                                 " that is not a sort");
    }

    /// instantiate_parameters ps (x1:T1)...(xn:Tn)C
    T instantiate_parameters(const std::vector<T>& params, T c) {
        for (const auto& he : params) {
            if (c->k != Term::K::Prod) throw AssertFailure("instantiate_parameters");
            c = subst(he, c->b);
        }
        return c;
    }

    struct SpecConstr {
        std::vector<bool> rel;
        std::string name;
        T ty;
    };
    std::vector<SpecConstr> specialize_inductive_type_constrs(const Ctx& ctx, const T& ty_term) {
        const T ty = whd(ctx, ty_term);
        const T& h = ty->k == Term::K::Appl ? ty->args[0] : ty;
        if (h->k != Term::K::Const || h->ref.k != Ref::K::Ind) throw AssertFailure("specialize_inductive_type_constrs");
        std::vector<T> args;
        if (ty->k == Term::K::Appl) args.assign(ty->args.begin() + 1, ty->args.end());
        const Obj& o = checked_indtys(h->ref);
        if (static_cast<int>(args.size()) < o.leftno) throw AssertFailure("split_nth");
        std::vector<T> left(args.begin(), args.begin() + o.leftno);
        std::vector<SpecConstr> out;
        for (const auto& c : o.types.at(static_cast<std::size_t>(h->ref.a)).constructors)
            out.push_back({c.relevance, c.name, instantiate_parameters(left, c.type)});
        return out;
    }

    struct Abstracted {
        Ctx ctx;
        std::vector<std::pair<std::string, T>> dcl;
        int start, stop;
    };
    Abstracted specialize_and_abstract_constrs(Uri r_uri, int r_len, const Ctx& ctx, const T& ty_term) {
        const auto cl = specialize_inductive_type_constrs(ctx, ty_term);
        const int len = static_cast<int>(ctx.size());
        const Obj& o = obj(r_uri);
        if (o.k != Obj::K::Inductive) throw AssertFailure("specialize_and_abstract_constrs");
        std::vector<Entry> outer;
        for (const auto& it : o.types) outer.push_back(decl(it.name, it.arity));
        Abstracted a{ctx.append(outer), {}, len, len + r_len};
        for (const auto& c : cl) a.dcl.emplace_back(c.name, debruijn(r_uri, r_len, ctx, c.ty));
        return a;
    }

    bool does_not_occur(const Ctx& ctx, int n, int nn, const T& t0) {
        struct DoesOccur {};
        std::function<void(int, const T&)> aux = [&](int k, const T& t) {
            if (t->k == Term::K::Rel) {
                const int m = t->n;
                if (m > n + k && m <= nn + k) throw DoesOccur{};
                if (m <= k || m > nn + k) return;
                const Entry* e = ctx.nth(static_cast<std::size_t>(m - 1 - k));
                if (!e) throw AssertFailure("does_not_occur");
                if (e->def) aux(0, lift_(m - k, e->bo));
                return;
            }
            fold_term(t, k, [](const Entry&, int k) { return k + 1; },
                      [&](int k, int acc, const T& x) {
                          aux(k, x);
                          return acc;
                      },
                      0);
        };
        try {
            aux(0, t0);
            return true;
        } catch (const DoesOccur&) {
            return false;
        }
    }

    std::pair<T, Ctx> eat_lambdas(Ctx ctx, int n, T te) {
        while (true) {
            if (n == 0) return {te, ctx};
            const T w = whd(ctx, te);
            if (n > 0 && w->k == Term::K::Lambda) {
                ctx = ctx.push(decl(w->name, w->a));
                te = w->b;
                --n;
                continue;
            }
            throw AssertFailure("eat_lambdas (" + std::to_string(n) + ", " + to_string(w) + ")");
        }
    }

    std::pair<T, GK> eat_or_subst_lambdas(int n, T te, std::vector<bool> to_be_subst, std::vector<T> args, GK k) {
        std::size_t i = 0;
        while (true) {
            const T w = whd(k.ctx, te);
            if (n > 0 && w->k == Term::K::Lambda && i < to_be_subst.size() && i < args.size()) {
                if (to_be_subst[i]) te = subst(args[i], w->b);
                else {
                    te = w->b;
                    k = shift_k(decl(w->name, w->a), k);
                }
                --n;
                ++i;
                continue;
            }
            return {w, k};
        }
    }

    void check_homogeneous_call(const Ctx& ctx, int indparamsno, int n, Uri uri, const T& reduct, const std::vector<T>& tl) {
        int k = indparamsno;
        for (const auto& x : tl) {
            if (k == 0) break;
            const T w = whd(ctx, x);
            if (w->k == Term::K::Rel && w->n == n - (indparamsno - k)) --k;
            else
                throw TypeCheckerFailure("Argument " + std::to_string(indparamsno - k + 1) + " (of " + std::to_string(indparamsno) +
                                         " fixed) is not homogeneous in appl: " + to_string(reduct));
        }
        if (k != 0) throw TypeCheckerFailure("Non-positive occurence in mutual inductive definition(s) [2] " + string_of_uri(uri));
    }

    /// Inductive types being checked for positivity have indexes x s.t. n < x <= nn.
    bool weakly_positive(const Ctx& ctx0, int n0, int nn0, Uri uri, int indparamsno, Uri posuri, const T& te) {
        const T dummy = sort(Sort{true, {}});
        std::function<T(const T&)> sub = [&](const T& t) -> T {
            if (t->k == Term::K::Const && t->ref.k == Ref::K::Ind && t->ref.inductive && t->ref.a == 0 && t->ref.uri == uri) return dummy;
            if (t->k == Term::K::Appl && t->args[0]->k == Term::K::Const && t->args[0]->ref.k == Ref::K::Ind && t->args[0]->ref.inductive &&
                t->args[0]->ref.a == 0 && t->args[0]->ref.uri == uri) {
                const int lno = t->args[0]->ref.b;
                if (static_cast<int>(t->args.size()) - 1 < lno) throw AssertFailure("split_nth");
                std::vector<T> rargs(t->args.begin() + 1 + lno, t->args.end());
                if (rargs.empty()) return dummy;
                rargs.insert(rargs.begin(), dummy);
                return appl(std::move(rargs));
            }
            return map_term(t, 0, [](const Entry&, int x) { return x; }, [&](int, const T& x) { return sub(x); });
        };
        std::function<bool(const Ctx&, int, int, const T&)> aux = [&](const Ctx& ctx, int n, int nn, const T& te) -> bool {
            const T w = whd(ctx, te);
            if (equal(w, dummy)) return true;
            if (w->k == Term::K::Appl && equal(w->args[0], dummy)) {
                for (std::size_t i = 1; i < w->args.size(); ++i)
                    if (!does_not_occur(ctx, n, nn, w->args[i])) return false;
                return true;
            }
            if (w->k == Term::K::Prod) {
                const Ctx inner = ctx.push(decl(w->name, w->a));
                if (does_not_occur(inner, 0, 1, w->b))
                    // dummy abstraction, so we behave as in the anonimous case
                    return strictly_positive(ctx, n, nn, indparamsno, posuri, w->a) && aux(inner, n + 1, nn + 1, w->b);
                return does_not_occur(ctx, n, nn, w->a) && aux(inner, n + 1, nn + 1, w->b);
            }
            throw TypeCheckerFailure("Malformed inductive constructor type");
        };
        return aux(ctx0, n0, nn0, sub(te));
    }

    bool strictly_positive(const Ctx& ctx, int n, int nn, int indparamsno, Uri posuri, const T& te) {
        const T w = whd(ctx, te);
        if (does_not_occur(ctx, n, nn, w)) return true;
        if (w->k == Term::K::Rel && indparamsno == 0) return true;
        if (w->k == Term::K::Appl && w->args[0]->k == Term::K::Rel && w->args[0]->n > n && w->args[0]->n <= nn) {
            std::vector<T> tl(w->args.begin() + 1, w->args.end());
            check_homogeneous_call(ctx, indparamsno, n, posuri, w, tl);
            for (const auto& x : tl)
                if (!does_not_occur(ctx, n, nn, x)) return false;
            return true;
        }
        if (w->k == Term::K::Prod)
            return does_not_occur(ctx, n, nn, w->a) && strictly_positive(ctx.push(decl(w->name, w->a)), n + 1, nn + 1, indparamsno, posuri, w->b);
        if (w->k == Term::K::Appl && w->args[0]->k == Term::K::Const && w->args[0]->ref.k == Ref::K::Ind) {
            const Ref& r = w->args[0]->ref;
            const Obj& o = checked_indtys(r);
            const auto& it = o.types.at(static_cast<std::size_t>(r.a));
            const bool ok = o.types.size() == 1;
            const std::vector<T> tl(w->args.begin() + 1, w->args.end());
            if (static_cast<int>(tl.size()) < o.leftno) throw AssertFailure("split_nth");
            std::vector<T> lifted;
            for (int i = 0; i < o.leftno; ++i) lifted.push_back(lift_(1, tl[static_cast<std::size_t>(i)]));
            if (!ok) return false;
            for (std::size_t i = static_cast<std::size_t>(o.leftno); i < tl.size(); ++i)
                if (!does_not_occur(ctx, n, nn, tl[i])) return false;
            for (const auto& c : it.constructors)
                if (!weakly_positive(ctx.push(decl(it.name, it.arity)), n + 1, nn + 1, r.uri, indparamsno, posuri, instantiate_parameters(lifted, c.type)))
                    return false;
            return true;
        }
        return false;
    }

    /// the inductive type indexes are s.t. n < x <= nn
    bool are_all_occurrences_positive(Ctx ctx, Uri uri, int indparamsno, int i, int n, int nn, T te) {
        while (true) {
            const T w = whd(ctx, te);
            if (w->k == Term::K::Appl && w->args[0]->k == Term::K::Rel && w->args[0]->n == i) {
                std::vector<T> tl(w->args.begin() + 1, w->args.end());
                check_homogeneous_call(ctx, indparamsno, n, uri, w, tl);
                for (const auto& x : tl)
                    if (!does_not_occur(ctx, n, nn, x)) return false;
                return true;
            }
            if (w->k == Term::K::Rel && w->n == i) {
                if (indparamsno == 0) return true;
                throw TypeCheckerFailure("Non-positive occurence in mutual inductive definition(s) [3] " + string_of_uri(uri));
            }
            if (w->k == Term::K::Prod) {
                const Ctx inner = ctx.push(decl(w->name, w->a));
                if (does_not_occur(inner, 0, 1, w->b)) {
                    if (!strictly_positive(ctx, n, nn, indparamsno, uri, w->a)) return false;
                } else if (!does_not_occur(ctx, n, nn, w->a)) {
                    throw TypeCheckerFailure("Non-positive occurrence in " + to_string(te));
                }
                ctx = inner;
                ++i;
                ++n;
                ++nn;
                te = w->b;
                continue;
            }
            throw TypeCheckerFailure("Malformed inductive constructor type " + string_of_uri(uri));
        }
    }

    T type_of_branch(const Ctx& ctx0, int leftno, const T& outty, const T& cons0, const T& tycons0) {
        std::function<T(int, const Ctx&, const T&, const T&)> aux = [&](int liftno, const Ctx& ctx, const T& cons, const T& tycons) -> T {
            const T w = whd(ctx, tycons);
            if (w->k == Term::K::Const && w->ref.k == Ref::K::Ind) return appl({lift_(liftno, outty), cons});
            if (w->k == Term::K::Appl && w->args[0]->k == Term::K::Const && w->args[0]->ref.k == Ref::K::Ind) {
                if (static_cast<int>(w->args.size()) - 1 < leftno) throw AssertFailure("split_nth");
                std::vector<T> l{lift_(liftno, outty)};
                l.insert(l.end(), w->args.begin() + 1 + leftno, w->args.end());
                l.push_back(cons);
                return appl(std::move(l));
            }
            if (w->k == Term::K::Prod) {
                const T lc = lift_(1, cons);
                T c2;
                if (lc->k == Term::K::Appl) {
                    std::vector<T> l = lc->args;
                    l.push_back(rel(1));
                    c2 = appl(std::move(l));
                } else {
                    c2 = appl({lc, rel(1)});
                }
                return prod(w->name, w->a, aux(liftno + 1, ctx.push(decl(w->name, w->a)), c2, w->b));
            }
            throw AssertFailure("type_of_branch, the contructor has type: " + to_string(w));
        };
        return aux(0, ctx0, cons0, tycons0);
    }

    T type_of(const Ctx& ctx, const T& t) {
        switch (t->k) {
            case Term::K::Rel: {
                const Entry* e = ctx.nth(static_cast<std::size_t>(t->n - 1));
                if (t->n < 1 || !e) throw TypeCheckerFailure("unbound variable " + std::to_string(t->n));
                return lift_(t->n, e->ty);
            }
            case Term::K::Sort: return sort(E.typeof_sort(t->sort));
            case Term::K::Implicit: throw AssertFailure("Implicit found");
            case Term::K::Const: return type_of_constant(t->ref);
            case Term::K::Prod: {
                const T s1 = type_of(ctx, t->a);
                const T s2 = type_of(ctx.push(decl(t->name, t->a)), t->b);
                return sort_of_prod(ctx, t->name, t->a, t->b, s1, s2);
            }
            case Term::K::Lambda: {
                const T s = whd(ctx, type_of(ctx, t->a));
                if (s->k != Term::K::Sort)
                    throw TypeCheckerFailure("Not well-typed lambda-abstraction: the source " + to_string(t->a) +
                                             " should be a type; instead it is a term of type " + to_string(s));
                return prod(t->name, t->a, type_of(ctx.push(decl(t->name, t->a)), t->b));
            }
            case Term::K::LetIn: {
                const T ty_t = type_of(ctx, t->b);
                type_of(ctx, t->a);
                if (!are_convertible(ctx, ty_t, t->a))
                    throw TypeCheckerFailure("The type of " + to_string(t->b) + " is " + to_string(ty_t) + " but it is expected to be " + to_string(t->a));
                const T ty_bo = type_of(ctx.push(Entry{t->name, true, t->a, t->b}), t->c);
                return subst(t->b, ty_bo, true);
            }
            case Term::K::Appl: {
                if (t->args.size() < 2) throw AssertFailure("Appl of length < 2");
                const T ty_he = type_of(ctx, t->args[0]);
                std::vector<std::pair<T, T>> args;
                for (std::size_t i = 1; i < t->args.size(); ++i) args.emplace_back(t->args[i], type_of(ctx, t->args[i]));
                return eat_prods(ctx, t->args[0], ty_he, args);
            }
            case Term::K::Match: return typeof_match(ctx, t);
        }
        throw AssertFailure("typeof");
    }

    T typeof_match(const Ctx& ctx, const T& t) {
        const Ref& r = t->ref;
        if (r.k != Ref::K::Ind) throw AssertFailure("Match on a non inductive reference");
        const T outtype = t->a, term = t->b;
        const std::vector<T>& pl = t->args;
        const T outsort = type_of(ctx, outtype);
        const Obj& o = checked_indtys(r);
        const int leftno = o.leftno;
        const std::size_t constructorsno = o.types.at(static_cast<std::size_t>(r.a)).constructors.size();
        const T ty = whd(ctx, type_of(ctx, term));
        Ref r2;
        std::vector<T> tl;
        if (ty->k == Term::K::Const && ty->ref.k == Ref::K::Ind) r2 = ty->ref;
        else if (ty->k == Term::K::Appl && ty->args[0]->k == Term::K::Const && ty->args[0]->ref.k == Ref::K::Ind) {
            r2 = ty->args[0]->ref;
            tl.assign(ty->args.begin() + 1, ty->args.end());
        } else
            throw TypeCheckerFailure("Case analysis: analysed term " + to_string(term) + " is not an inductive one");
        if (!(r == r2))
            throw TypeCheckerFailure("Case analysys: analysed term type is " + to_string(ty) + ", but is expected to be (an application of) " +
                                     to_string(cnst(r2)));
        if (static_cast<int>(tl.size()) < leftno) throw TypeCheckerFailure(to_string(ty) + " is partially applied");
        const std::vector<T> parameters(tl.begin(), tl.begin() + leftno), arguments(tl.begin() + leftno, tl.end());
        // let's control if the sort elimination is allowed: [(I q1 ... qr)|B]
        T sort_of_ind_type = cnst(r);
        if (!parameters.empty()) {
            std::vector<T> l{cnst(r)};
            l.insert(l.end(), parameters.begin(), parameters.end());
            sort_of_ind_type = appl(std::move(l));
        }
        const T type_of_sort_of_ind_ty = type_of(ctx, sort_of_ind_type);
        check_allowed_sort_elimination(r, ctx, sort_of_ind_type, type_of_sort_of_ind_ty, outsort);
        // let's check if the type of branches are right
        if (pl.size() != constructorsno) throw TypeCheckerFailure("Wrong number of cases in a match");
        for (std::size_t j = 1; j <= pl.size(); ++j) {
            Ref c = r;
            c.k = Ref::K::Con;
            c.b = static_cast<int>(j);
            c.c = r.b;
            c.a = r.a;
            T cons = cnst(c);
            if (!parameters.empty()) {
                std::vector<T> l{cons};
                l.insert(l.end(), parameters.begin(), parameters.end());
                cons = appl(std::move(l));
            }
            const T ty_p = type_of(ctx, pl[j - 1]);
            const T ty_cons = type_of(ctx, cons);
            const T ty_branch = type_of_branch(ctx, leftno, outtype, cons, ty_cons);
            if (!are_convertible(ctx, ty_p, ty_branch))
                throw TypeCheckerFailure("Branch for constructor " + to_string(cnst(c)) + " := " + to_string(pl[j - 1]) + " has type " + to_string(ty_p) +
                                         " not convertible with " + to_string(ty_branch));
        }
        std::vector<T> res{outtype};
        res.insert(res.end(), arguments.begin(), arguments.end());
        res.push_back(term);
        return head_beta_reduce(appl(std::move(res)));
    }

    void check_allowed_sort_elimination(const Ref& r, const Ctx& ctx0, const T& ind0, const T& arity1_0, const T& arity2_0) {
        auto mkapp = [](const T& he, const T& arg) {
            if (he->k == Term::K::Appl) {
                std::vector<T> l = he->args;
                l.push_back(arg);
                return appl(std::move(l));
            }
            return appl({he, arg});
        };
        Ctx ctx = ctx0;
        T ind = ind0, a1 = arity1_0, a2 = arity2_0;
        while (true) {
            const T arity1 = whd(ctx, a1);
            const T arity2 = whd(ctx, a2);
            if (arity1->k == Term::K::Prod && arity2->k == Term::K::Prod) {
                if (!are_convertible(ctx, arity1->a, arity2->a))
                    throw TypeCheckerFailure("In outtype: expected " + to_string(arity1->a) + ", found " + to_string(arity2->a));
                ctx = ctx.push(decl(arity1->name, arity1->a));
                ind = mkapp(lift_(1, ind), rel(1));
                a1 = arity1->b;
                a2 = arity2->b;
                continue;
            }
            if (arity1->k == Term::K::Sort && arity2->k == Term::K::Prod) {
                if (!are_convertible(ctx, arity2->a, ind))
                    throw TypeCheckerFailure("In outtype: expected " + to_string(ind) + ", found " + to_string(arity2->a));
                const T ta = whd(ctx.push(decl(arity2->name, arity2->a)), arity2->b);
                if (ta->k == Term::K::Sort && allowed_sort_elimination(arity1->sort, ta->sort) == Elim::UnitOnly) {
                    const Obj& o = checked_indtys(r);
                    const auto& it = o.types.at(static_cast<std::size_t>(r.a));
                    const bool ok = it.constructors.empty() ||
                                    (o.types.size() == 1 && it.constructors.size() == 1 &&
                                     is_non_recursive_singleton(r, it.name, it.arity, it.constructors[0].type) &&
                                     is_non_informative(o.leftno, it.constructors[0].type));
                    if (!ok) throw TypeCheckerFailure("Sort elimination not allowed: " + to_string(arity1) + " towards " + to_string(ta));
                }
            }
            return;
        }
    }

    T eat_prods(const Ctx& ctx, const T& he, T ty_he, const std::vector<std::pair<T, T>>& args) {
        for (std::size_t i = 0; i < args.size(); ++i) {
            const T w = whd(ctx, ty_he);
            if (w->k != Term::K::Prod) {
                std::vector<T> l{he};
                for (std::size_t j = 0; j < i; ++j) l.push_back(args[j].first);
                throw TypeCheckerFailure("Appl: " + to_string(l.size() > 1 ? appl(l) : he) + " is not a function, it cannot be applied");
            }
            if (!are_convertible(ctx, args[i].second, w->a))
                throw TypeCheckerFailure("Appl: wrong application of " + to_string(he) + ": the argument " + to_string(args[i].first) + " has type " +
                                         to_string(args[i].second) + " but it should have type " + to_string(w->a));
            ty_he = subst(args[i].first, w->b, true);
        }
        return ty_he;
    }

    bool is_non_recursive_singleton(const Ref& r, const std::string& iname, const T& ity, const T& cty0) {
        Ctx ctx = Ctx().push(decl(iname, ity));
        T cty = debruijn(r.uri, 1, Ctx(), cty0);
        int n = static_cast<int>(ctx.size()) - 1, nn = static_cast<int>(ctx.size());
        while (true) {
            const T w = whd(ctx, cty);
            if (w->k == Term::K::Prod) {
                if (!does_not_occur(ctx, n, nn, w->a)) return false;
                ctx = ctx.push(decl(w->name, w->a));
                ++n;
                ++nn;
                cty = w->b;
                continue;
            }
            const T& h = w->k == Term::K::Appl ? w->args[0] : w;
            if (h->k == Term::K::Rel && h->n == nn) return true;
            throw AssertFailure("is_non_recursive_singleton");
        }
    }

    bool is_non_informative(int paramsno, const T& c) {
        auto [ctx, dx] = split_prods(Ctx(), paramsno, c);
        while (true) {
            const T w = whd(ctx, dx);
            if (w->k != Term::K::Prod) return true;
            const T s = type_of(ctx, w->a);
            const bool ok = (s->k == Term::K::Sort && s->sort.prop) ||
                            (s->k == Term::K::Sort && !s->sort.prop && !s->sort.u.empty() && s->sort.u[0].first == Alg::CProp);
            if (!ok) return false;
            ctx = ctx.push(decl(w->name, w->a));
            dx = w->b;
        }
    }

    void check_mutual_inductive_defs(const Obj& o) {
        const Uri uri = o.uri;
        const int leftno = o.leftno;
        // let's check if the arity of the inductive types are well formed
        for (const auto& it : o.types) type_of(Ctx(), it.arity);
        // let's check if the types of the inductive constructors are well formed
        const int len = static_cast<int>(o.types.size());
        std::vector<Entry> tys_items;  // List.rev_map: the last type innermost
        for (auto it = o.types.rbegin(); it != o.types.rend(); ++it) tys_items.push_back(decl(it->name, it->arity));
        const Ctx tys = Ctx::of(tys_items);
        // List.fold_right over the types, i from 1 (the last type gets i = 1)
        int i = 1;
        for (auto it = o.types.rbegin(); it != o.types.rend(); ++it, ++i) {
            auto [context, ty_sort] = split_prods(Ctx(), -1, it->arity);
            std::vector<Entry> ctx_rev = context.items();
            std::reverse(ctx_rev.begin(), ctx_rev.end());
            if (static_cast<int>(ctx_rev.size()) < leftno) throw AssertFailure("split_nth");
            const std::vector<Entry> sx_context_ty_rev(ctx_rev.begin(), ctx_rev.begin() + leftno);
            for (const auto& k : it->constructors) {
                std::vector<bool> k_relev = k.relevance;
                if (static_cast<int>(k_relev.size()) >= leftno) k_relev.erase(k_relev.begin(), k_relev.begin() + leftno);
                const T te0 = debruijn(uri, len, Ctx(), k.type);
                auto [kctx, te] = split_prods(tys, leftno, te0);
                std::vector<Entry> kctx_rev = kctx.items();
                std::reverse(kctx_rev.begin(), kctx_rev.end());
                const std::vector<Entry> chopped(kctx_rev.begin() + static_cast<std::ptrdiff_t>(tys.size()), kctx_rev.end());
                if (static_cast<int>(chopped.size()) < leftno) throw AssertFailure("split_nth");
                const std::vector<Entry> sx_context_te_rev(chopped.begin(), chopped.begin() + leftno);
                Ctx acc;
                for (std::size_t p = 0; p < sx_context_ty_rev.size(); ++p) {
                    const Entry& e1 = sx_context_ty_rev[p];
                    const Entry& e2 = sx_context_te_rev[p];
                    bool convertible = false;
                    if (!e1.def && !e2.def) convertible = are_convertible(acc, e1.ty, e2.ty);
                    else if (e1.def && e2.def) convertible = are_convertible(acc, e1.ty, e2.ty) && are_convertible(acc, e1.bo, e2.bo);
                    if (!convertible) throw TypeCheckerFailure("Mismatch between the left parameters of the constructor and those of its inductive type");
                    acc = acc.push(e1);
                }
                const T con_sort = whd(kctx, type_of(kctx, te));
                const T isort = whd(Ctx(), ty_sort);
                if (con_sort->k == Term::K::Sort && !con_sort->sort.prop && isort->k == Term::K::Sort && !isort->sort.prop) {
                    if (!E.universe_leq(con_sort->sort.u, isort->sort.u))
                        throw TypeCheckerFailure("The type " + to_string(con_sort) + " of the constructor is not included in the inductive type sort " +
                                                 to_string(isort));
                } else if (!(con_sort->k == Term::K::Sort && isort->k == Term::K::Sort)) {
                    throw TypeCheckerFailure("Wrong constructor or inductive arity shape");
                }
                // let's check also the positivity conditions
                if (!are_all_occurrences_positive(kctx, uri, leftno, i + leftno, leftno, len + leftno, te))
                    throw TypeCheckerFailure("Non positive occurence in " + string_of_uri(uri));
                check_relevance(kctx, k_relev, te);
            }
            check_relevance(Ctx(), it->relevance, it->arity);
        }
    }

    void check_relevance(Ctx ctx, const std::vector<bool>& relevance0, T ty) {
        std::size_t i = 0;
        const auto error = [&](const T& t) {
            std::string r;
            for (bool b : relevance0) r += std::string(r.empty() ? "" : ",") + (b ? "true" : "false");
            throw TypeCheckerFailure("Wrong relevance declaration: " + r + " for type: " + to_string(t));
        };
        while (true) {
            const T w = whd(ctx, ty);
            if (w->k == Term::K::Prod) {
                const T s = whd(ctx, type_of(ctx, w->a));
                if (i == relevance0.size()) return;
                if (s->k != Term::K::Sort) throw AssertFailure("Prod: the type " + to_string(s) + " of the source of " + to_string(w->a) + " is not a sort");
                const bool b = relevance0[i];
                if (!b && !s->sort.prop) error(w);
                if (b && s->sort.prop) error(w);
                ctx = ctx.push(decl(w->name, w->a));
                ty = w->b;
                ++i;
                continue;
            }
            if (i != relevance0.size()) error(w);
            return;
        }
    }

    struct NotGuarded : std::runtime_error {
        using std::runtime_error::runtime_error;
    };

    void guarded_by_destructors(Uri r_uri, int r_len, const Ctx& context, const RecFuns& recfuns, const T& t0) {
        std::function<void(const GK&, const T&)> aux;
        auto recursor = [&](const GK& k, const T& t) {
            fold_term(t, k, [](const Entry& e, const GK& k) { return shift_k(e, k); },
                      [&](const GK& k, int acc, const T& x) {
                          aux(k, x);
                          return acc;
                      },
                      0);
        };
        aux = [&](const GK& k, const T& t) {
            try {
                const RecFuns& rf = k.rf;
                if (t->k == Term::K::Rel && is_dangerous(t->n, rf)) throw NotGuarded(to_string(t) + " is a partial application of a fix");
                if (t->k == Term::K::Appl && t->args[0]->k == Term::K::Rel && is_dangerous(t->args[0]->n, rf)) {
                    const int rec_no = assoc(t->args[0]->n, rf).rno;
                    const std::vector<T> tl(t->args.begin() + 1, t->args.end());
                    if (!(static_cast<int>(tl.size()) > rec_no)) throw NotGuarded(to_string(t) + " is a partial application of a fix");
                    const T& rec_arg = tl[static_cast<std::size_t>(rec_no)];
                    if (!is_really_smaller(r_uri, r_len, k, rec_arg))
                        throw NotGuarded("Recursive call " + to_string(t) + ", " + to_string(rec_arg) + " is not smaller.");
                    for (const auto& x : tl) aux(k, x);
                    return;
                }
                if (t->k == Term::K::Appl && t->args[0]->k == Term::K::Rel && is_unfolded(t->args[0]->n, rf)) {
                    const std::vector<bool>& fa = assoc(t->args[0]->n, rf).fixed;
                    for (std::size_t i = 1; i < t->args.size(); ++i) {
                        const bool b = i - 1 < fa.size() ? fa[i - 1] : false;
                        if (!b) aux(k, t->args[i]);
                    }
                    return;
                }
                if (t->k == Term::K::Rel) {
                    const Entry* e = k.ctx.nth(static_cast<std::size_t>(t->n - 1));
                    if (!e) throw AssertFailure("guarded_by_destructors: unbound");
                    if (e->def) aux(k, lift_(t->n, e->bo));
                    return;
                }
                if (t->k == Term::K::Appl && t->args[0]->k == Term::K::Const && t->args[0]->ref.k == Ref::K::Fix) {
                    const Ref& r = t->args[0]->ref;
                    const std::vector<T> args(t->args.begin() + 1, t->args.end());
                    bool some_not_guarded = false;
                    for (const auto& a : args) {
                        try {
                            aux(k, a);
                        } catch (const NotGuarded&) {
                            some_not_guarded = true;
                            break;
                        }
                    }
                    if (some_not_guarded) {
                        const Obj& fo = checked_fixes(r);
                        std::vector<Entry> ctx_tys;
                        std::vector<T> bos;
                        const int fl_len = static_cast<int>(fo.funs.size());
                        for (const auto& f : fo.funs) ctx_tys.push_back(decl(f.name, f.type));
                        for (const auto& f : fo.funs) bos.push_back(debruijn(r.uri, fl_len, k.ctx, f.body));
                        int j = INT_MAX;
                        for (const auto& f : fo.funs) j = std::min(j, f.recno);
                        const int ctx_len = static_cast<int>(k.ctx.size());
                        // we may look for fixed params not only up to j ...
                        const std::vector<bool> fa = fixed_args(bos, j, ctx_len, ctx_len + fl_len);
                        for (std::size_t i = 0; i < args.size(); ++i) {
                            const bool b = i < fa.size() ? fa[i] : false;
                            if (!b) aux(k, args[i]);
                        }
                        const Ctx context2 = k.ctx.append(ctx_tys);
                        const int ctx_len2 = static_cast<int>(context2.size());
                        RecFuns extra;
                        for (std::size_t i = 0; i < ctx_tys.size(); ++i) extra.push_back({ctx_len2 - static_cast<int>(i), RecEntry{RecEntry::K::UnfFix, 0, fa}});
                        RecFuns rf2 = extra;
                        rf2.insert(rf2.end(), k.rf.begin(), k.rf.end());
                        const GK new_k{context2, rf2, k.x};
                        for (std::size_t fno = 0; fno < bos.size(); ++fno) {
                            auto bo_and_k = eat_or_subst_lambdas(j, bos[fno], fa, args, new_k);
                            if (static_cast<int>(fno) == r.a && static_cast<int>(args.size()) > r.b &&
                                // case where the recursive argument is already really_smaller
                                is_really_smaller(r_uri, r_len, k, args[static_cast<std::size_t>(r.b)])) {
                                auto [bo, nk] = bo_and_k;
                                auto [bo2, context3] = eat_lambdas(nk.ctx, r.b + 1 - j, bo);
                                // the new part of the context, innermost first
                                const std::size_t new_part = context3.size() - nk.ctx.size();
                                std::vector<Entry> items = context3.items();
                                GK kk = nk;
                                for (std::size_t q = new_part; q-- > 0;) kk = shift_k(items[q], kk);
                                kk.rf.insert(kk.rf.begin(), {1, RecEntry{RecEntry::K::Safe, 0, {}}});
                                aux(kk, bo2);
                            } else {
                                aux(bo_and_k.second, bo_and_k.first);
                            }
                        }
                    }
                    return;
                }
                // (an extension of Matita's check, as Coq's guard checker has: a match applied to
                // arguments — the convoy a dependent match generalises its context with — passes
                // each argument smaller than the recursive one to the λ of each case binding it)
                if (t->k == Term::K::Appl && t->args[0]->k == Term::K::Match && t->args[0]->ref.k == Ref::K::Ind && t->args[0]->ref.inductive) {
                    const T& m = t->args[0];
                    std::vector<bool> smaller;
                    bool any = false;
                    for (std::size_t i = 1; i < t->args.size(); ++i) {
                        smaller.push_back(is_really_smaller(r_uri, r_len, k, t->args[i]));
                        any = any || smaller.back();
                    }
                    if (any) {
                        for (std::size_t i = 1; i < t->args.size(); ++i) aux(k, t->args[i]);
                        aux(k, m->a);
                        aux(k, m->b);
                        const T w = whd(k.ctx, m->b);
                        const T& h = w->k == Term::K::Appl ? w->args[0] : w;
                        const bool sc_safe = h->k == Term::K::Rel && (is_safe(h->n, k.rf) || h->n == k.x);
                        const Abstracted ab = specialize_and_abstract_constrs(r_uri, r_len, k.ctx, type_of(k.ctx, m->b));
                        if (m->args.size() != ab.dcl.size()) throw AssertFailure("List.iter2");
                        for (std::size_t i = 0; i < m->args.size(); ++i) {
                            std::vector<bool> rl = recursive_args(ab.ctx, ab.start, ab.stop, ab.dcl[i].second);
                            if (!sc_safe) rl.assign(rl.size(), false);
                            rl.insert(rl.end(), smaller.begin(), smaller.end());
                            std::pair<T, GK> pk;
                            try {
                                pk = get_new_safes(k, m->args[i], rl);
                            } catch (const AssertFailure&) {  // (a case that is no λ there: no safe variables)
                                aux(k, m->args[i]);
                                continue;
                            }
                            aux(pk.second, pk.first);
                        }
                        return;
                    }
                }
                if (t->k == Term::K::Match && t->ref.k == Ref::K::Ind && t->ref.inductive) {
                    const T w = whd(k.ctx, t->b);
                    const T& h = w->k == Term::K::Appl ? w->args[0] : w;
                    if (h->k == Term::K::Rel && (is_safe(h->n, rf) || h->n == k.x)) {
                        const T ty = type_of(k.ctx, t->b);
                        const Abstracted ab = specialize_and_abstract_constrs(r_uri, r_len, k.ctx, ty);
                        aux(k, t->a);
                        if (w->k == Term::K::Appl)
                            for (std::size_t i = 1; i < w->args.size(); ++i) aux(k, w->args[i]);
                        if (t->args.size() != ab.dcl.size()) throw AssertFailure("List.iter2");
                        for (std::size_t i = 0; i < t->args.size(); ++i) {
                            const auto rl = recursive_args(ab.ctx, ab.start, ab.stop, ab.dcl[i].second);
                            auto [p, nk] = get_new_safes(k, t->args[i], rl);
                            aux(nk, p);
                        }
                        return;
                    }
                    recursor(k, t);
                    return;
                }
                recursor(k, t);
            } catch (const NotGuarded&) {
                const T t2 = whd(k.ctx, t, 0);
                if (equal(t, t2)) throw;
                aux(k, t2);
            }
        };
        try {
            aux(GK{context, recfuns, 1}, t0);
        } catch (const NotGuarded& e) {
            throw TypeCheckerFailure(e.what());
        }
    }

    bool guarded_by_constructors(const Ctx& ctx0, const T& t0, Uri indURI, int indlen, int nn0) {
        std::function<bool(const Ctx&, int, int, bool, const T&)> aux = [&](const Ctx& ctx, int n, int nn, bool h, const T& te) -> bool {
            const T w = whd(ctx, te);
            switch (w->k) {
                case Term::K::Rel: return (w->n > n && w->n <= nn) ? h : true;
                case Term::K::Sort:
                case Term::K::Implicit:
                case Term::K::Prod:
                case Term::K::LetIn: throw AssertFailure("17");
                case Term::K::Lambda: return does_not_occur(ctx, n, nn, w->a) && aux(ctx.push(decl(w->name, w->a)), n + 1, nn + 1, h, w->b);
                case Term::K::Const:
                    if (w->ref.k == Ref::K::Ind) throw AssertFailure("17");
                    if (w->ref.k == Ref::K::Con) return true;
                    return does_not_occur(ctx, n, nn, w);
                case Term::K::Match: {
                    if (!does_not_occur(ctx, n, nn, w->a) || !does_not_occur(ctx, n, nn, w->b)) return false;
                    for (const auto& p : w->args)
                        if (!aux(ctx, n, nn, h, p)) return false;
                    return true;
                }
                case Term::K::Appl: {
                    const T& he = w->args[0];
                    if (he->k == Term::K::Rel && he->n > n && he->n <= nn) {
                        if (!h) return false;
                        for (std::size_t i = 1; i < w->args.size(); ++i)
                            if (!does_not_occur(ctx, n, nn, w->args[i])) return false;
                        return true;
                    }
                    if (he->k == Term::K::Const && he->ref.k == Ref::K::Con) {
                        const T ty_t = type_of(ctx, w);
                        const Abstracted ab = specialize_and_abstract_constrs(indURI, indlen, ctx, ty_t);
                        const auto& dc = ab.dcl.at(static_cast<std::size_t>(he->ref.b - 1)).second;
                        const auto rec_params = recursive_args(ab.ctx, ab.start, ab.stop, dc);
                        const int paramsno = he->ref.c;
                        if (static_cast<int>(w->args.size()) - 1 < paramsno) throw AssertFailure("split_nth");
                        std::size_t q = 0;
                        for (std::size_t i = 1 + static_cast<std::size_t>(paramsno); i < w->args.size(); ++i, ++q) {
                            if (q >= rec_params.size()) throw AssertFailure("Too many args for constructor");
                            if (!aux(ctx, n, nn, rec_params[q], w->args[i])) return false;
                        }
                        return true;
                    }
                    if (he->k == Term::K::Match) {
                        for (std::size_t i = 1; i < w->args.size(); ++i)
                            if (!does_not_occur(ctx, n, nn, w->args[i])) return false;
                        if (!does_not_occur(ctx, n, nn, he->a) || !does_not_occur(ctx, n, nn, he->b)) return false;
                        for (const auto& p : he->args)
                            if (!aux(ctx, n, nn, h, p)) return false;
                        return true;
                    }
                    return does_not_occur(ctx, n, nn, w);
                }
            }
            return true;
        };
        return aux(ctx0, 0, nn0, false, t0);
    }

    std::vector<bool> recursive_args(Ctx ctx, int n, int nn, T te) {
        std::vector<bool> out;
        while (true) {
            const T w = whd(ctx, te);
            if (w->k == Term::K::Rel || w->k == Term::K::Appl || w->k == Term::K::Const) return out;
            if (w->k != Term::K::Prod) throw AssertFailure("recursive_args: " + to_string(w));
            out.push_back(!does_not_occur(ctx, n, nn, w->a));
            ctx = ctx.push(decl(w->name, w->a));
            ++n;
            ++nn;
            te = w->b;
        }
    }

    std::pair<T, GK> get_new_safes(GK k, T p, const std::vector<bool>& rl) {
        std::size_t i = 0;
        while (true) {
            const T w = whd(k.ctx, p);
            if (i == rl.size()) return {w, k};
            if (w->k != Term::K::Lambda) throw AssertFailure("Ill formed pattern");
            if (rl[i]) k.rf.insert(k.rf.begin(), {0, RecEntry{RecEntry::K::Safe, 0, {}}});
            k = shift_k(decl(w->name, w->a), k);
            p = w->b;
            ++i;
        }
    }

    bool is_really_smaller(Uri r_uri, int r_len, const GK& k, const T& te) {
        const T w = whd(k.ctx, te);
        switch (w->k) {
            case Term::K::Rel: return is_safe(w->n, k.rf);
            case Term::K::Lambda: return is_really_smaller(r_uri, r_len, shift_k(decl(w->name, w->a), k), w->b);
            case Term::K::Appl: return is_really_smaller(r_uri, r_len, k, w->args[0]);
            case Term::K::Implicit: throw AssertFailure("is_really_smaller: Implicit");
            case Term::K::Match: {
                if (w->ref.k != Ref::K::Ind) return false;
                const T& term = w->b;
                const T& h = term->k == Term::K::Appl ? term->args[0] : term;
                if (h->k == Term::K::Rel && (is_safe(h->n, k.rf) || h->n == k.x)) {
                    if (!w->ref.inductive) {
                        for (const auto& p : w->args)
                            if (!is_really_smaller(r_uri, r_len, k, p)) return false;
                        return true;
                    }
                    const T ty = type_of(k.ctx, term);
                    const Abstracted ab = specialize_and_abstract_constrs(r_uri, r_len, k.ctx, ty);
                    if (ab.dcl.size() != w->args.size()) throw AssertFailure("List.for_all2");
                    for (std::size_t i = 0; i < w->args.size(); ++i) {
                        const auto rl = recursive_args(ab.ctx, ab.start, ab.stop, ab.dcl[i].second);
                        auto [e, nk] = get_new_safes(k, w->args[i], rl);
                        if (!is_really_smaller(r_uri, r_len, nk, e)) return false;
                    }
                    return true;
                }
                for (const auto& p : w->args)
                    if (!is_really_smaller(r_uri, r_len, k, p)) return false;
                return true;
            }
            default: return false;
        }
    }

    std::optional<std::pair<Uri, int>> returns_a_coinductive(Ctx ctx, T ty) {
        while (true) {
            const T w = whd(ctx, ty);
            const T& h = w->k == Term::K::Appl ? w->args[0] : w;
            if (h->k == Term::K::Const && h->ref.k == Ref::K::Ind && !h->ref.inductive)
                return std::make_pair(h->ref.uri, static_cast<int>(checked_indtys(h->ref).types.size()));
            if (w->k == Term::K::Prod) {
                ctx = ctx.push(decl(w->name, w->a));
                ty = w->b;
                continue;
            }
            return std::nullopt;
        }
    }

    T type_of_constant(const Ref& r) {
        const Obj& o = obj(r.uri);
        auto error = []() -> T { throw TypeCheckerFailure("Inconsistent cached infos in reference"); };
        if (o.k == Obj::K::Inductive && r.k == Ref::K::Ind) {
            if (o.inductive != r.inductive || o.leftno != r.b) return error();
            return o.types.at(static_cast<std::size_t>(r.a)).arity;
        }
        if (o.k == Obj::K::Inductive && r.k == Ref::K::Con) {
            if (o.leftno != r.c) return error();
            return o.types.at(static_cast<std::size_t>(r.a)).constructors.at(static_cast<std::size_t>(r.b - 1)).type;
        }
        if (o.k == Obj::K::Fixpoint && !o.inductive && r.k == Ref::K::CoFix) return o.funs.at(static_cast<std::size_t>(r.a)).type;
        if (o.k == Obj::K::Fixpoint && o.inductive && r.k == Ref::K::Fix) {
            const auto& f = o.funs.at(static_cast<std::size_t>(r.a));
            if (o.height != r.c || f.recno != r.b) return error();
            return f.type;
        }
        if (o.k == Obj::K::Constant && !o.body && r.k == Ref::K::Decl) return o.type;
        if (o.k == Obj::K::Constant && o.body && r.k == Ref::K::Def) {
            if (o.height != r.a) return error();
            return o.type;
        }
        throw AssertFailure("type_of_constant: environment/reference: " + to_string(r));
    }

    int height_of_term(const std::vector<T>& tl) {
        int h = 0;
        std::function<void(const T&)> aux = [&](const T& t) {
            switch (t->k) {
                case Term::K::Rel:
                case Term::K::Sort: return;
                case Term::K::Implicit: throw AssertFailure("height_of_term: Implicit");
                case Term::K::Const: h = std::max(h, obj(t->ref.uri).height); return;
                case Term::K::Prod:
                case Term::K::Lambda:
                    aux(t->a);
                    aux(t->b);
                    return;
                case Term::K::LetIn:
                    aux(t->a);
                    aux(t->b);
                    aux(t->c);
                    return;
                case Term::K::Appl:
                    for (const auto& x : t->args) aux(x);
                    return;
                case Term::K::Match:
                    aux(t->a);
                    aux(t->b);
                    for (const auto& x : t->args) aux(x);
                    return;
            }
        };
        for (const auto& t : tl) aux(t);
        return 1 + h;
    }

    int height_of_obj_kind(const Obj& o) {
        if (o.k == Obj::K::Inductive || (o.k == Obj::K::Constant && !o.body) || (o.k == Obj::K::Fixpoint && !o.inductive)) return 0;
        if (o.k == Obj::K::Fixpoint) {
            std::vector<T> l;
            const int n = static_cast<int>(o.funs.size());
            for (const auto& f : o.funs) {
                l.push_back(f.type);
                l.push_back(debruijn(o.uri, n, Ctx(), f.body));
            }
            return height_of_term(l);
        }
        return height_of_term({o.body, o.type});
    }

    void typecheck_obj(const Obj& o) {
        // height must be checked since it is not only an optimization during reduction
        const int iheight = height_of_obj_kind(o);
        if (o.height != iheight)
            throw TypeCheckerFailure("the declared object height (" + std::to_string(o.height) + ") is not the inferred one (" + std::to_string(iheight) + ")");
        switch (o.k) {
            case Obj::K::Constant: {
                type_of(Ctx(), o.type);
                if (o.body) {
                    const T ty_te = type_of(Ctx(), o.body);
                    if (!are_convertible(Ctx(), ty_te, o.type))
                        throw TypeCheckerFailure("the type of the body is not convertible with the declared one. inferred type: " + to_string(ty_te) +
                                                 " expected type: " + to_string(o.type));
                }
                check_relevance(Ctx(), o.relevance, o.type);
                return;
            }
            case Obj::K::Inductive: check_mutual_inductive_defs(o); return;
            case Obj::K::Fixpoint: {
                std::vector<Entry> types;  // the first function outermost
                for (const auto& f : o.funs) {
                    type_of(Ctx(), f.type);
                    check_relevance(Ctx(), f.relevance, f.type);
                    types.insert(types.begin(), decl(f.name, f.type));
                }
                const Ctx tctx = Ctx::of(types);
                const int len = static_cast<int>(types.size());
                for (const auto& f : o.funs) {
                    const T bo = debruijn(o.uri, len, Ctx(), f.body);
                    const T ty_bo = type_of(tctx, bo);
                    if (!are_convertible(tctx, ty_bo, f.type)) throw TypeCheckerFailure("(Co)Fix: ill-typed bodies");
                    if (o.inductive) {
                        auto [m, context] = eat_lambdas(tctx, f.recno + 1, bo);
                        const Entry* he = context.nth(0);
                        if (!he || he->def) throw AssertFailure("Fix: the recursive argument");
                        const T w = whd(context.drop(1), he->ty);
                        const T& h = w->k == Term::K::Appl ? w->args[0] : w;
                        if (h->k != Term::K::Const || h->ref.k != Ref::K::Ind) throw TypeCheckerFailure("Fix: the recursive argument is not inductive");
                        const Uri r_uri = h->ref.uri;
                        const int r_len = static_cast<int>(checked_indtys(h->ref).types.size());
                        // guarded by destructors conditions D{f,k,x,M}
                        // (x+2, the last function), (x+3, the one before), …: kl is built in reverse
                        RecFuns rf;
                        int idx = f.recno + 2;
                        for (auto g = o.funs.rbegin(); g != o.funs.rend(); ++g) rf.push_back({idx++, RecEntry{RecEntry::K::Evil, g->recno, {}}});
                        guarded_by_destructors(r_uri, r_len, context, rf, m);
                    } else {
                        auto co = returns_a_coinductive(Ctx(), f.type);
                        if (!co) throw TypeCheckerFailure("CoFix: does not return a coinductive type");
                        // guarded by constructors conditions C{f,M}
                        if (!guarded_by_constructors(tctx, bo, co->first, co->second, len))
                            throw TypeCheckerFailure("CoFix: not guarded by constructors");
                    }
                }
                return;
            }
        }
    }
};

std::vector<bool> Kernel::get_relevance(const Ctx& ctx, const T& t, const std::vector<T>& args) {
    T ty = type_of(ctx, t);
    std::vector<bool> out;
    for (std::size_t i = 0; i < args.size(); ++i) {
        const T w = whd(ctx, ty);
        if (w->k != Term::K::Prod) throw TypeCheckerFailure("Appl: " + to_string(t) + " is not a function, it cannot be applied");
        const T s = whd(ctx, type_of(ctx, w->a));
        if (s->k != Term::K::Sort) throw TypeCheckerFailure("Prod: the type " + to_string(s) + " of the source of " + to_string(w->a) + " is not a sort");
        out.push_back(!s->sort.prop);
        ty = subst(args[i], w->b, true);
    }
    return out;
}

}  // namespace

void typecheck_obj(Environment& env, const Obj& o) {
    Kernel k(env);
    k.typecheck_obj(o);
}

namespace {
Ctx ctx_of(const Context& c) {
    std::vector<Entry> items;
    for (const auto& h : c) items.push_back(Entry{h.name, h.body != nullptr, h.type, h.body});
    return Ctx::of(items);
}
}  // namespace

T whd(Environment& env, const Context& ctx, const T& t) { return Kernel(env).whd(ctx_of(ctx), t); }
T type_of(Environment& env, const Context& ctx, const T& t) { return Kernel(env).type_of(ctx_of(ctx), t); }
bool are_convertible(Environment& env, const Context& ctx, const T& a, const T& b) { return Kernel(env).are_convertible(ctx_of(ctx), a, b); }
int height_of(Environment& env, const Obj& o) { return Kernel(env).height_of_obj_kind(o); }
std::vector<bool> relevance_of_type(Environment& env, const Context& ctx0, const T& ty0) {
    Kernel k(env);
    Ctx ctx = ctx_of(ctx0);
    T ty = ty0;
    std::vector<bool> out;
    while (true) {
        const T w = k.whd(ctx, ty);
        if (w->k != Term::K::Prod) return out;
        const T s = k.whd(ctx, k.type_of(ctx, w->a));
        out.push_back(!(s->k == Term::K::Sort && s->sort.prop));
        ctx = ctx.push(decl(w->name, w->a));
        ty = w->b;
    }
}
T lift(int n, const T& t) { return n == 0 ? t : lift_from(1, n, t); }
T subst1(const T& a, const T& t) { return subst(a, t); }

// ================================================================ the S-expressions

namespace {

struct Sexp {
    bool atom = false;
    bool str = false;
    std::string text;
    std::vector<Sexp> kids;
};

class SexpReader {
public:
    explicit SexpReader(const std::string& s) : s_(s) {}
    Sexp read() {
        skip();
        if (p_ >= s_.size()) throw std::invalid_argument("sexp: end of input");
        if (s_[p_] == '(') {
            ++p_;
            Sexp out;
            while (true) {
                skip();
                if (p_ >= s_.size()) throw std::invalid_argument("sexp: unbalanced");
                if (s_[p_] == ')') {
                    ++p_;
                    return out;
                }
                out.kids.push_back(read());
            }
        }
        Sexp a;
        a.atom = true;
        if (s_[p_] == '"') {
            a.str = true;
            ++p_;
            while (p_ < s_.size() && s_[p_] != '"') {
                if (s_[p_] == '\\' && p_ + 1 < s_.size()) ++p_;
                a.text += s_[p_++];
            }
            ++p_;
            return a;
        }
        while (p_ < s_.size() && !std::isspace(static_cast<unsigned char>(s_[p_])) && s_[p_] != '(' && s_[p_] != ')') a.text += s_[p_++];
        return a;
    }

private:
    void skip() {
        while (p_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[p_]))) ++p_;
    }
    const std::string& s_;
    std::size_t p_ = 0;
};

[[noreturn]] void bad(const std::string& why) { throw std::invalid_argument("sexp: " + why); }
const std::string& head(const Sexp& s) {
    if (s.atom || s.kids.empty() || !s.kids[0].atom) bad("expected (Head …)");
    return s.kids[0].text;
}
int num(const Sexp& s) { return std::stoi(s.text); }

Ref read_ref(const Sexp& s) {
    if (head(s) != "Ref" || s.kids.size() != 3) bad("Ref");
    Ref r;
    r.uri = uri_of_string(s.kids[1].text);
    const Sexp& sp = s.kids[2];
    if (sp.atom) {
        r.k = Ref::K::Decl;
        return r;
    }
    const std::string& h = head(sp);
    if (h == "Def") r.k = Ref::K::Def, r.a = num(sp.kids[1]);
    else if (h == "Fix") r.k = Ref::K::Fix, r.a = num(sp.kids[1]), r.b = num(sp.kids[2]), r.c = num(sp.kids[3]);
    else if (h == "CoFix") r.k = Ref::K::CoFix, r.a = num(sp.kids[1]);
    else if (h == "Ind") r.k = Ref::K::Ind, r.inductive = sp.kids[1].text == "true", r.a = num(sp.kids[2]), r.b = num(sp.kids[3]);
    else if (h == "Con") r.k = Ref::K::Con, r.a = num(sp.kids[1]), r.b = num(sp.kids[2]), r.c = num(sp.kids[3]);
    else bad("reference spec " + h);
    return r;
}

T read_term(const Sexp& s) {
    const std::string& h = head(s);
    if (h == "Rel") return rel(num(s.kids[1]));
    if (h == "Appl") {
        std::vector<T> l;
        for (std::size_t i = 1; i < s.kids.size(); ++i) l.push_back(read_term(s.kids[i]));
        return appl(std::move(l));
    }
    if (h == "Prod") return prod(s.kids[1].text, read_term(s.kids[2]), read_term(s.kids[3]));
    if (h == "Lambda") return lambda(s.kids[1].text, read_term(s.kids[2]), read_term(s.kids[3]));
    if (h == "LetIn") return letin(s.kids[1].text, read_term(s.kids[2]), read_term(s.kids[3]), read_term(s.kids[4]));
    if (h == "Const") return cnst(read_ref(s.kids[1]));
    if (h == "Sort") {
        const Sexp& x = s.kids[1];
        if (x.atom) return sort(Sort{true, {}});
        Universe u;
        for (std::size_t i = 1; i < x.kids.size(); ++i) {
            const std::string& a = head(x.kids[i]);
            u.emplace_back(a == "Type" ? Alg::Type : a == "Succ" ? Alg::Succ : Alg::CProp, uri_of_string(x.kids[i].kids[1].text));
        }
        return sort(Sort{false, std::move(u)});
    }
    if (h == "Implicit") {
        Term t;
        t.k = Term::K::Implicit;
        return std::make_shared<const Term>(std::move(t));
    }
    if (h == "Match") {
        std::vector<T> pl;
        for (const auto& p : s.kids[4].kids) pl.push_back(read_term(p));
        return match(read_ref(s.kids[1]), read_term(s.kids[2]), read_term(s.kids[3]), std::move(pl));
    }
    bad("term " + h);
}

std::vector<bool> read_rel(const Sexp& s) {
    std::vector<bool> out;
    for (const auto& b : s.kids) out.push_back(b.text == "t");
    return out;
}

}  // namespace

Obj parse_obj(const std::string& text) {
    SexpReader rd(text);
    const Sexp s = rd.read();
    if (head(s) != "Obj" || s.kids.size() != 4) bad("Obj");
    Obj o;
    o.uri = uri_of_string(s.kids[1].text);
    o.height = num(s.kids[2]);
    const Sexp& k = s.kids[3];
    const std::string& h = head(k);
    if (h == "Constant") {
        o.k = Obj::K::Constant;
        o.relevance = read_rel(k.kids[1]);
        o.name = k.kids[2].text;
        if (!(k.kids[3].atom && k.kids[3].text == "None")) o.body = read_term(k.kids[3]);
        o.type = read_term(k.kids[4]);
    } else if (h == "Fixpoint") {
        o.k = Obj::K::Fixpoint;
        o.inductive = k.kids[1].text == "true";
        o.projection = k.kids[2].text == "Projection";
        for (std::size_t i = 3; i < k.kids.size(); ++i) {
            const Sexp& f = k.kids[i];
            o.funs.push_back(FixFun{read_rel(f.kids[1]), f.kids[2].text, num(f.kids[3]), read_term(f.kids[4]), read_term(f.kids[5])});
        }
    } else if (h == "Inductive") {
        o.k = Obj::K::Inductive;
        o.inductive = k.kids[1].text == "true";
        o.leftno = num(k.kids[2]);
        for (std::size_t i = 3; i < k.kids.size(); ++i) {
            const Sexp& t = k.kids[i];
            InductiveType it{read_rel(t.kids[1]), t.kids[2].text, read_term(t.kids[3]), {}};
            for (std::size_t j = 4; j < t.kids.size(); ++j)
                it.constructors.push_back({read_rel(t.kids[j].kids[1]), t.kids[j].kids[2].text, read_term(t.kids[j].kids[3])});
            o.types.push_back(std::move(it));
        }
    } else {
        bad("object kind " + h);
    }
    return o;
}

}  // namespace matita
