// formallogic -- Christine: the type checker (lib/christine/typechecker.ex): inference,
// checking, reduction (β, ι, the unfolding of fixpoints), normalization, equality.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <cstdlib>
#include <functional>
#include <unordered_map>
#include <algorithm>

#include "christine/christine.hpp"

namespace christine {

namespace {

using Clock = std::chrono::steady_clock;

// ---------------------------------------------------------------- sharing (call by need)
//
// The reducer substitutes arguments unevaluated (call by name): an argument used twice is
// reduced twice, and a constructor's arguments stay unevaluated inside it, so a computation such
// as a binary multiplication re-evaluates its operands at every digit -- exponential.  Terms are
// immutable and substitution shares the argument's node, so remembering the weak-head (and the
// normal) form of each node, in the environment it was reduced in, makes every argument reduced
// at most once: call by need.  The memo lives for one outermost reduction (Sharing below) and
// keeps the nodes and environments it is keyed on alive, so no address is reused meanwhile.

struct MemoKey {
    const void* term;
    const void* ctx;
    const void* defs;
    const void* env;
    const void* mods;
    bool operator==(const MemoKey&) const = default;
};
struct MemoHash {
    std::size_t operator()(const MemoKey& k) const {
        std::size_t h = std::hash<const void*>()(k.term);
        for (const void* p : {k.ctx, k.defs, k.env, k.mods}) h = h * 1000003u ^ std::hash<const void*>()(p);
        return h;
    }
};
struct Memo {
    std::unordered_map<MemoKey, T, MemoHash> whnf, nf;
    /// the nodes substituted for a variable (an argument, a constructor's field): the shared ones,
    /// the only ones remembered -- a node built by a substitution is reduced once anyway
    std::unordered_map<const void*, T> shared;
    std::unordered_map<const void*, std::shared_ptr<const void>> envs;
    int depth = 0;
};
thread_local Memo memo;

void keep(const Env& e) {
    for (auto p : {e.ctx.identity(), e.defs.identity(), e.env.identity(), e.name_to_mod.identity()})
        if (p) memo.envs.emplace(p.get(), p);
}
/// t is about to be substituted for a variable: its forms are worth remembering
const T& share(const T& t) {
    if (memo.depth > 0 && t && (t->k == Node::K::App || t->k == Node::K::Var || t->k == Node::K::Ind || t->k == Node::K::Fixpoint ||
                                t->k == Node::K::Let))
        memo.shared.emplace(t.get(), t);
    return t;
}
bool is_shared(const T& t) { return memo.shared.contains(t.get()); }
MemoKey key_of(const Env& e, const T& t) {
    return {t.get(), e.ctx.identity().get(), e.defs.identity().get(), e.env.identity().get(), e.name_to_mod.identity().get()};
}

/// the extent of one outermost reduction: the memo is emptied when it ends (or throws)
struct Sharing {
    Sharing() { ++memo.depth; }
    ~Sharing() {
        if (--memo.depth == 0) {
            memo.whnf.clear();
            memo.nf.clear();
            memo.shared.clear();
            memo.envs.clear();
        }
    }
    Sharing(const Sharing&) = delete;
    Sharing& operator=(const Sharing&) = delete;
};

Env with_deadline(const Env& e) {
    if (e.deadline) return e;
    Env x = e;
    x.deadline = Clock::now() + std::chrono::milliseconds(10000);
    return x;
}

T err_unbound(const std::string& name) { return error("unbound_variable", var(name), "error(unbound: " + name + ")"); }
T err_tagged(const std::string& tag, const T& payload) {
    if (tag == "application_requires_pi") return error(tag, payload, "error(not_a_function: " + to_string(payload) + ")");
    return error(tag, payload, "error(" + tag + ")");
}

std::string prefix_of(const std::string& mod) { return mod == "local" ? "" : mod + "."; }

const T* find_def(const Env& e, const std::string& name) {
    if (const auto* mod = e.name_to_mod.get(name)) {
        if (const T* v = e.defs.get(prefix_of(*mod) + name)) return v;
        return e.defs.get(name);
    }
    return e.defs.get(name);
}

const T* find_ctor_def(const Env& e, const std::string& name) {
    if (const T* v = e.defs.get(name)) return v;
    const auto* mod = e.name_to_mod.get(name);
    if (!mod) return nullptr;
    const std::string prefix = prefix_of(*mod), suffix = "." + name;
    for (const auto& [k, v] : e.defs.map())
        if (k.rfind(prefix, 0) == 0 && k.size() >= suffix.size() && k.compare(k.size() - suffix.size(), suffix.size(), suffix) == 0) return &v;
    return nullptr;
}

const T* find_global_ty(const Env& e, const std::string& name) {
    if (const T* v = e.global_ctx.get(name)) return v;
    if (const auto* mod = e.name_to_mod.get(name)) return e.global_ctx.get(prefix_of(*mod) + name);
    return nullptr;
}

IndP find_inductive(const Env& e, const std::string& name) {
    if (const IndP* v = e.env.get(name)) return *v;
    if (const auto* mod = e.name_to_mod.get(name))
        if (const IndP* v = e.env.get(prefix_of(*mod) + name)) return *v;
    return nullptr;
}

bool constructor_def(const T& t) {
    if (is(t, Node::K::Constr)) return true;
    if (is(t, Node::K::Lam)) return constructor_def(t->b);
    return false;
}

std::pair<T, std::vector<T>> peel(const T& t) {
    std::vector<T> args;
    T f = t;
    while (is(f, Node::K::App)) {
        args.insert(args.begin(), f->b);
        f = f->a;
    }
    return {f, args};
}

std::pair<T, std::vector<std::string>> collect_lams(const T& t) {
    std::vector<std::string> ps;
    T b = t;
    while (is(b, Node::K::Lam)) {
        ps.push_back(b->name);
        b = b->b;
    }
    return {b, ps};
}

std::optional<std::string> head_name(const T& t) {
    if (is(t, Node::K::Var)) return t->name;
    if (is(t, Node::K::Inductive)) return t->ind->name;
    if (is(t, Node::K::App)) return head_name(t->a);
    return std::nullopt;
}

T with_term(const T& ind, const T& term) {  // %{ind | term: term}
    return ind_elim(ind->ind, ind->a, ind->args, term, ind->fix_name, ind->fix_args, ind->has_fix_args);
}

T tag_ind_with_fix(const T& t, const std::string& fname, const std::vector<T>& fargs) {
    if (is(t, Node::K::Ind)) return ind_elim(t->ind, t->a, t->args, t->b, fname, fargs, true);
    if (is(t, Node::K::App)) return app(tag_ind_with_fix(t->a, fname, fargs), t->b);
    return t;
}

T fix_with_args(const T& f, std::vector<T> args) { return fixpoint(f->name, f->a, f->b, std::move(args)); }

T infer_ctor(const Env& e, T ty, const std::vector<T>& args) {
    for (const auto& a : args) {
        const T r = reduce(e, ty);
        if (!is(r, Node::K::Pi)) return err_tagged("constructor_requires_pi", r);
        ty = subst(r->name, a, r->b);
    }
    return ty;
}

T subst_many(const std::vector<std::pair<std::string, T>>& params, T t) {
    for (const auto& [x, ty] : params) t = subst(x, var(x), t);
    return t;
}

std::optional<T> try_unfold_fixpoint(const Env& e, const T& fix, const std::vector<T>& args, long fuel);
T apply_args(const Env& e, T f, const std::vector<T>& args, T sig, const T& ind);
std::optional<T> try_resolve_ctor_app(const Env& e, const T& term);

T do_reduce(const Env& e, const T& t, long fuel);

int universe_level(const Env& e, const T& t) {
    if (is_var(t, "Any")) return 0;
    const T n = normalize(e, t);
    return is(n, Node::K::Universe) ? static_cast<int>(n->value) : 0;
}

/// A fixpoint's body with the fixpoint substituted for its recursive calls, and its parameters:
/// the same for every unfolding of the same fixpoint node, so computed once per node (the cache
/// holds the node weakly: an entry whose node is gone is never matched, and is swept)
const std::pair<T, std::vector<std::string>>& unfolded_body(const T& fix) {
    // keyed on the body (each unfolding makes a new fixpoint node, sharing the body), its name and
    // its domain
    struct Entry {
        std::weak_ptr<const Node> body, domain;
        std::string name;
        std::pair<T, std::vector<std::string>> unfolded;
    };
    thread_local std::unordered_map<const Node*, Entry> cache;
    thread_local std::size_t sweep_at = 4096;
    auto it = cache.find(fix->b.get());
    if (it != cache.end() && it->second.body.lock() == fix->b && it->second.domain.lock() == fix->a && it->second.name == fix->name)
        return it->second.unfolded;
    if (cache.size() >= sweep_at) {
        std::erase_if(cache, [](const auto& kv) { return kv.second.body.expired(); });
        sweep_at = std::max<std::size_t>(4096, 2 * cache.size());
    }
    auto pr = collect_lams(subst(fix->name, fix_with_args(fix, {}), fix->b));
    Entry& e = cache[fix->b.get()];
    e.body = fix->b;
    e.domain = fix->a;
    e.name = fix->name;
    e.unfolded = {pr.first, pr.second};
    return e.unfolded;
}

std::optional<T> try_unfold_force(const T& fix, const std::vector<T>& args) {
    const auto& [body, params] = unfolded_body(fix);
    if (args.size() >= params.size() && !params.empty()) {
        T u = body;
        for (std::size_t i = 0; i < params.size(); ++i) u = subst(params[i], args[i], u);
        return u;
    }
    return std::nullopt;
}

T find_fixpoint(const Env& e, const T& t) {
    if (is(t, Node::K::Fixpoint)) return t;
    if (is(t, Node::K::App)) return find_fixpoint(e, t->a);
    if (is(t, Node::K::Var))
        if (const T* d = find_def(e, t->name); d && is(*d, Node::K::Fixpoint)) return *d;
    return nullptr;
}

bool do_equal(const Env& e, const T& n1, const T& n2, int fuel) {
    if (fuel <= 0) return structural_equal(e, n1, n2);
    if (structural_equal(e, n1, n2)) return true;
    if (is(n1, Node::K::App) && is(n2, Node::K::App))
        return (do_equal(e, n1->a, n2->a, fuel) && do_equal(e, n1->b, n2->b, fuel)) ||
               (do_equal(e, n1->a, n2->a, fuel - 1) && do_equal(e, n1->b, n2->b, fuel - 1));
    if (is(n1, Node::K::Pi) && is(n2, Node::K::Pi))
        return do_equal(e, n1->a, n2->a, fuel) && do_equal(e.with_ctx(n1->name, n1->a), n1->b, n2->b, fuel);
    if (is(n1, Node::K::Lam) && is(n2, Node::K::Lam))
        return do_equal(e, n1->a, n2->a, fuel) && do_equal(e.with_ctx(n1->name, n1->a), n1->b, n2->b, fuel);
    if (is(n1, Node::K::Lam)) return is(n1->b, Node::K::App) && deep_equal(n1->b->a, n2) && is_var(n1->b->b, n1->name);
    if (is(n2, Node::K::Lam)) return is(n2->b, Node::K::App) && deep_equal(n2->b->a, n1) && is_var(n2->b->b, n2->name);
    return false;
}

}  // namespace

// ---------------------------------------------------------------- substitution

// Substitution returns the very node when nothing in it changes (the variable does not occur, or
// is bound): an unfolding then copies only the paths to the occurrences, not the whole body, and
// the call-by-need memo above sees the same nodes again.  The one exception is kept as it was: an
// eliminator rebuilt by a substitution loses the fixpoint it came from (fix_name, fix_args), so one
// that carries it is rebuilt even when nothing else changes.

std::uint64_t name_bit(const std::string& n) {
    return std::uint64_t{2} << (std::hash<std::string>()(n) % 63);  // bits 1..63; bit 0: "computed"
}

std::uint64_t names_of(const T& t) {
    if (!t) return 1;
    const std::uint64_t known = t->names.load(std::memory_order_relaxed);
    if (known) return known;
    std::uint64_t m = 1;
    if (!t->name.empty()) m |= name_bit(t->name);
    if (t->fix_name) m |= name_bit(*t->fix_name);
    m |= names_of(t->a) | names_of(t->b);
    for (const auto& x : t->args) m |= names_of(x);
    for (const auto& x : t->fix_args) m |= names_of(x);
    for (const auto& [n, x] : t->decls) m |= name_bit(n) | names_of(x);
    for (const auto& [p, x] : t->branches) m |= names_of(p) | names_of(x);
    t->names.store(m, std::memory_order_relaxed);
    return m;
}

namespace {

bool same(const std::vector<T>& a, const std::vector<T>& b) {
    for (std::size_t i = 0; i < a.size(); ++i)
        if (a[i] != b[i]) return false;
    return true;
}

template <class F>
T subst_with(const T& t, F&& sub, const std::function<T(const std::string&, const T&)>& under) {
    // sub(child): the child substituted; under(name, child): the child under a binder of name
    switch (t->k) {
        case Node::K::App: {
            T a = sub(t->a), b = sub(t->b);
            return a == t->a && b == t->b ? t : app(a, b);
        }
        case Node::K::Lam:
        case Node::K::Pi: {
            T a = sub(t->a), b = under(t->name, t->b);
            if (a == t->a && b == t->b) return t;
            return t->k == Node::K::Lam ? lam(t->name, a, b) : pi(t->name, a, b);
        }
        case Node::K::Ind: {
            std::vector<T> cs;
            cs.reserve(t->args.size());
            for (const auto& c : t->args) cs.push_back(sub(c));
            T a = sub(t->a), b = sub(t->b);
            const bool carries = t->fix_name || !t->fix_args.empty() || t->has_fix_args;
            if (!carries && a == t->a && b == t->b && same(cs, t->args)) return t;
            return ind_elim(t->ind, a, cs, b);
        }
        case Node::K::Fixpoint: {
            std::vector<T> as;
            as.reserve(t->args.size());
            for (const auto& x : t->args) as.push_back(sub(x));
            T a = sub(t->a), b = under(t->name, t->b);
            if (a == t->a && b == t->b && same(as, t->args)) return t;
            return fixpoint(t->name, a, b, as);
        }
        case Node::K::Constr: {
            std::vector<T> as;
            as.reserve(t->args.size());
            for (const auto& x : t->args) as.push_back(sub(x));
            return same(as, t->args) ? t : constr(t->index, t->ind, as);
        }
        default: return t;
    }
}

}  // namespace

namespace {
T subst_bit(const std::string& x, std::uint64_t bit, const T& v, const T& t);
}

T subst(const std::string& x, const T& v, const T& t) { return subst_bit(x, name_bit(x), v, t); }

bool written_type(const T& type) {
    T r = type;
    while (r && is(r, Node::K::Pi)) r = r->b;
    return r && !is_var(r, "Any");
}

namespace {
/// x occurs free in t (core terms)
bool free_in(const std::string& x, const T& t) {
    if (!t || !(names_of(t) & name_bit(x))) return false;
    switch (t->k) {
        case Node::K::Var: return t->name == x;
        case Node::K::Pi:
        case Node::K::Lam: return free_in(x, t->a) || (t->name != x && free_in(x, t->b));
        case Node::K::Fixpoint: {
            for (const auto& a : t->args)
                if (free_in(x, a)) return true;
            return free_in(x, t->a) || (t->name != x && free_in(x, t->b));
        }
        case Node::K::Let: {
            for (const auto& [n, e] : t->decls) {
                if (free_in(x, e)) return true;
                if (n == x) return false;
            }
            return free_in(x, t->b);
        }
        default: break;
    }
    if (free_in(x, t->a) || free_in(x, t->b)) return true;
    for (const auto& a : t->args)
        if (free_in(x, a)) return true;
    return false;
}

T subst_bit(const std::string& x, std::uint64_t bit, const T& v, const T& t) {
    if (!t) return t;
    if (!(names_of(t) & bit)) return t;  // x does not occur in t
    // (capture-avoiding, with the corrected desugaring: a binder that would capture a variable of
    // v is renamed first -- conj (A -> B) (A -> B) instantiated the constructor's parameter A
    // with A -> B under the binder B, which captured it)
    if (!options().original_desugaring && (t->k == Node::K::Pi || t->k == Node::K::Lam || t->k == Node::K::Fixpoint) && t->name != x &&
        t->name != "_" && free_in(t->name, v) && free_in(x, t->b)) {
        std::string f = t->name;
        do f += "'";
        while (free_in(f, v) || free_in(f, t->b));
        const T b = subst(t->name, var(f), t->b);
        const T r = t->k == Node::K::Pi ? pi(f, t->a, b) : t->k == Node::K::Lam ? lam(f, t->a, b) : fixpoint(f, t->a, b, t->args);
        return subst_bit(x, bit, v, r);
    }
    switch (t->k) {
        case Node::K::Var: return t->name == x ? v : t;
        case Node::K::Fixpoint:
            if (t->name == x) return t;
            break;
        case Node::K::Let: {
            std::vector<std::pair<std::string, T>> ds;
            bool bound = false, changed = false;
            for (const auto& [n, e] : t->decls) {
                ds.emplace_back(n, subst_bit(x, bit, v, e));
                changed = changed || ds.back().second != e;
                bound = bound || n == x;
            }
            T b = bound ? t->b : subst_bit(x, bit, v, t->b);
            return !changed && b == t->b ? t : let(ds, b);
        }
        default: break;
    }
    return subst_with(
        t, [&](const T& c) { return subst_bit(x, bit, v, c); },
        [&](const std::string& n, const T& c) { return n == x ? c : subst_bit(x, bit, v, c); });
}
}  // namespace

T subst_simultaneous(const std::map<std::string, T>& bindings, const T& t) {
    if (bindings.empty() || !t) return t;
    {
        std::uint64_t want = 0;
        for (const auto& [n, v] : bindings) want |= name_bit(n);
        if (!(names_of(t) & want)) return t;
    }
    auto without = [&](const std::string& n) {
        auto b = bindings;
        b.erase(n);
        return b;
    };
    switch (t->k) {
        case Node::K::Var: {
            auto it = bindings.find(t->name);
            return it == bindings.end() ? t : it->second;
        }
        case Node::K::Let: {
            auto inner = bindings;
            std::vector<std::pair<std::string, T>> ds;
            bool changed = false;
            for (const auto& [n, e] : t->decls) inner.erase(n);
            for (const auto& [n, e] : t->decls) {
                ds.emplace_back(n, subst_simultaneous(bindings, e));
                changed = changed || ds.back().second != e;
            }
            T b = subst_simultaneous(inner, t->b);
            return !changed && b == t->b ? t : let(ds, b);
        }
        default: break;
    }
    return subst_with(
        t, [&](const T& c) { return subst_simultaneous(bindings, c); },
        [&](const std::string& n, const T& c) { return bindings.contains(n) ? subst_simultaneous(without(n), c) : subst_simultaneous(bindings, c); });
}

// ---------------------------------------------------------------- inference

T infer(const Env& e, const T& t) {
    if (!t) return universe(0);
    switch (t->k) {
        case Node::K::Var: {
            const std::string& name = t->name;
            if (name == "Any" || name == "U-1") return var("Any");
            if (const auto* c = e.ctx.find(name)) return c->type;
            if (const T* d = find_def(e, name); d && is(*d, Node::K::Fixpoint) && (*d)->a) return (*d)->a;
            if (const T* g = find_global_ty(e, name)) return *g;
            if (IndP i = find_inductive(e, name)) return universe(i->level + 1);
            return err_unbound(name);
        }
        case Node::K::Universe: return universe(t->value + 1);
        case Node::K::Inductive: return universe(t->ind->level + 1);
        case Node::K::Constr: {
            if (t->ind->constrs_nil) throw Crash("protocol Enumerable not implemented for nil (the constructors of " + t->ind->name + ")");
            for (const auto& c : t->ind->constrs)
                if (c.index == t->index) return infer_ctor(e, subst_many(t->ind->params, c.type), t->args);
            return error("constructor_not_found", nullptr,
                         "error({:constructor_not_found, " + std::to_string(t->index) + ", \"" + t->ind->name + "\"})");
        }
        case Node::K::Ind: {
            const T r = reduce(e, infer(e, t->a));
            if (is(r, Node::K::Pi)) return subst(r->name, t->b, r->b);
            return err_tagged("motive_not_pi", r);
        }
        case Node::K::Pi: {
            const int ua = universe_level(e, t->a), ub = universe_level(e.with_ctx(t->name, t->a), t->b);
            return universe(std::max(ua, ub));
        }
        case Node::K::Lam: return pi(t->name, t->a, infer(e.with_ctx(t->name, t->a), t->b));
        case Node::K::Fixpoint:
            check(e, t->b, t->a);
            return t->a;
        case Node::K::App: {
            const T r = reduce(e, infer(e, t->a));
            if (is(r, Node::K::Pi)) {
                // (an argument is not checked against the domain here, as the original does not:
                // with the corrected desugaring, Matita's kernel checks each definition)
                return subst(r->name, t->b, r->b);
            }
            if (is_var(r, "Any")) return var("Any");
            if (is(r, Node::K::Universe)) return universe(0);
            return err_tagged("application_requires_pi", r);
        }
        case Node::K::Let: {
            Env acc = e;
            for (const auto& [n, x] : t->decls) {
                const T ty = infer(acc, x);
                acc.ctx = acc.ctx.push(n, ty);
                acc.defs.put(n, x);
            }
            return infer(acc, t->b);
        }
        case Node::K::Number: return var("Number");
        case Node::K::String: return var("String");
        default: throw Crash("no function clause matching in Christine.Typechecker.infer/2 (" + to_string(t) + ")");
    }
}

T check(const Env& e, const T& t, const T& ty) {
    if (is_var(ty, "Any")) return nullptr;
    const T inferred = infer(e, t);
    if (is_var(inferred, "Any") || equal(e, inferred, ty)) return nullptr;
    return error("type_mismatch", inferred, "error({:type_mismatch, …})");
}

// ---------------------------------------------------------------- equality

bool structural_equal(const Env& e, const T& t1, const T& t2) {
    if (t1 && t2 && t1->k == t2->k) {
        switch (t1->k) {
            case Node::K::Var: return names_match(t1->name, t2->name);
            case Node::K::Universe: return t1->value == t2->value;
            case Node::K::App:
            case Node::K::Pi:
            case Node::K::Lam: return structural_equal(e, t1->a, t2->a) && structural_equal(e, t1->b, t2->b);
            case Node::K::Inductive: return names_match(t1->ind->name, t2->ind->name);
            case Node::K::Constr:
                if (t1->index != t2->index || t1->args.size() != t2->args.size()) return false;
                for (std::size_t i = 0; i < t1->args.size(); ++i)
                    if (!structural_equal(e, t1->args[i], t2->args[i])) return false;
                return true;
            case Node::K::Fixpoint:
                if (!names_match(t1->name, t2->name) || t1->args.size() != t2->args.size()) return false;
                for (std::size_t i = 0; i < t1->args.size(); ++i)
                    if (!structural_equal(e, t1->args[i], t2->args[i])) return false;
                return true;
            case Node::K::Ind:
                if (!structural_equal(e, t1->b, t2->b) || t1->args.size() != t2->args.size()) return false;
                for (std::size_t i = 0; i < t1->args.size(); ++i)
                    if (!structural_equal(e, t1->args[i], t2->args[i])) return false;
                return true;
            case Node::K::Number: return t1->value == t2->value;
            case Node::K::String: return t1->str == t2->str;
            default: break;
        }
    }
    return deep_equal(t1, t2);
}

bool equal(const Env& e0, const T& t1, const T& t2) {
    const Env e = with_deadline(e0);
    const T n1 = normalize(e, t1), n2 = normalize(e, t2);
    if (structural_equal(e, n1, n2)) return true;
    if (is(n1, Node::K::App)) {
        if (const T f = find_fixpoint(e, n1->a)) {
            if (auto u = try_unfold_force(f, collect_app_args(n1).second)) return equal(e, *u, n2);
        }
        return do_equal(e, n1, n2, 100);
    }
    if (is(n2, Node::K::App)) {
        if (const T f = find_fixpoint(e, n2->a)) {
            if (auto u = try_unfold_force(f, collect_app_args(n2).second)) return equal(e, n1, *u);
        }
        return do_equal(e, n1, n2, 100);
    }
    if (is(n1, Node::K::Fixpoint) && !n1->args.empty()) {
        if (auto u = try_unfold_force(n1, n1->args)) return equal(e, *u, n2);
        return do_equal(e, n1, n2, 100);
    }
    if (is(n2, Node::K::Fixpoint) && !n2->args.empty()) {
        if (auto u = try_unfold_force(n2, n2->args)) return equal(e, n1, *u);
        return do_equal(e, n1, n2, 100);
    }
    return do_equal(e, n1, n2, 100);
}

// ---------------------------------------------------------------- normalization, reduction

// ---------------------------------------------------------------- the evaluator (closed terms)
//
// The reducer above works by substitution: every step rebuilds the branch it enters, so a
// computation on 64-bit binary numbers rebuilds thousands of terms per bit.  A closed term (no
// hypothesis of the context in it) is instead evaluated by an environment machine: a variable is
// bound to a thunk (the argument and the environment it is read in), forced at most once (call by
// need), and nothing is substituted.  The calculus is strongly normalising and confluent, so the
// order of evaluation does not change the normal form; the evaluator unfolds a fixpoint as soon
// as it has its arguments, where the reducer waits for the decreasing one to be a constructor.
// Its result, read back, is the normal form when it is data (constructors of constructors); for
// anything else (a function, a term it does not handle), it gives up and the reducer is used.

namespace {

struct Bail {};

bool evaluator_disabled() {
    static const bool off = std::getenv("CHRISTINE_NO_EVALUATOR") != nullptr;
    return off || !options().evaluator;
}

struct Value;
struct Thunk;
using Vp = std::shared_ptr<Value>;
using Tp = std::shared_ptr<Thunk>;

struct Frame {  // a persistent environment: name -> thunk
    std::string name;
    Tp thunk;
    std::shared_ptr<const Frame> next;
};
using Ep = std::shared_ptr<const Frame>;

struct Value {
    enum class K { constr, lam, fix, opaque } k;
    // constr
    IndP ind;
    int index = 0;
    std::vector<Tp> args;
    // lam: the binder, the body, its environment; fix: the fixpoint node (its body, its name), the
    // environment, and the arguments it has
    std::string name;
    T term;
    Ep env;
};

struct Thunk {
    T term;
    Ep env;
    Vp value;
    bool forcing = false;
};

struct Evaluator {
    const Env& e;
    std::unordered_map<std::string, Vp> globals;  // the closed definitions, evaluated once
    long steps = 0;

    explicit Evaluator(const Env& env) : e(env) {}

    void tick() {
        if ((++steps & 4095) == 0 && e.deadline && Clock::now() > *e.deadline) throw Crash("Timeout");
    }

    static Tp thunk(T t, Ep env) {
        auto th = std::make_shared<Thunk>();
        th->term = std::move(t);
        th->env = std::move(env);
        return th;
    }
    static Tp ready(Vp v) {
        auto th = std::make_shared<Thunk>();
        th->value = std::move(v);
        return th;
    }
    Vp force(const Tp& th) {
        if (th->value) return th->value;
        if (th->forcing) throw Bail{};  // a cycle: not a computation of this evaluator
        th->forcing = true;
        Vp v = eval(th->term, th->env);
        th->value = v;
        th->term = nullptr;
        th->env = nullptr;
        return v;
    }
    static Vp opaque(T t) {
        auto v = std::make_shared<Value>();
        v->k = Value::K::opaque;
        v->term = std::move(t);
        return v;
    }
    static const Tp* lookup(const Ep& env, const std::string& n) {
        for (const Frame* f = env.get(); f; f = f->next.get())
            if (f->name == n) return &f->thunk;
        return nullptr;
    }
    static Ep bind(Ep env, std::string n, Tp th) { return std::make_shared<const Frame>(Frame{std::move(n), std::move(th), std::move(env)}); }

    Vp global(const std::string& name) {
        if (auto it = globals.find(name); it != globals.end()) return it->second;
        const T* d = find_def(e, name);
        if (!d) d = find_ctor_def(e, name);
        Vp v;
        if (d) v = eval(*d, nullptr);
        else if (IndP i = find_inductive(e, name)) v = opaque(inductive(i));
        else throw Bail{};
        globals[name] = v;
        return v;
    }

    Vp eval(const T& t, const Ep& env) {
        tick();
        if (!t) throw Bail{};
        switch (t->k) {
            case Node::K::Var: {
                if (const Tp* th = lookup(env, t->name)) return force(*th);
                if (e.ctx.find(t->name)) throw Bail{};  // a hypothesis: not closed
                if (t->name == "Any") return opaque(t);
                return global(t->name);
            }
            case Node::K::App: {
                Vp f = eval(t->a, env);
                return apply(f, thunk(t->b, env));
            }
            case Node::K::Lam: {
                auto v = std::make_shared<Value>();
                v->k = Value::K::lam;
                v->name = t->name;
                v->term = t->b;
                v->env = env;
                return v;
            }
            case Node::K::Constr: {
                auto v = std::make_shared<Value>();
                v->k = Value::K::constr;
                v->ind = t->ind;
                v->index = t->index;
                for (const auto& a : t->args) v->args.push_back(thunk(a, env));
                return v;
            }
            case Node::K::Number: return eval(unfold_number(t->value), nullptr);
            case Node::K::Fixpoint: {
                auto v = std::make_shared<Value>();
                v->k = Value::K::fix;
                v->term = t;
                v->env = env;
                Vp r = v;
                for (const auto& a : t->args) r = apply(r, thunk(a, env));
                return r;
            }
            case Node::K::Ind: return eliminate(t, env, force(thunk(t->b, env)));
            case Node::K::Pi:
            case Node::K::Universe:
            case Node::K::Inductive:
            case Node::K::String:
                if (env) throw Bail{};  // a type under binders: kept only when closed
                return opaque(t);
            default: throw Bail{};
        }
    }

    Vp apply(const Vp& f, const Tp& arg) {
        tick();
        switch (f->k) {
            case Value::K::lam: return eval(f->term, bind(f->env, f->name, arg));
            case Value::K::constr: {
                auto v = std::make_shared<Value>(*f);
                v->args.push_back(arg);
                return v;
            }
            case Value::K::fix: {
                auto v = std::make_shared<Value>(*f);
                v->args.push_back(arg);
                // the body: λ params. body; unfolded once it has them all
                const T& fix = f->term;
                std::size_t n = 0;
                for (T b = fix->b; is(b, Node::K::Lam); b = b->b) ++n;
                if (n == 0 || v->args.size() < n) return v;
                auto self = std::make_shared<Value>();
                self->k = Value::K::fix;
                self->term = fix;
                self->env = f->env;
                Ep env = bind(f->env, fix->name, ready(self));
                T b = fix->b;
                for (std::size_t i = 0; i < n; ++i, b = b->b) env = bind(env, b->name, v->args[i]);
                Vp r = eval(b, env);
                for (std::size_t i = n; i < v->args.size(); ++i) r = apply(r, v->args[i]);
                return r;
            }
            default: throw Bail{};
        }
    }

    IndP full(const IndP& i) {
        if (!(i->constrs_nil || i->constrs.empty())) return i;
        if (IndP x = find_inductive(e, i->name)) return x;
        for (const auto& [n, x] : e.env.map())
            if (names_match(n, i->name)) return x;
        return i;
    }

    // an eliminator on a constructor: its case, applied to the fields (and, after a recursive field,
    // to the induction hypothesis when the case still takes an argument)
    Vp eliminate(const T& elim, const Ep& env, const Vp& target) {
        if (target->k != Value::K::constr) throw Bail{};
        IndP ind = full(target->ind);
        const Constructor* c = nullptr;
        for (const auto& x : ind->constrs)
            if (x.index == target->index) c = &x;
        if (!c || ind->params_nil) throw Bail{};
        const auto at = static_cast<std::size_t>(target->index - 1);
        if (at >= elim->args.size()) throw Bail{};
        Vp f = eval(elim->args[at], env);
        T sig = c->type;
        std::size_t skip = ind->params.size();
        for (const auto& field : target->args) {
            T domain;
            if (is(sig, Node::K::Pi)) {
                domain = sig->a;
                sig = sig->b;
            }
            if (skip > 0) {
                --skip;
                continue;
            }
            bool recursive = false;
            if (domain) {
                if (is(domain, Node::K::Pi)) throw Bail{};  // a function field (W-types): the reducer's
                auto h = head_name(domain);
                recursive = h && names_match(*h, ind->name);
            }
            f = apply(f, field);
            if (recursive && f->k == Value::K::lam) {
                // the hypothesis: the same eliminator on the field, lazily
                auto ih = std::make_shared<Thunk>();
                auto self = this;
                (void)self;
                ih->term = with_term(elim, var("\x01field"));
                ih->env = bind(env, "\x01field", field);
                f = apply(f, ih);
            }
        }
        return f;
    }

    // the value as a term: data only
    T read(const Vp& v, int depth = 0) {
        tick();
        switch (v->k) {
            case Value::K::constr: {
                std::vector<T> as;
                as.reserve(v->args.size());
                for (const auto& a : v->args) as.push_back(read(force(a), depth + 1));
                return constr(v->index, v->ind, as);
            }
            case Value::K::opaque: return v->term;
            default: throw Bail{};
        }
    }
};

/// The free variables of t that are hypotheses of the context (any: not closed)
bool mentions_context(const Env& e, const T& t, std::vector<std::string>& bound) {
    if (!t || e.ctx.empty()) return false;
    switch (t->k) {
        case Node::K::Var:
            return std::find(bound.begin(), bound.end(), t->name) == bound.end() && e.ctx.find(t->name) != nullptr;
        case Node::K::Lam:
        case Node::K::Pi:
        case Node::K::Fixpoint: {
            if (mentions_context(e, t->a, bound)) return true;
            for (const auto& x : t->args)
                if (mentions_context(e, x, bound)) return true;
            bound.push_back(t->name);
            const bool r = mentions_context(e, t->b, bound);
            bound.pop_back();
            return r;
        }
        default: {
            if (mentions_context(e, t->a, bound) || mentions_context(e, t->b, bound)) return true;
            for (const auto& x : t->args)
                if (mentions_context(e, x, bound)) return true;
            for (const auto& [n, x] : t->decls)
                if (mentions_context(e, x, bound)) return true;
            return false;
        }
    }
}

/// The normal form of a closed term whose value is data, by the evaluator; nullopt: not that case
std::optional<T> evaluate_closed(const Env& e, const T& t) {
    std::vector<std::string> bound;
    if (mentions_context(e, t, bound)) return std::nullopt;
    try {
        Evaluator ev(e);
        Vp v = ev.eval(t, nullptr);
        if (v->k != Value::K::constr) return std::nullopt;  // a type, a function: the reducer's (it normalises inside)
        return ev.read(v);
    } catch (const Bail&) {
        return std::nullopt;
    }
}

}  // namespace

T normalize_once(const Env& e, const T& t);

T normalize(const Env& e0, const T& t) {
    Sharing sharing;
    const Env e = with_deadline(e0);
    // the outermost normalisation of a closed term: by the evaluator, when its value is data
    if (memo.depth == 1 && t && !options().original_desugaring && !evaluator_disabled())
        if (auto v = evaluate_closed(e, t)) return *v;
    if (!t || options().original_desugaring || !is_shared(t)) return normalize_once(e, t);
    const MemoKey k = key_of(e, t);
    if (auto it = memo.nf.find(k); it != memo.nf.end()) return it->second;
    T r = normalize_once(e, t);
    keep(e);
    memo.nf.emplace(k, r);
    return r;
}

T normalize_once(const Env& e, const T& t) {
    const T red = reduce(e, t);
    if (!red) return red;
    switch (red->k) {
        case Node::K::App: {
            const T nf = normalize(e, red->a), na = normalize(e, red->b);
            if (is(nf, Node::K::Lam)) return normalize(e, subst(nf->name, na, nf->b));
            if (is(nf, Node::K::Var)) {
                if (const T* d = find_def(e, nf->name)) {
                    if (is(*d, Node::K::Lam)) return normalize(e, app(*d, na));
                    if (is(*d, Node::K::Constr) && (*d)->args.empty()) return normalize(e, app(*d, na));
                }
            }
            return app(nf, na);
        }
        case Node::K::Lam: return lam(red->name, normalize(e, red->a), normalize(e.with_ctx(red->name, red->a), red->b));
        case Node::K::Pi: return pi(red->name, normalize(e, red->a), normalize(e.with_ctx(red->name, red->a), red->b));
        case Node::K::Ind: {
            std::vector<T> cs;
            for (const auto& c : red->args) cs.push_back(normalize(e, c));
            return ind_elim(red->ind, normalize(e, red->a), cs, normalize(e, red->b));
        }
        case Node::K::Fixpoint: {
            std::vector<T> as;
            for (const auto& a : red->args) as.push_back(normalize(e, a));
            return fixpoint(red->name, normalize(e, red->a), red->b, as);
        }
        case Node::K::Constr: {
            std::vector<T> as;
            for (const auto& a : red->args) as.push_back(normalize(e, a));
            return constr(red->index, red->ind, as);
        }
        case Node::K::Var: {
            if (const T* d = find_def(e, red->name); d && is(*d, Node::K::Constr)) return *d;
            return red;
        }
        default: return red;
    }
}

T reduce(const Env& e, const T& t, long fuel) {
    if (fuel == 0) return t;
    if (e.deadline && Clock::now() > *e.deadline) throw Crash("Timeout");
    // the original's reducer is kept as it was (its outputs are compared byte for byte)
    if (!t || options().original_desugaring) return do_reduce(e, t, fuel);
    Sharing sharing;
    if (!is_shared(t)) return do_reduce(e, t, fuel);
    const MemoKey k = key_of(e, t);
    if (auto it = memo.whnf.find(k); it != memo.whnf.end()) return it->second;
    T r = do_reduce(e, t, fuel);
    keep(e);
    memo.whnf.emplace(k, r);
    return r;
}

namespace {

/// A constructor not yet given its inductive's parameters (λ A -> nil A: `nil` written for
/// `nil A`) is the constructor, its parameters unknown (Any) -- unless desugaring as the
/// original, where such a scrutinee is stuck.
T parameters_only(const T& t) {
    if (options().original_desugaring || !is(t, Node::K::Lam)) return t;
    std::vector<std::string> names;
    T b = t;
    while (is(b, Node::K::Lam)) {
        names.push_back(b->name);
        b = b->b;
    }
    if (!is(b, Node::K::Constr) || b->args.size() != names.size() || names.size() > b->ind->params.size()) return t;
    for (std::size_t i = 0; i < names.size(); ++i)
        if (!is_var(b->args[i], names[i])) return t;
    std::vector<T> any(names.size(), var("Any"));
    return constr(b->index, b->ind, any);
}

T do_reduce(const Env& e, const T& t, long fuel) {
    if (!t) return t;
    // (the original drops the argument of an eliminator: its induction hypotheses are not
    // functions; with the corrected desugaring, an eliminator whose motive is a function type --
    // an induction hypothesis ∀ m, … -- takes its arguments)
    if (is(t, Node::K::App) && is(t->a, Node::K::Ind) && options().original_desugaring) return reduce(e, t->a, fuel - 1);
    if (is(t, Node::K::Let)) {
        Env x = e;
        for (const auto& [n, d] : t->decls) x.defs.put(n, d);
        return reduce(x, t->b, fuel - 1);
    }
    if (is(t, Node::K::App)) {
        const T f = reduce(e, t->a, fuel - 1);
        if (is(f, Node::K::Lam)) return reduce(e, subst(f->name, share(t->b), f->b), fuel - 1);
        if (is(f, Node::K::Fixpoint)) {
            std::vector<T> all = f->args;
            all.push_back(t->b);
            if (auto u = try_unfold_fixpoint(e, f, all, fuel - 1)) return reduce(e, *u, fuel - 1);
            std::vector<T> as = f->args;
            as.push_back(reduce(e, t->b, fuel - 1));
            return fix_with_args(f, as);
        }
        if (is(f, Node::K::Constr)) {
            std::vector<T> as = f->args;
            as.push_back(reduce(e, t->b, fuel - 1));
            return constr(f->index, f->ind, as);
        }
        if (is(f, Node::K::Ind) && options().original_desugaring) return reduce(e, f, fuel - 1);
        return app(f, t->b);
    }
    if (is(t, Node::K::Ind)) {
        T target = parameters_only(reduce(e, t->b, fuel - 1));
        if (is(target, Node::K::Number)) target = reduce(e, unfold_number(target->value), fuel - 1);
        if (is(target, Node::K::Constr)) {
            IndP full = t->ind;
            if (full->constrs_nil || full->constrs.empty()) {
                if (const IndP* x = e.env.get(full->name)) full = *x;
                else {
                    IndP found;
                    for (const auto& [n, i] : e.env.map())
                        if (names_match(n, t->ind->name)) {
                            found = i;
                            break;
                        }
                    if (found) full = found;
                }
            }
            for (const auto& c : full->constrs)
                if (c.index == target->index) {
                    const T caze = static_cast<std::size_t>(target->index - 1) < t->args.size() ? t->args[static_cast<std::size_t>(target->index - 1)] : nullptr;
                    const T ind2 = ind_elim(full, t->a, t->args, t->b, t->fix_name, t->fix_args, t->has_fix_args);
                    for (const auto& a : target->args) share(a);
                    return reduce(e, apply_args(e, caze, target->args, c.type, ind2), fuel - 1);
                }
            return t;
        }
        if (auto c = try_resolve_ctor_app(e, target)) return reduce(e, with_term(t, *c), fuel - 1);
        if (t->fix_name && t->has_fix_args && !t->fix_args.empty() && is(t->fix_args[0], Node::K::Var) && is(target, Node::K::Var)) {
            if (const T* d = find_def(e, *t->fix_name); d && is(*d, Node::K::Fixpoint)) return fix_with_args(*d, t->fix_args);
            return with_term(t, target);
        }
        return with_term(t, target);
    }
    if (is(t, Node::K::Fixpoint) && !t->args.empty() && !options().original_desugaring) {
        // a fixpoint applied, stuck when it was built: unfolded once its argument is a
        // constructor (after a substitution)
        if (auto u = try_unfold_fixpoint(e, t, t->args, fuel - 1)) return reduce(e, *u, fuel - 1);
        return t;
    }
    if (is(t, Node::K::Var)) {
        const std::string& name = t->name;
        if (e.ctx.find(name)) return t;
        const T* d = find_def(e, name);
        if (d && is(*d, Node::K::Fixpoint)) return *d;
        if (!d) {
            if (const IndP* i = e.env.get(name)) return inductive(*i);
            if (const auto* mod = e.name_to_mod.get(name)) {
                if (const IndP* i = e.env.get(prefix_of(*mod) + name)) return inductive(*i);
            }
            return t;
        }
        return reduce(e, *d, fuel - 1);
    }
    return t;
}

std::optional<T> try_resolve_ctor_app(const Env& e, const T& term) {
    auto [root, args] = peel(term);
    if (!is(root, Node::K::Var)) return std::nullopt;
    const T* v = find_def(e, root->name);
    if (!v) v = find_ctor_def(e, root->name);
    if (!v || !constructor_def(*v)) return std::nullopt;
    T r = *v;
    for (const auto& a : args) {
        if (is(r, Node::K::Lam)) r = subst(r->name, a, r->b);
        else if (is(r, Node::K::Constr)) {
            std::vector<T> as = r->args;
            as.push_back(a);
            r = constr(r->index, r->ind, as);
        } else r = app(r, a);
    }
    if (is(r, Node::K::Constr)) return r;
    return std::nullopt;
}

std::optional<T> try_unfold_fixpoint(const Env& e, const T& fix, const std::vector<T>& args, long fuel) {
    const auto& [body, params] = unfolded_body(fix);
    if (!(args.size() >= params.size() && !params.empty())) return std::nullopt;
    std::map<std::string, T> m;
    for (std::size_t i = 0; i < params.size(); ++i) m[params[i]] = share(args[i]);
    const T base = subst_simultaneous(m, body);
    T unfolded = base;
    for (std::size_t i = params.size(); i < args.size(); ++i) unfolded = app(unfolded, args[i]);
    const std::vector<T> taken(args.begin(), args.begin() + static_cast<long>(params.size()));
    if (is(base, Node::K::Ind)) {
        const T r = parameters_only(reduce(e, base->b, fuel - 1));
        if (is(r, Node::K::Constr) || is(r, Node::K::Number)) return tag_ind_with_fix(unfolded, fix->name, taken);
        return std::nullopt;
    }
    if (is(base, Node::K::App)) {
        const T r = reduce(e, base->a, fuel - 1);
        if (is(r, Node::K::Constr)) return unfolded;
        return std::nullopt;
    }
    return std::nullopt;
}

T apply_args(const Env& e, T f, const std::vector<T>& args, T sig, const T& ind) {
    if (ind->ind->params_nil) throw Crash("length of nil (the parameters of " + ind->ind->name + ")");
    std::size_t skip = ind->ind->params.size();
    for (const auto& arg : args) {
        std::optional<std::string> arg_name;
        T arg_domain, next = sig;
        if (is(sig, Node::K::Pi)) {
            arg_name = sig->name;
            arg_domain = sig->a;
            next = sig->b;
        }
        const T updated = (arg_name && next) ? subst(*arg_name, arg, next) : next;
        if (skip > 0) {
            --skip;
            sig = updated;
            continue;
        }
        bool recursive = false;
        const T nd = normalize(e, arg_domain);
        if (is(nd, Node::K::Var)) recursive = names_match(nd->name, ind->ind->name);
        else if (is(nd, Node::K::Inductive)) recursive = names_match(nd->ind->name, ind->ind->name);
        else if (is(nd, Node::K::Pi)) {
            auto h = head_name(normalize(e, nd->b));
            recursive = h && names_match(*h, ind->ind->name);
        } else {
            auto h = head_name(nd);
            recursive = h && names_match(*h, ind->ind->name);
        }
        if (recursive) {
            T ih;
            if (is(nd, Node::K::Pi)) {
                const std::string yn = (nd->name == "_" || nd->name.empty()) ? "y" : nd->name;
                ih = lam(yn, nd->a, ind_elim(ind->ind, ind->a, ind->args, app(arg, var(yn)), ind->fix_name, ind->fix_args, ind->has_fix_args));
            } else {
                std::vector<T> fa = ind->fix_args;
                if (!fa.empty()) fa[0] = arg;
                ih = ind_elim(ind->ind, ind->a, ind->args, arg, ind->fix_name, fa, ind->has_fix_args);
            }
            const T applied = reduce(e, app(f, arg), 1000);
            f = is(applied, Node::K::Lam) ? app(applied, ih) : applied;
        } else {
            f = app(f, arg);
        }
        sig = updated;
    }
    return f;
}

}  // namespace

T unfold_number(long long n) {
    auto nat = std::make_shared<Inductive>();
    nat->name = "nat";
    nat->params_nil = true;
    nat->constrs_nil = true;
    T t = constr(1, nat, {});
    for (long long i = 0; i < n; ++i) t = constr(2, nat, {t});
    return t;
}

std::pair<T, std::vector<T>> collect_app_args(const T& t) { return peel(t); }

std::optional<std::pair<T, T>> unwrap_eq(const T& term) {
    if (!is(term, Node::K::App)) return std::nullopt;
    auto [f, args] = peel(term);
    std::optional<std::string> head;
    std::vector<T> total;
    if (is(f, Node::K::Var)) {
        head = f->name;
        total = args;
    } else if (is(f, Node::K::Inductive)) {
        head = f->ind->name;
        for (const auto& p : f->ind->params) total.push_back(p.second);
        total.insert(total.end(), args.begin(), args.end());
    }
    if (!head || !(names_match("eq", *head) || names_match("Eq", *head) || *head == "Coq.Init.Logic.eq")) return std::nullopt;
    if (total.size() < 2) return std::nullopt;
    return std::make_pair(total[total.size() - 2], total.back());
}

namespace {
/// an error anywhere in a type (an unbound name under a binder: λ n. helper n has the type
/// Π n. error(unbound: helper))
const Node* error_in(const T& t, int depth = 0) {
    if (!t || depth > 10000) return nullptr;
    if (is(t, Node::K::Error)) return t.get();
    for (const T* k : {&t->a, &t->b})
        if (auto x = error_in(*k, depth + 1)) return x;
    for (const auto& k : t->args)
        if (auto x = error_in(k, depth + 1)) return x;
    for (const auto& [n, k] : t->decls)
        if (auto x = error_in(k, depth + 1)) return x;
    return nullptr;
}
}  // namespace

std::optional<std::string> check_module(const Module& m, const Env& env) {
    for (const auto& d : m.decls) {
        if (d.k == Decl::K::InductiveDecl) infer(env, inductive(d.inductive));
        if (d.k == Decl::K::Value) {
            const T ty = infer(env, d.expr);
            if (is(ty, Node::K::Error)) return ty->str;
            // (the original accepts a definition whose body names something undefined: its meaning
            // would then be whatever its importer defines under that name)
            if (!options().original_desugaring)
                if (const Node* x = error_in(ty)) return "{:in_definition, \"" + d.name + "\", " + x->str + "}";
        }
    }
    return std::nullopt;
}

}  // namespace christine

namespace christine {

// the contractions of reduce, one at a time (christine/semantics.hpp)
std::optional<T> unfold_fixpoint_step(const Env& e, const T& fix, const std::vector<T>& args) { return try_unfold_fixpoint(e, fix, args, 500000); }

std::optional<T> iota_step(const Env& e, const T& t, const T& target) {
    IndP full = t->ind;
    if (full->constrs_nil || full->constrs.empty()) {
        if (const IndP* x = e.env.get(full->name)) full = *x;
        else
            for (const auto& [n, i] : e.env.map())
                if (names_match(n, t->ind->name)) {
                    full = i;
                    break;
                }
    }
    for (const auto& c : full->constrs)
        if (c.index == target->index) {
            const T caze = static_cast<std::size_t>(target->index - 1) < t->args.size() ? t->args[static_cast<std::size_t>(target->index - 1)] : nullptr;
            const T ind2 = ind_elim(full, t->a, t->args, t->b, t->fix_name, t->fix_args, t->has_fix_args);
            return apply_args(e, caze, target->args, c.type, ind2);
        }
    return std::nullopt;
}

std::optional<T> delta_step(const Env& e, const std::string& name) {
    if (e.ctx.find(name)) return std::nullopt;
    if (const T* d = find_def(e, name)) return *d;
    if (const IndP* i = e.env.get(name)) return inductive(*i);
    if (const auto* mod = e.name_to_mod.get(name))
        if (const IndP* i = e.env.get(prefix_of(*mod) + name)) return inductive(*i);
    return std::nullopt;
}

}  // namespace christine
