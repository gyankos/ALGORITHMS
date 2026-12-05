// formallogic -- Christine's definitions checked by Matita's kernel (christine/kernel_check.hpp).
// GNU GPL v3 or later (see COPYING).
#include "christine/kernel_check.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>

#include "matita/kernel.hpp"

namespace christine {

namespace {

namespace M = matita;
using MT = M::T;

/// a term the translation cannot express (refused, not trusted)
struct Untranslatable : std::runtime_error {
    using std::runtime_error::runtime_error;
};
/// a case uses its induction hypothesis: the match is a recursor
struct IhUsed : Untranslatable {
    IhUsed() : Untranslatable("an induction hypothesis used (a recursor)") {}
};

std::string slashed(const std::string& name) {
    std::string out;
    for (char c : name) out += c == '.' ? '/' : c;
    return out;
}

MT universe_of(long long v) {
    if (v < 0) return M::sort(M::Sort{true, {}});
    return M::sort(M::Sort{false, {{M::Alg::Type, M::uri_of_string("cic:/matita/pts/Type" + std::to_string(v) + ".univ")}}});
}

bool is_any(const T& t) { return is_var(t, "Any"); }

/// x occurs free in t (Christine's named terms)
bool mentions(const T& t, const std::string& x) {
    if (!t) return false;
    switch (t->k) {
        case Node::K::Var: return t->name == x;
        case Node::K::Pi:
        case Node::K::Lam: return mentions(t->a, x) || (t->name != x && mentions(t->b, x));
        case Node::K::Fixpoint: {
            for (const auto& a : t->args)
                if (mentions(a, x)) return true;
            return mentions(t->a, x) || (t->name != x && mentions(t->b, x));
        }
        case Node::K::Let: {
            for (const auto& [n, e] : t->decls) {
                if (mentions(e, x)) return true;
                if (n == x) return false;
            }
            return mentions(t->b, x);
        }
        default: break;
    }
    if (mentions(t->a, x) || mentions(t->b, x)) return true;
    for (const auto& a : t->args)
        if (mentions(a, x)) return true;
    return false;
}

/// head β-reduction (no definition unfolded)
MT beta(MT t) {
    std::vector<MT> l;
    while (true) {
        if (t->k == M::Term::K::Appl) {
            std::vector<MT> m(t->args.begin() + 1, t->args.end());
            m.insert(m.end(), l.begin(), l.end());
            l = std::move(m);
            t = t->args[0];
            continue;
        }
        if (t->k == M::Term::K::Lambda && !l.empty()) {
            t = M::subst1(l.front(), t->b);
            l.erase(l.begin());
            continue;
        }
        break;
    }
    if (l.empty()) return t;
    l.insert(l.begin(), t);
    return M::appl(std::move(l));
}

MT mkapp(const MT& f, std::vector<MT> args) {
    if (args.empty()) return f;
    if (f->k == M::Term::K::Appl) {
        std::vector<MT> l = f->args;
        l.insert(l.end(), args.begin(), args.end());
        return M::appl(std::move(l));
    }
    args.insert(args.begin(), f);
    return M::appl(std::move(args));
}

const std::string HOLE = "cic:/christine/hole/";
bool is_hole(const MT& t) { return t->k == M::Term::K::Const && M::string_of_uri(t->ref.uri).rfind(HOLE, 0) == 0; }

/// t with each hole replaced by its solution
MT fill(const MT& t, const std::map<M::Uri, MT>& sol) {
    if (is_hole(t)) {
        auto it = sol.find(t->ref.uri);
        return it == sol.end() ? t : it->second;
    }
    switch (t->k) {
        case M::Term::K::Appl: {
            std::vector<MT> l;
            for (const auto& x : t->args) l.push_back(fill(x, sol));
            return M::appl(std::move(l));
        }
        case M::Term::K::Prod: return M::prod(t->name, fill(t->a, sol), fill(t->b, sol));
        case M::Term::K::Lambda: return M::lambda(t->name, fill(t->a, sol), fill(t->b, sol));
        case M::Term::K::LetIn: return M::letin(t->name, fill(t->a, sol), fill(t->b, sol), fill(t->c, sol));
        case M::Term::K::Match: {
            std::vector<MT> pl;
            for (const auto& x : t->args) pl.push_back(fill(x, sol));
            return M::match(t->ref, fill(t->a, sol), fill(t->b, sol), std::move(pl));
        }
        default: return t;
    }
}
bool has_hole(const MT& t) {
    if (!t) return false;
    if (is_hole(t)) return true;
    if (has_hole(t->a) || has_hole(t->b) || has_hole(t->c)) return true;
    for (const auto& x : t->args)
        if (has_hole(x)) return true;
    return false;
}

/// first-order matching of a pattern with holes against a term (both in the same context, no
/// binder crossed: a hole under a binder is not solved)
void solve(const MT& p, const MT& t, std::map<M::Uri, MT>& sol, int depth = 0) {
    if (!p || !t) return;
    if (is_hole(p)) {
        if (depth == 0 && !sol.count(p->ref.uri) && !has_hole(t)) sol[p->ref.uri] = t;
        return;
    }
    if (p->k != t->k) return;
    const int d2 = (p->k == M::Term::K::Prod || p->k == M::Term::K::Lambda) ? depth + 1 : depth;
    solve(p->a, t->a, sol, depth);
    solve(p->b, t->b, sol, d2);
    if (p->args.size() == t->args.size())
        for (std::size_t i = 0; i < p->args.size(); ++i) solve(p->args[i], t->args[i], sol, depth);
}

/// t with every occurrence of `pat` replaced by `rep` (both lifted under binders): the indices of
/// a match generalised in its return type, as a refiner does
MT generalize(const MT& t, const MT& pat, const MT& rep) {
    if (M::equal(t, pat)) return rep;
    switch (t->k) {
        case M::Term::K::Appl: {
            std::vector<MT> l;
            for (const auto& x : t->args) l.push_back(generalize(x, pat, rep));
            return M::appl(std::move(l));
        }
        case M::Term::K::Prod:
        case M::Term::K::Lambda: {
            const MT a = generalize(t->a, pat, rep), b = generalize(t->b, M::lift(1, pat), M::lift(1, rep));
            return t->k == M::Term::K::Prod ? M::prod(t->name, a, b) : M::lambda(t->name, a, b);
        }
        case M::Term::K::LetIn:
            return M::letin(t->name, generalize(t->a, pat, rep), generalize(t->b, pat, rep), generalize(t->c, M::lift(1, pat), M::lift(1, rep)));
        case M::Term::K::Match: {
            std::vector<MT> pl;
            for (const auto& x : t->args) pl.push_back(generalize(x, pat, rep));
            return M::match(t->ref, generalize(t->a, pat, rep), generalize(t->b, pat, rep), std::move(pl));
        }
        default: return t;
    }
}

/// a local context: (name, type, body), innermost first
struct Local {
    std::string name;
    MT type, body;
};

class Translator {
public:
    explicit Translator(const Env& env) : env_(env) {}

    M::Environment kenv;
    std::size_t objects = 0;
    /// the definitions written with no type
    std::set<std::string> untyped;

    /// the Matita constant of a Christine global name (translated, with what it uses, and added
    /// to the kernel's environment, not checked yet)
    MT global(const std::string& name) {
        if (name == "Any") throw Untranslatable("an implicit term (Any) the translation cannot fill");
        if (auto it = globals_.find(name); it != globals_.end()) return it->second;
        if (IndP ip = find_inductive(name)) return inductive(ip);
        const std::string q = qualified(name);
        const T* d = env_.defs.get(q);
        std::string key = q;
        if (!d) {
            d = env_.defs.get(name);
            key = name;
        }
        if (d) {
            if (!*d) throw Untranslatable("a proof the tactics left without a term: " + name);
            if (auto c = constructor_of(*d)) return globals_[name] = *c;
            return globals_[name] = definition(key, *d);
        }
        if (const T* ty = env_.global_ctx.get(q); ty || env_.global_ctx.get(name)) return globals_[name] = axiom(ty ? q : name);
        if (const auto* c = env_.ctx.find(name)) return globals_[name] = axiom_of(name, c->type);
        throw Untranslatable("unknown name " + name);
    }

    /// the module's own declarations, checked
    void check_decl_name(const std::string& n, KernelReport& r) {
        try {
            const MT c = global(n);
            kenv.get_checked_obj(c->ref.uri);
            ++r.checked;
        } catch (const Untranslatable& e) {
            r.untranslated.emplace_back(n, e.what());
        } catch (const std::exception& e) {
            r.refused.emplace_back(n, e.what());
        }
    }

private:
    const Env& env_;
    std::map<std::string, MT> globals_;
    std::set<std::string> in_progress_;
    int holes_ = 0, aux_ = 0;
    // ---------------------------------------------------------------- the refiner's metavariables
    // What Christine leaves implicit as Any -- a binder's type (forall A B, …; Fixpoint count n l),
    // a match's return type with none expected -- is a metavariable: an axiom of a large universe
    // for the time of the definition (so that reduction and typing go through it), solved by
    // unification where the elaboration checks a term against a type, and replaced by its solution
    // before the kernel sees the definition; one left unsolved refuses the definition.
    std::map<M::Uri, MT> metas_;
    std::vector<M::Uri> meta_axioms_;
    int metas_made_ = 0;
    MT new_meta() {
        M::Ref r;
        r.uri = M::uri_of_string(HOLE + "m" + std::to_string(++metas_made_) + ".con");
        r.k = M::Ref::K::Decl;
        M::Obj o;
        o.uri = r.uri;
        o.k = M::Obj::K::Constant;
        o.name = "?" + std::to_string(metas_made_);
        o.type = uni(50);
        kenv.add(std::move(o));
        meta_axioms_.push_back(r.uri);
        return M::cnst(r);
    }
    /// a hole of an application's implicit argument (app_spine's own), not a metavariable
    bool has_local_hole(const MT& t) const {
        if (!t) return false;
        if (is_hole(t) && !is_meta(t)) return true;
        if (has_local_hole(t->a) || has_local_hole(t->b) || has_local_hole(t->c)) return true;
        for (const auto& x : t->args)
            if (has_local_hole(x)) return true;
        return false;
    }
    bool is_meta(const MT& t) const { return is_hole(t) && std::find(meta_axioms_.begin(), meta_axioms_.end(), t->ref.uri) != meta_axioms_.end(); }
    /// t with the metavariables solved so far replaced (their solutions may hold others)
    MT full(MT t) const {
        for (int i = 0; i < 64 && t && has_hole(t); ++i) {
            const MT u = fill(t, metas_);
            if (M::equal(u, t)) break;
            t = u;
        }
        return t;
    }
    static bool closed(const MT& t, int depth = 0) {
        if (!t) return true;
        if (t->k == M::Term::K::Rel) return t->n <= depth;
        const int d2 = (t->k == M::Term::K::Prod || t->k == M::Term::K::Lambda) ? depth + 1 : depth;
        if (!closed(t->a, depth) || !closed(t->b, d2) || !closed(t->c, depth + 1)) return false;
        for (const auto& x : t->args)
            if (!closed(x, depth)) return false;
        return true;
    }
    bool occurs(const M::Uri& u, const MT& t) const {
        if (!t) return false;
        if (is_hole(t) && t->ref.uri == u) return true;
        if (occurs(u, t->a) || occurs(u, t->b) || occurs(u, t->c)) return true;
        for (const auto& x : t->args)
            if (occurs(u, x)) return true;
        return false;
    }
    /// a and b made equal by solving metavariables (first order; a solution closed, a metavariable
    /// standing for a closed term); what cannot be unified is left to the kernel's conversion
    void unify(const std::vector<Local>& ctx, MT a, MT b, int depth = 0) {
        a = full(a);
        b = full(b);
        if (!a || !b || M::equal(a, b)) return;
        if (is_meta(a) && closed(b, 0) && !occurs(a->ref.uri, b)) {
            metas_[a->ref.uri] = b;
            return;
        }
        if (is_meta(b) && closed(a, 0) && !occurs(b->ref.uri, a)) {
            metas_[b->ref.uri] = a;
            return;
        }
        if (a->k == b->k && a->args.size() == b->args.size()) {
            const int d2 = (a->k == M::Term::K::Prod || a->k == M::Term::K::Lambda) ? depth + 1 : depth;
            if (a->k == M::Term::K::Appl)
                for (std::size_t i = 0; i < a->args.size(); ++i) unify(ctx, a->args[i], b->args[i], depth);
            else if (a->k == M::Term::K::Prod || a->k == M::Term::K::Lambda) {
                unify(ctx, a->a, b->a, depth);
                unify(ctx, a->b, b->b, d2);
            }
            if (a->k == b->k && (a->k == M::Term::K::Appl || a->k == M::Term::K::Prod || a->k == M::Term::K::Lambda)) return;
        }
        // (different heads: their weak head normal forms, once)
        if (depth == 0) {
            try {
                const MT wa = whd(ctx, a), wb = whd(ctx, b);
                if (!M::equal(wa, a) || !M::equal(wb, b)) unify(ctx, wa, wb, depth + 1000);
            } catch (const std::exception&) {
            }
        }
    }
    /// the definition's terms with every metavariable solved, or refused
    MT solved(const MT& t, const std::string& what) const {
        const MT r = full(t);
        if (r && has_hole(r)) throw Untranslatable("an implicit term (Any) in " + what + " that nothing determines");
        return r;
    }
    /// a top-level definition's metavariables: its own (saved and restored around a nested one)
    struct Metas {
        Translator& t;
        std::map<M::Uri, MT> metas;
        std::vector<M::Uri> axioms;
        explicit Metas(Translator& tr) : t(tr), metas(std::move(tr.metas_)), axioms(std::move(tr.meta_axioms_)) {
            t.metas_.clear();
            t.meta_axioms_.clear();
        }
        ~Metas() {
            for (const auto& u : t.meta_axioms_) t.kenv.forget(u);
            t.metas_ = std::move(metas);
            t.meta_axioms_ = std::move(axioms);
        }
    };
    /// the fixpoint being defined: its name, and its reference (self calls)
    std::vector<std::pair<std::string, MT>> self_;
    std::map<std::string, MT> self_types_;
    /// the inductive types being translated: their arities
    std::map<M::Uri, MT> pending_;
    MT type_of_const(const MT& c) {
        if (auto it = pending_.find(c->ref.uri); it != pending_.end() && c->ref.k == M::Ref::K::Ind) return it->second;
        return M::type_of(kenv, {}, c);
    }

    std::string qualified(const std::string& name) const {
        if (const auto* mod = env_.name_to_mod.get(name)) return *mod == "local" ? name : *mod + "." + name;
        return name;
    }

    IndP find_inductive(const std::string& name) const {
        if (const IndP* i = env_.env.get(name)) return *i;
        if (const IndP* i = env_.env.get(qualified(name))) return *i;
        return nullptr;
    }
    IndP full_inductive(const IndP& ip) const {
        if (!ip->constrs_nil && !ip->params_nil) return ip;
        if (IndP f = find_inductive(ip->name)) return f;
        for (const auto& [k, i] : env_.env.map())
            if (names_match(k, ip->name)) return i;
        throw Untranslatable("an inductive type known by name only: " + ip->name);
    }

    M::Uri uri_for(const std::string& name, const std::string& ext) { return M::uri_of_string("cic:/christine/" + slashed(name) + "." + ext); }

    // ------------------------------------------------ objects

    MT inductive(const IndP& ip0) {
        const IndP ip = full_inductive(ip0);
        if (auto it = globals_.find("ind:" + ip->name); it != globals_.end()) return it->second;
        M::Ref r;
        r.uri = uri_for(ip->name, "ind");
        r.k = M::Ref::K::Ind;
        r.inductive = true;
        r.a = 0;
        r.b = static_cast<int>(ip->params.size());
        const MT self = M::cnst(r);
        globals_["ind:" + ip->name] = self;
        globals_[ip->name] = self;
        struct Undo {  // (not translated: forgotten)
            Translator& t;
            std::string n;
            M::Uri u;
            bool done = false;
            ~Undo() {
                t.pending_.erase(u);
                if (!done) t.globals_.erase("ind:" + n), t.globals_.erase(n);
            }
        } undo{*this, ip->name, r.uri};
        M::Obj o;
        o.uri = r.uri;
        o.k = M::Obj::K::Inductive;
        o.inductive = true;
        o.leftno = r.b;
        M::InductiveType it;
        it.name = ip->name;
        // the arity: Π params. (indices -> sort)
        std::vector<Local> ctx;
        std::vector<std::pair<std::string, MT>> ps;
        for (const auto& [x, ty] : ip->params) {
            const MT a = type(ctx, ty);
            ps.emplace_back(x, a);
            ctx.insert(ctx.begin(), Local{x, a, nullptr});
        }
        MT arity = ip->arity ? type(ctx, ip->arity) : uni(ip->level);
        for (auto p = ps.rbegin(); p != ps.rend(); ++p) arity = M::prod(p->first, p->second, arity);
        it.arity = arity;
        pending_[r.uri] = arity;  // (its constructors name it before it is added)
        for (const auto& c : ip->constrs) it.constructors.push_back({{}, c.name, type({}, c.type)});
        o.types.push_back(std::move(it));
        add(std::move(o));
        undo.done = true;
        return self;
    }

    std::optional<MT> constructor_of(const T& d) {
        T b = d;
        std::size_t lams = 0;
        while (is(b, Node::K::Lam)) {
            b = b->b;
            ++lams;
        }
        if (!is(b, Node::K::Constr) || b->args.size() != lams) return std::nullopt;
        return constructor(b->ind, b->index);
    }
    MT constructor(const IndP& ip0, int index) {
        const IndP ip = full_inductive(ip0);
        const MT ind = inductive(ip);
        M::Ref r = ind->ref;
        r.k = M::Ref::K::Con;
        r.a = 0;
        r.b = index;
        r.c = static_cast<int>(ip->params.size());
        return M::cnst(r);
    }

    MT uni(long long v) {
        if (v >= 0) kenv.declare_levels(static_cast<int>(v));
        return universe_of(v);
    }

    MT axiom_of(const std::string& name, const T& ty) {
        M::Obj o;
        o.uri = uri_for(name, "con");
        o.k = M::Obj::K::Constant;
        o.name = name;
        o.type = type({}, ty);
        M::Ref r;
        r.uri = o.uri;
        r.k = M::Ref::K::Decl;
        add(std::move(o));
        return M::cnst(r);
    }
    MT axiom(const std::string& name) {
        const T* ty = env_.global_ctx.get(name);
        if (!ty) throw Untranslatable("no type for " + name);
        return axiom_of(name, *ty);
    }

    MT definition(const std::string& name, const T& body) {
        if (!in_progress_.insert(name).second) throw Untranslatable("a definition using itself: " + name);
        struct Done {
            std::set<std::string>& s;
            std::string n;
            ~Done() { s.erase(n); }
        } done{in_progress_, name};
        const T* ty = env_.global_ctx.get(name);
        if (!ty) throw Untranslatable("no type for " + name);
        Metas scope(*this);
        M::Obj o;
        o.uri = uri_for(name, "con");
        o.k = M::Obj::K::Constant;
        o.name = name;
        if ((untyped.count(name) || env_.untyped.get(name)) && !is(body, Node::K::Fixpoint)) {
            // no type written: the body's own (Christine's inference is not trusted for it: when
            // the body alone does not determine it -- a match -- it is the type the body is
            // checked against, which the kernel then checks)
            try {
                auto [b, bty] = elab({}, body, nullptr);
                o.body = b;
                o.type = bty;
            } catch (const Untranslatable&) {
                if (!written_type(*ty)) throw;
                o.type = type({}, *ty);
                o.body = check({}, body, o.type);
            }
        } else {
            const MT mty = type({}, *ty);
            if (is(body, Node::K::Fixpoint) && body->args.empty()) return fixpoint(name, body, mty);
            o.type = mty;
            o.body = check({}, body, mty);
        }
        o.type = solved(o.type, name + "'s type");
        o.body = solved(o.body, name);
        o.height = M::height_of(kenv, o);
        M::Ref r;
        r.uri = o.uri;
        r.k = M::Ref::K::Def;
        r.a = o.height;
        add(std::move(o));
        return M::cnst(r);
    }

    /// a top-level fixpoint: its structural argument the first the kernel accepts
    MT fixpoint(const std::string& name, const T& fix, const MT& mty) {
        int values = 0;
        for (MT t = M::whd(kenv, {}, mty); t->k == M::Term::K::Prod; t = M::whd(kenv, {}, t->b)) ++values;
        const M::Uri uri = uri_for(name, "con");
        std::string last;
        for (int recno = 0; recno < values; ++recno) {
            M::Ref r;
            r.uri = uri;
            r.k = M::Ref::K::Fix;
            r.a = 0;
            r.b = recno;
            for (int pass = 0; pass < 2; ++pass) {
                self_.emplace_back(fix->name, M::cnst(r));
                self_types_[fix->name] = mty;
                MT body;
                try {
                    body = check({}, fix->b, mty);
                } catch (...) {
                    self_.pop_back();
                    throw;
                }
                self_.pop_back();
                body = solved(body, name);
                M::Obj o;
                o.uri = uri;
                o.k = M::Obj::K::Fixpoint;
                o.inductive = true;
                o.funs.push_back(M::FixFun{{}, name, recno, solved(mty, name + "'s type"), body});
                o.height = M::height_of(kenv, o);
                if (pass == 0) {
                    r.c = o.height;
                    continue;
                }
                kenv.forget(uri);
                kenv.add(o);
                try {
                    kenv.get_checked_obj(uri);
                    ++objects;
                    return M::cnst(r);
                } catch (const std::exception& e) {
                    last = e.what();
                }
            }
        }
        kenv.forget(uri);
        throw M::TypeCheckerFailure("no structural argument makes " + name + " a fixpoint the kernel accepts: " + last);
    }

    void add(M::Obj o) {
        kenv.add(std::move(o));
        ++objects;
    }

    // ------------------------------------------------ terms

    static std::vector<M::Hyp> kctx(const std::vector<Local>& c) {
        std::vector<M::Hyp> out;
        for (const auto& l : c) out.push_back(M::Hyp{l.name, l.type, l.body});
        return out;
    }
    MT whd(const std::vector<Local>& ctx, const MT& t) { return M::whd(kenv, kctx(ctx), t); }

    MT type(const std::vector<Local>& ctx, const T& t) { return elab(ctx, t, nullptr).first; }
    MT check(const std::vector<Local>& ctx, const T& t, const MT& expected) {
        auto [x, ty] = elab(ctx, t, expected);
        if (expected && !meta_axioms_.empty()) unify(ctx, ty, expected);
        return x;
    }

    std::pair<MT, MT> elab(const std::vector<Local>& ctx, const T& t, const MT& expected) {
        switch (t->k) {
            case Node::K::Var: {
                if (t->name == "Any") {  // (implicit: a metavariable)
                    const MT m = new_meta();
                    return {m, type_of_const(m)};
                }
                for (std::size_t i = 0; i < ctx.size(); ++i)
                    if (ctx[i].name == t->name) return {M::rel(static_cast<int>(i) + 1), M::lift(static_cast<int>(i) + 1, ctx[i].type)};
                for (auto s = self_.rbegin(); s != self_.rend(); ++s)
                    if (s->first == t->name) return {s->second, self_types_.at(s->first)};
                const MT c = global(t->name);
                if (expected && c->ref.k == M::Ref::K::Con && c->ref.c > 0) return app_spine(ctx, c, type_of_const(c), {}, expected);
                return {c, type_of_const(c)};
            }
            case Node::K::Universe: {
                const MT u = uni(t->value);
                return {u, M::type_of(kenv, {}, u)};
            }
            case Node::K::Inductive: {
                const MT c = inductive(t->ind);
                return {c, type_of_const(c)};
            }
            case Node::K::Pi: {
                auto [a, aty] = elab(ctx, t->a, nullptr);
                auto inner = ctx;
                inner.insert(inner.begin(), Local{t->name, a, nullptr});
                auto [b, bty] = elab(inner, t->b, nullptr);
                // the sort of the product (NCicTypeChecker.sort_of_prod), from its parts' sorts
                const MT s1 = whd(ctx, aty), s2 = whd(inner, bty);
                if (s1->k != M::Term::K::Sort || s2->k != M::Term::K::Sort) throw Untranslatable("a product of a non-type: " + to_string(t));
                if (is_meta(full(a)) || is_meta(full(b))) return {M::prod(t->name, a, b), s2};  // (the kernel computes the sort)
                MT srt = s2;
                if (!s2->sort.prop && !s1->sort.prop) srt = M::sort(M::Sort{false, M::Environment::max(s1->sort.u, s2->sort.u)});
                return {M::prod(t->name, a, b), srt};
            }
            case Node::K::Lam: {
                MT a, cod;
                MT w = expected ? whd(ctx, expected) : nullptr;
                if (w && w->k != M::Term::K::Prod) w = nullptr;
                if (is_any(t->a)) {
                    a = w ? w->a : new_meta();
                } else {
                    a = type(ctx, t->a);
                }
                auto inner = ctx;
                inner.insert(inner.begin(), Local{t->name, a, nullptr});
                auto [b, bty] = elab(inner, t->b, w ? w->b : nullptr);
                return {M::lambda(t->name, a, b), M::prod(t->name, a, bty)};
            }
            case Node::K::App: return elab_app(ctx, t, expected);
            case Node::K::Constr: {
                const MT c = constructor(t->ind, t->index);
                return app_spine(ctx, c, M::type_of(kenv, {}, c), t->args, expected);
            }
            case Node::K::Let: {
                auto inner = ctx;
                std::vector<std::tuple<std::string, MT, MT>> ds;
                for (const auto& [n, e] : t->decls) {
                    auto [v, vty] = elab(inner, e, nullptr);
                    ds.emplace_back(n, vty, v);
                    inner.insert(inner.begin(), Local{n, vty, v});
                }
                // the expected type lifted under the definitions
                auto [b, bty] = elab(inner, t->b, expected ? M::lift(static_cast<int>(ds.size()), expected) : nullptr);
                for (auto d = ds.rbegin(); d != ds.rend(); ++d) {
                    b = M::letin(std::get<0>(*d), std::get<1>(*d), std::get<2>(*d), b);
                    bty = M::subst1(std::get<2>(*d), bty);
                }
                return {b, bty};
            }
            case Node::K::Number: {
                const IndP nat = find_inductive("nat");
                if (!nat) throw Untranslatable("a number, with no nat");
                MT n = constructor(nat, 1);
                const MT s = constructor(nat, 2);
                for (long long i = 0; i < t->value; ++i) n = M::appl({s, n});
                return {n, inductive(nat)};
            }
            case Node::K::Ind: return elab_match(ctx, t, expected);
            case Node::K::Fixpoint: {
                // a global fixpoint unfolded into the term (by simpl, say): that global
                for (const std::string& key : {qualified(t->name), t->name}) {
                    const T* d = env_.defs.get(key);
                    if (!d || !is(*d, Node::K::Fixpoint)) continue;
                    if ((*d)->name != t->name || !deep_equal((*d)->b, t->b)) continue;  // (its domain may be written with the types resolved)
                    const MT c = global(key);
                    return app_spine(ctx, c, type_of_const(c), t->args, expected);
                }
                throw Untranslatable("a local fixpoint");
            }
            case Node::K::String: throw Untranslatable("a string");
            case Node::K::Error: throw Untranslatable("an error term: " + t->str);
            default: throw Untranslatable("a surface term left after desugaring: " + to_string(t));
        }
    }

    std::pair<MT, MT> elab_app(const std::vector<Local>& ctx, const T& t, const MT& expected) {
        auto [h, args] = collect_app_args(t);
        if (is_any(h)) throw Untranslatable("an application of Any");
        auto [hm, hty] = elab(ctx, h, nullptr);
        return app_spine(ctx, hm, hty, args, expected);
    }

    /// head applied to args: each argument checked against its parameter; an `Any` argument is a
    /// hole, solved from a later argument's type or from the expected type
    std::pair<MT, MT> app_spine(const std::vector<Local>& ctx, const MT& head, MT ty, const std::vector<T>& args, const MT& expected) {
        std::vector<MT> out;
        std::map<M::Uri, MT> sol;
        std::vector<M::Uri> holes;
        for (const auto& arg : args) {
            ty = fill(ty, sol);
            const MT w = whd(ctx, ty);
            if (w->k != M::Term::K::Prod) throw Untranslatable("an application of a non-function: " + M::to_string(head));
            if (is_any(arg)) {
                M::Ref r;
                r.uri = M::uri_of_string(HOLE + std::to_string(++holes_));
                r.k = M::Ref::K::Decl;
                const MT hole = M::cnst(r);
                holes.push_back(r.uri);
                out.push_back(hole);
                ty = M::subst1(hole, w->b);
                continue;
            }
            MT a;
            if (has_local_hole(w->a)) {
                auto [x, xty] = elab(ctx, arg, nullptr);
                solve(w->a, full(xty), sol);
                unify(ctx, xty, fill(w->a, sol));
                a = x;
            } else {
                a = check(ctx, arg, w->a);
            }
            out.push_back(a);
            ty = M::subst1(a, w->b);
        }
        ty = fill(ty, sol);
        // a constructor without its parameters (Coq's implicit arguments: nil for nil nat), where
        // a type is expected: the parameters are holes, which the expected type determines
        if (expected && head->k == M::Term::K::Const && head->ref.k == M::Ref::K::Con && static_cast<int>(args.size()) < head->ref.c &&
            whd(ctx, expected)->k != M::Term::K::Prod)
            for (int i = static_cast<int>(args.size()); i < head->ref.c; ++i) {
                const MT w = whd(ctx, ty);
                if (w->k != M::Term::K::Prod) break;
                M::Ref r;
                r.uri = M::uri_of_string(HOLE + std::to_string(++holes_));
                r.k = M::Ref::K::Decl;
                const MT hole = M::cnst(r);
                holes.push_back(r.uri);
                out.push_back(hole);
                ty = M::subst1(hole, w->b);
            }
        if (expected && has_local_hole(ty)) solve(ty, full(expected), sol);
        for (M::Uri u : holes)
            if (!sol.count(u)) throw Untranslatable("an implicit argument (Any) of " + M::to_string(head) + " that nothing determines");
        for (auto& x : out) x = fill(x, sol);
        return {mkapp(head, std::move(out)), fill(ty, sol)};
    }

    /// Christine's eliminator: a match (case analysis), each case's induction hypotheses unused;
    /// one that is used makes the match a fixpoint of its own (a recursor)
    std::pair<MT, MT> elab_match(const std::vector<Local>& ctx, const T& t, const MT& expected) {
        auto [sc, scty] = elab(ctx, t->b, nullptr);
        if (is_meta(full(scty)) && t->ind) {
            // a scrutinee of an implicit type: the inductive the match is on, its parameters and
            // indices metavariables
            const MT ind = inductive(t->ind);
            std::vector<MT> l{ind};
            for (MT ar = whd(ctx, type_of_const(ind)); ar->k == M::Term::K::Prod; ar = whd(ctx, ar->b)) l.push_back(new_meta());
            unify(ctx, scty, l.size() == 1 ? ind : M::appl(l));
        }
        scty = full(scty);
        const MT w = whd(ctx, scty);
        const MT& h = w->k == M::Term::K::Appl ? w->args[0] : w;
        if (h->k != M::Term::K::Const || h->ref.k != M::Ref::K::Ind) throw Untranslatable("a match on a term of a non-inductive type " + M::to_string(w));
        const M::Ref iref = h->ref;
        const M::Obj& io = kenv.get_checked_obj(iref.uri);
        const int leftno = io.leftno;
        std::vector<MT> targs;
        if (w->k == M::Term::K::Appl) targs.assign(w->args.begin() + 1, w->args.end());
        if (static_cast<int>(targs.size()) < leftno) throw Untranslatable("a partially applied inductive type");
        const std::vector<MT> params(targs.begin(), targs.begin() + leftno), indices(targs.begin() + leftno, targs.end());
        const int nidx = static_cast<int>(indices.size());
        // the index binders' types: the arity after the parameters
        MT ar = io.types[0].arity;
        for (const auto& p : params) {
            const MT pw = whd(ctx, ar);
            ar = M::subst1(p, pw->b);
        }
        std::vector<std::pair<std::string, MT>> idx_binders;  // in the context of ctx (+ previous indices)
        std::vector<Local> mctx = ctx;
        for (int i = 0; i < nidx; ++i) {
            const MT aw = whd(mctx, ar);
            idx_binders.emplace_back("i" + std::to_string(i), aw->a);
            mctx.insert(mctx.begin(), Local{"i" + std::to_string(i), aw->a, nullptr});
            ar = aw->b;
        }
        // x : I params i0 … : the parameters lifted over the index binders
        std::vector<MT> xargs{M::cnst(iref)};
        for (const auto& p : params) xargs.push_back(M::lift(nidx, p));
        for (int i = 0; i < nidx; ++i) xargs.push_back(M::rel(nidx - i));
        const MT xty = xargs.size() == 1 ? M::cnst(iref) : M::appl(xargs);
        auto xctx = mctx;
        xctx.insert(xctx.begin(), Local{"x", xty, nullptr});
        // the return type, under the index binders and x
        MT body;
        const T& mot = t->a;
        if (is(mot, Node::K::Lam) && is_any(mot->b)) {
            // (none expected: a metavariable, which the cases solve)
            body = M::lift(nidx + 1, expected ? expected : new_meta());
        } else if (is(mot, Node::K::Lam)) {
            auto inner = xctx;
            inner[0].name = mot->name;
            body = type(inner, mot->b);
        } else {
            throw Untranslatable("a match whose return type is not a function: " + to_string(mot));
        }
        // the indices of the scrutinee's type, where the return type names them, become its binders
        for (int i = 0; i < nidx; ++i) body = generalize(body, M::lift(nidx + 1, indices[static_cast<std::size_t>(i)]), M::rel(nidx - i + 1));
        // (and the scrutinee itself, when it is a variable: a dependent match)
        if (sc->k == M::Term::K::Rel) body = generalize(body, M::lift(nidx + 1, sc), M::rel(1));
        const MT plain_body = body;
        // the variables whose types name the scrutinee variable, and that the cases use, are
        // generalised too (each case sees them at its constructor):
        //   match x return λx. Π d…. T with … end d…
        std::vector<int> deps;  // their indices in ctx, outermost first
        std::vector<std::string> dep_names;
        if (sc->k == M::Term::K::Rel) {
            const MT mark = M::rel(1 << 20);
            auto names = [&](const MT& ty, const MT& v) { return !M::equal(generalize(ty, v, mark), ty); };
            for (int r = sc->n - 1; r >= 1; --r) {
                const Local& l = ctx[static_cast<std::size_t>(r - 1)];
                if (l.body) continue;
                const MT ty = M::lift(r, l.type);
                if (!names(ty, sc)) continue;
                bool used = false, other = false;
                for (const auto& c : t->args) used = used || mentions(c, l.name);
                for (int d : deps) other = other || names(ty, M::rel(d));
                if (used && !other) deps.push_back(r), dep_names.push_back(l.name);
            }
        }
        const int k = static_cast<int>(deps.size());
        if (k > 0) {
            MT nb = M::lift(k, body);
            for (int j = 0; j < k; ++j) nb = generalize(nb, M::rel(deps[static_cast<std::size_t>(j)] + nidx + 1 + k), M::rel(k - j));
            std::vector<MT> tys;
            for (int j = 0; j < k; ++j) {
                MT ty = M::lift(nidx + 1 + j, M::lift(deps[static_cast<std::size_t>(j)], ctx[static_cast<std::size_t>(deps[static_cast<std::size_t>(j)] - 1)].type));
                for (int i = 0; i < nidx; ++i) ty = generalize(ty, M::lift(nidx + 1 + j, indices[static_cast<std::size_t>(i)]), M::rel(nidx - i + 1 + j));
                tys.push_back(generalize(ty, M::lift(nidx + 1 + j, sc), M::rel(1 + j)));
            }
            for (int j = k - 1; j >= 0; --j) nb = M::prod(dep_names[static_cast<std::size_t>(j)], tys[static_cast<std::size_t>(j)], nb);
            body = nb;
        }
        auto with_deps = [&](MT m) {
            if (k == 0) return m;
            std::vector<MT> l{m};
            for (int d : deps) l.push_back(M::rel(d));
            return M::appl(std::move(l));
        };
        MT motive = M::lambda("x", xty, body);
        for (auto b = idx_binders.rbegin(); b != idx_binders.rend(); ++b) motive = M::lambda(b->first, b->second, motive);
        // the cases
        const auto& cons = io.types[0].constructors;
        if (t->args.size() != cons.size()) throw Untranslatable("a match with " + std::to_string(t->args.size()) + " cases for " + std::to_string(cons.size()) + " constructors");
        MT pmotive = M::lambda("x", xty, plain_body);
        for (auto b = idx_binders.rbegin(); b != idx_binders.rend(); ++b) pmotive = M::lambda(b->first, b->second, pmotive);
        std::vector<MT> rt{pmotive};
        rt.insert(rt.end(), indices.begin(), indices.end());
        rt.push_back(sc);
        const MT result_type = beta(M::appl(rt));
        try {
            std::vector<MT> branches;
            for (std::size_t j = 0; j < cons.size(); ++j)
                branches.push_back(branch(ctx, iref, leftno, params, motive, cons[j].type, static_cast<int>(j) + 1, t->args[j], nullptr, dep_names));
            return {with_deps(M::match(iref, motive, sc, std::move(branches))), result_type};
        } catch (const IhUsed&) {
        }
        return {with_deps(recursor(ctx, t, iref, io, params, indices, idx_binders, xty, motive, sc, dep_names)), result_type};
    }

    /// a match whose cases use their induction hypotheses: a fixpoint of its own, over the local
    /// context (λ-lifted), the indices and the scrutinee, its recursive calls the hypotheses
    ///   F := fix F (ctx…) (i…) (x : I params i…) : motive i… x ≝ match x with … ih ≝ F ctx… i_y… y …
    /// and the match is F applied to the context's variables, the indices and the scrutinee
    MT recursor(const std::vector<Local>& ctx, const T& t, const M::Ref& iref, const M::Obj& io, const std::vector<MT>& params,
                const std::vector<MT>& indices, const std::vector<std::pair<std::string, MT>>& idx_binders, const MT& xty, const MT& motive,
                const MT& sc, const std::vector<std::string>& dep_names) {
        if (!self_.empty()) throw Untranslatable("an induction hypothesis used inside a fixpoint");
        for (const auto& l : ctx)
            if (l.body) throw Untranslatable("an induction hypothesis used under a local definition");
        const int m = static_cast<int>(ctx.size()), nidx = static_cast<int>(indices.size());
        const int leftno = io.leftno;
        // its type: Π ctx. Π i…. Π x : I params i…. motive i… x
        MT mbody = motive;
        for (int i = 0; i < nidx + 1; ++i) mbody = mbody->b;  // under the motive's λs
        MT fty = M::prod("x", xty, mbody);
        for (auto b = idx_binders.rbegin(); b != idx_binders.rend(); ++b) fty = M::prod(b->first, b->second, fty);
        for (const auto& l : ctx) fty = M::prod(l.name, l.type, fty);
        const M::Uri uri = uri_for("aux.rect" + std::to_string(++aux_), "con");
        M::Ref r;
        r.uri = uri;
        r.k = M::Ref::K::Fix;
        r.a = 0;
        r.b = m + nidx;
        // inside: the context [x, i…, ctx…]
        std::vector<Local> inner = ctx;
        for (const auto& [n, ty] : idx_binders) inner.insert(inner.begin(), Local{n, ty, nullptr});
        inner.insert(inner.begin(), Local{"x", xty, nullptr});
        std::vector<MT> iparams;
        for (const auto& p : params) iparams.push_back(M::lift(nidx + 1, p));
        const MT imotive = M::lift(nidx + 1, motive);
        const auto& cons = io.types[0].constructors;
        M::Obj o;
        for (int pass = 0; pass < 2; ++pass) {
            const MT fref = M::cnst(r);
            IhMaker ih = [&](const std::vector<Local>& at, const std::vector<MT>& yidx, const MT& y) {
                const int depth = static_cast<int>(at.size()) - m;
                std::vector<MT> l{fref};
                for (int j = m - 1; j >= 0; --j) l.push_back(M::rel(j + 1 + depth));
                l.insert(l.end(), yidx.begin(), yidx.end());
                l.push_back(y);
                return M::appl(std::move(l));
            };
            std::vector<MT> branches;
            for (std::size_t j = 0; j < cons.size(); ++j)
                branches.push_back(branch(inner, iref, leftno, iparams, imotive, cons[j].type, static_cast<int>(j) + 1, t->args[j], ih, dep_names));
            MT body = M::match(iref, imotive, M::rel(1), std::move(branches));
            body = M::lambda("x", xty, body);
            for (auto b = idx_binders.rbegin(); b != idx_binders.rend(); ++b) body = M::lambda(b->first, b->second, body);
            for (const auto& l : ctx) body = M::lambda(l.name, l.type, body);
            o = M::Obj{};
            o.uri = uri;
            o.k = M::Obj::K::Fixpoint;
            o.inductive = true;
            o.funs.push_back(M::FixFun{{}, "rect", m + nidx, fty, body});
            o.height = M::height_of(kenv, o);
            r.c = o.height;
        }
        add(o);
        std::vector<MT> call{M::cnst(r)};
        for (int j = m - 1; j >= 0; --j) call.push_back(M::rel(j + 1));
        call.insert(call.end(), indices.begin(), indices.end());
        call.push_back(sc);
        return M::appl(std::move(call));
    }

    /// the induction hypothesis of a recursive argument (the context with it bound innermost, its
    /// indices, the argument): the recursive call, or none (a plain match)
    using IhMaker = std::function<MT(const std::vector<Local>&, const std::vector<MT>&, const MT&)>;

    MT branch(const std::vector<Local>& ctx, const M::Ref& iref, int leftno, const std::vector<MT>& params, const MT& motive, MT ctype, int j, T c,
              const IhMaker& ih = nullptr, const std::vector<std::string>& dep_names = {}) {
        for (const auto& p : params) {
            const MT pw = whd(ctx, ctype);
            ctype = M::subst1(p, pw->b);
        }
        struct Bound {
            bool let;
            std::string name;
            MT ty, val;
        };
        std::vector<Bound> bound;  // outermost first
        auto inner = ctx;
        int eta = 0;
        auto depth = [&] { return static_cast<int>(bound.size()); };
        while (true) {
            const MT cw = whd(inner, ctype);
            if (cw->k != M::Term::K::Prod) {
                ctype = cw;
                break;
            }
            // is this argument recursive (its type, or its codomain, the inductive type)?
            MT dom = whd(inner, cw->a);
            while (dom->k == M::Term::K::Prod) dom = whd(inner, dom->b);
            const MT& dh = dom->k == M::Term::K::Appl ? dom->args[0] : dom;
            const bool recursive = dh->k == M::Term::K::Const && dh->ref.uri == iref.uri && dh->ref.k == M::Ref::K::Ind;
            std::string x;
            if (is(c, Node::K::Lam)) {
                x = c->name;
                c = c->b;
            } else {
                x = "eta" + std::to_string(++eta);
                c = app(c, var(x));
            }
            bound.push_back({false, x, cw->a, nullptr});
            inner.insert(inner.begin(), Local{x, cw->a, nullptr});
            ctype = cw->b;
            // (Christine passes a recursive argument's hypothesis to a case that is still a λ after it,
            // as its desugaring writes them; one that is not takes none)
            if (!recursive || !is(c, Node::K::Lam)) continue;
            if (mentions(c->b, c->name)) {
                if (!ih) throw IhUsed();
                // ih ≝ the recursive call on the argument (Rel 1), of the motive's type there
                const MT yw = whd(inner, M::lift(1, cw->a));
                if (yw->k == M::Term::K::Prod) throw Untranslatable("the induction hypothesis of a function argument");
                std::vector<MT> yidx;
                if (yw->k == M::Term::K::Appl) yidx.assign(yw->args.begin() + 1 + leftno, yw->args.end());
                const MT value = ih(inner, yidx, M::rel(1));
                std::vector<MT> ma{M::lift(depth(), motive)};
                ma.insert(ma.end(), yidx.begin(), yidx.end());
                ma.push_back(M::rel(1));
                const MT ihty = beta(M::appl(ma));
                bound.push_back({true, c->name, ihty, value});
                inner.insert(inner.begin(), Local{c->name, ihty, value});
                ctype = M::lift(1, ctype);  // (the rest of the telescope, under the definition too)
            }
            c = c->b;
        }
        // the expected type: the motive at the constructor's indices and the constructor applied
        const int n = depth();
        std::vector<MT> rargs;
        if (ctype->k == M::Term::K::Appl) rargs.assign(ctype->args.begin() + 1 + leftno, ctype->args.end());
        M::Ref cr = iref;
        cr.k = M::Ref::K::Con;
        cr.a = 0;
        cr.b = j;
        cr.c = leftno;
        std::vector<MT> cargs;
        for (const auto& p : params) cargs.push_back(M::lift(n, p));
        for (int i = 0; i < n; ++i)
            if (!bound[static_cast<std::size_t>(i)].let) cargs.push_back(M::rel(n - i));
        std::vector<MT> mapp{M::lift(n, motive)};
        mapp.insert(mapp.end(), rargs.begin(), rargs.end());
        mapp.push_back(mkapp(M::cnst(cr), cargs));
        MT expected = beta(M::appl(mapp));
        for (const auto& d : dep_names) {  // (the generalised variables, at this constructor)
            const MT ew = whd(inner, expected);
            bound.push_back({false, d, ew->a, nullptr});
            inner.insert(inner.begin(), Local{d, ew->a, nullptr});
            expected = ew->b;
        }
        MT b = check(inner, c, expected);
        for (auto x = bound.rbegin(); x != bound.rend(); ++x) b = x->let ? M::letin(x->name, x->ty, x->val, b) : M::lambda(x->name, x->ty, b);
        return b;
    }
};

}  // namespace

KernelReport kernel_check(const Env& env, const Module& desugared, const std::string& prefix) {
    KernelReport r;
    Translator tr(env);
    for (const auto& d : desugared.decls)
        if (d.k == Decl::K::Value && !written_type(d.type) && d.expr) tr.untyped.insert(prefix + d.name);
    for (const auto& d : desugared.decls) {
        std::string n;
        if (d.k == Decl::K::Value) n = d.name;
        else if (d.k == Decl::K::Data) n = d.name;
        else if (d.k == Decl::K::InductiveDecl && d.inductive) n = d.inductive->name;
        else continue;
        tr.check_decl_name(prefix + n, r);
    }
    r.objects = tr.objects;
    return r;
}

}  // namespace christine
