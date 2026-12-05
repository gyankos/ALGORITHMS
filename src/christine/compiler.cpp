// formallogic -- Christine: the compiler (lib/christine/compiler.ex), the module loader and the
// REPL (lib/mix/tasks/christine.repl.ex).  The original ends by generating BEAM code; here a
// module ends with its environment, whose definitions spec::christine compiles to While.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <functional>
#include <fstream>
#include <regex>
#include <set>
#include <sstream>
#include <thread>

#if defined(__unix__) || defined(__APPLE__)
#include <pthread.h>
#endif

#include "christine/christine.hpp"
#include "christine/kernel_check.hpp"
#include "christine/semantics.hpp"

#ifndef CHRISTINE_DIR
#define CHRISTINE_DIR "christine"
#endif

namespace christine {

namespace fs = std::filesystem;

namespace {

std::string trim(const std::string& s) {
    const auto b = s.find_first_not_of(" \t\n\r");
    if (b == std::string::npos) return "";
    return s.substr(b, s.find_last_not_of(" \t\n\r") - b + 1);
}

void info(const Env& env, std::string& out, const std::string& msg) {
    if (env.verbose) out += msg + "\n";
}
void print(std::string& out, const std::string& msg) { out += msg + "\n"; }

void print_result(std::string& out, const T& type, const T& result, const std::string& crash = {}) {
    if (type) print(out, "TYPE: " + to_string(type));
    if (result) print(out, "EVAL: " + to_string(result));
    else if (!crash.empty()) print(out, "EVAL: {:error, {:eval_crash, \"" + crash + "\"}}");
}
void print_declaration(std::string& out, const std::string& name, const T& type, const T& term) {
    print(out, "⊢ Print: " + name);
    print_result(out, type, term);
}

T make_constr_term(int idx, const IndP& ind, const T& ty, std::vector<std::string> vars) {
    if (is(ty, Node::K::Pi)) {
        const std::string name = ty->name == "_" ? "a" + std::to_string(vars.size()) : ty->name;
        vars.push_back(name);
        return lam(name, ty->a, make_constr_term(idx, ind, ty->b, vars));
    }
    std::vector<T> args;
    for (const auto& v : vars) args.push_back(var(v));
    return constr(idx, ind, args);
}


/// The elimination principle of an inductive type, as Matita and Coq generate it (I_ind, I_rect):
///   I_ind : ∀ params. ∀ P : (∀ indices. [I params indices ->] Prop). C_1 -> … -> C_n ->
///           ∀ indices. ∀ t : I params indices. P indices [t]
/// where C_k is the type of the k-th constructor with P idx [a] after each recursive argument a,
/// and the conclusion P idx_k [c_k params args]; the motive depends on the term unless the type
/// is a proposition (eq_ind : ∀ A x. ∀ P : A -> Prop. P x -> ∀ y. eq A x y -> P y: Leibniz's
/// principle).  Its term is the eliminator (Ind) on t, each case passing its arguments and
/// induction hypotheses to the corresponding C_k.
std::pair<T, T> elimination(const IndP& ind, const std::string& short_name) {
    std::vector<std::pair<std::string, T>> indices;
    bool prop = false;
    {
        T a = ind->arity;
        int j = 0;
        while (is(a, Node::K::Pi)) {
            indices.emplace_back(a->name == "_" || a->name.empty() ? (j == 0 ? std::string("y") : "y" + std::to_string(j)) : a->name, a->a);
            a = a->b;
            ++j;
        }
        prop = is(a, Node::K::Universe) && a->value < 0;
        if (!ind->arity) prop = false;
    }
    const bool dependent = !prop;
    auto apply_all = [](T f, const std::vector<T>& xs) {
        for (const auto& x : xs) f = app(f, x);
        return f;
    };
    std::vector<T> param_vars, index_vars;
    for (const auto& [n, t] : ind->params) param_vars.push_back(var(n));
    for (const auto& [n, t] : indices) index_vars.push_back(var(n));
    const T I = var(short_name);
    // P idx [t]
    auto motive_at = [&](const std::vector<T>& idx, const T& term) {
        T m = apply_all(var("P"), idx);
        return dependent ? app(m, term) : m;
    };
    // the motive's type: ∀ indices. [I params indices ->] Prop
    T motive_ty = universe(-1);
    if (dependent) motive_ty = pi("t", apply_all(apply_all(I, param_vars), index_vars), motive_ty);
    for (auto it = indices.rbegin(); it != indices.rend(); ++it) motive_ty = pi(it->first, it->second, motive_ty);
    std::vector<T> case_tys, cases;
    for (const auto& c : ind->constrs) {
        T t = c.type;
        for (std::size_t i = 0; i < ind->params.size() && is(t, Node::K::Pi); ++i) t = t->b;
        struct Arg {
            std::string name;
            T type;
            bool rec;
        };
        std::vector<Arg> args;
        int k = 0;
        while (is(t, Node::K::Pi)) {
            const std::string n = t->name == "_" || t->name.empty() ? "a" + std::to_string(k) : t->name;
            const T h = [&] {
                T x = t->a;
                while (is(x, Node::K::App)) x = x->a;
                return x;
            }();
            const bool rec = (is(h, Node::K::Var) && names_match(h->name, ind->name)) || (is(h, Node::K::Inductive) && names_match(h->ind->name, ind->name));
            args.push_back({n, t->a, rec});
            t = t->b;
            ++k;
        }
        // the indices of an occurrence of the type: its arguments after the parameters
        auto idx_of = [&](const T& ty) {
            auto [h, as] = collect_app_args(ty);
            (void)h;
            std::vector<T> out;
            for (std::size_t i = ind->params.size(); i < as.size(); ++i) out.push_back(as[i]);
            return out;
        };
        std::vector<T> cargs = param_vars;
        for (const auto& a : args) cargs.push_back(var(a.name));
        T cty = motive_at(idx_of(t), apply_all(var(c.name), cargs));
        T body = var("f_" + c.name);
        std::vector<std::pair<std::string, T>> binders;
        for (const auto& a : args) {
            binders.emplace_back(a.name, a.type);
            if (a.rec) binders.emplace_back("IH" + a.name, motive_at(idx_of(a.type), var(a.name)));
        }
        for (const auto& [n, ty] : binders) body = app(body, var(n));
        for (auto it = binders.rbegin(); it != binders.rend(); ++it) {
            cty = pi(it->first, it->second, cty);
            body = lam(it->first, it->second, body);
        }
        case_tys.push_back(cty);
        cases.push_back(body);
    }
    const T scrut_ty = apply_all(apply_all(I, param_vars), index_vars);
    // the type
    T ty = pi("t", scrut_ty, motive_at(index_vars, var("t")));
    for (auto it = indices.rbegin(); it != indices.rend(); ++it) ty = pi(it->first, it->second, ty);
    for (std::size_t k = ind->constrs.size(); k-- > 0;) ty = pi("f_" + ind->constrs[k].name, case_tys[k], ty);
    ty = pi("P", motive_ty, ty);
    for (auto it = ind->params.rbegin(); it != ind->params.rend(); ++it) ty = pi(it->first, it->second, ty);
    // the term
    T term = ind_elim(ind, lam("t", scrut_ty, motive_at(index_vars, var("t"))), cases, var("t"));
    term = lam("t", scrut_ty, term);
    for (auto it = indices.rbegin(); it != indices.rend(); ++it) term = lam(it->first, it->second, term);
    for (std::size_t k = ind->constrs.size(); k-- > 0;) term = lam("f_" + ind->constrs[k].name, case_tys[k], term);
    term = lam("P", motive_ty, term);
    for (auto it = ind->params.rbegin(); it != ind->params.rend(); ++it) term = lam(it->first, it->second, term);
    return {term, ty};
}


// ---------------------------------------------------------------- the kernel's checks
// (Asperti, Ricciotti, Sacerdoti Coen, Tassi, "A compact kernel for the calculus of inductive
// constructions", Sadhana 34(1), 2009: §6.2 positivity, §6.3 guarded by destructors)

bool occurs(const T& t, const std::string& name) {
    if (!t) return false;
    if (is(t, Node::K::Var)) return names_match(t->name, name);
    if (is(t, Node::K::Inductive)) return names_match(t->ind->name, name);
    if (occurs(t->a, name) || occurs(t->b, name)) return true;
    for (const auto& a : t->args)
        if (occurs(a, name)) return true;
    for (const auto& [n, d] : t->decls)
        if (occurs(d, name)) return true;
    return false;
}
T head_name_of(T t) {
    while (is(t, Node::K::App)) t = t->a;
    return t;
}
bool is_type_named(const T& h, const std::string& name) {
    return (is(h, Node::K::Var) && names_match(h->name, name)) || (is(h, Node::K::Inductive) && names_match(h->ind->name, name));
}

/// I occurs only strictly positively in V: not at all, or V = Π xs : Vs. I ts (or J ts, J another
/// inductive type taking I among its parameters only) with I in none of the Vs, nor in the ts
/// after I's parameters
bool strictly_positive(const T& v, const std::string& I, std::size_t params) {
    if (!occurs(v, I)) return true;
    T t = v;
    while (is(t, Node::K::Pi)) {
        if (occurs(t->a, I)) return false;
        t = t->b;
    }
    auto [h, args] = collect_app_args(t);
    if (is_type_named(h, I)) {
        for (std::size_t i = params; i < args.size(); ++i)
            if (occurs(args[i], I)) return false;
        return true;
    }
    // nested (list I): allowed in the parameters of another inductive type
    if (is(h, Node::K::Var) || is(h, Node::K::Inductive)) return true;
    return false;
}

std::optional<std::string> positivity(const IndP& ind) {
    for (const auto& c : ind->constrs) {
        T t = c.type;
        for (std::size_t i = 0; i < ind->params.size() && is(t, Node::K::Pi); ++i) t = t->b;
        while (is(t, Node::K::Pi)) {
            const bool dependent = t->name != "_" && occurs(t->b, t->name);
            if (dependent ? occurs(t->a, ind->name) : !strictly_positive(t->a, ind->name, ind->params.size()))
                return "non-positive occurrence of " + ind->name + " in the type of its constructor " + c.name + ": " + to_string(t->a);
            t = t->b;
        }
        auto [h, args] = collect_app_args(t);
        if (is_type_named(h, ind->name))
            for (std::size_t i = ind->params.size(); i < args.size(); ++i)
                if (occurs(args[i], ind->name)) return "the constructor " + c.name + " of " + ind->name + " has " + ind->name + " in its indices";
    }
    return std::nullopt;
}

/// The recursive calls of a fixpoint are on a structurally smaller argument (one position k for
/// all): a variable bound by a match on the k-th parameter, or on such a variable (possibly
/// applied: a function returning the type), recursively; the fixpoint not passed around
std::optional<std::string> guarded(const Env& env, const T& fix) {
    const std::string f = fix->name;
    std::vector<std::string> params;
    T body = fix->b;
    while (is(body, Node::K::Lam)) {
        params.push_back(body->name);
        body = body->b;
    }
    if (!occurs(body, f)) return std::nullopt;
    std::string why;
    auto lookup_ind = [&](const IndP& i) -> IndP {
        if (!i->constrs.empty()) return i;
        if (const IndP* x = env.env.get(i->name)) return *x;
        for (const auto& [n, d] : env.env.map())
            if (names_match(n, i->name)) return d;
        return i;
    };
    for (std::size_t k = 0; k < params.size(); ++k) {
        bool ok = true;
        std::function<void(const T&, std::set<std::string>, bool)> walk = [&](const T& t, std::set<std::string> small, bool shadowed) {
            if (!t || !ok) return;
            auto small_var = [&](const T& a) {
                const T h = head_name_of(a);
                return is(h, Node::K::Var) && small.contains(h->name);
            };
            switch (t->k) {
                case Node::K::Var:
                    if (!shadowed && t->name == f) {
                        ok = false;
                        why = f + " used without its arguments";
                    }
                    return;
                case Node::K::App: {
                    auto [h, args] = collect_app_args(t);
                    if (!shadowed && is_var(h, f)) {
                        if (args.size() <= k || !small_var(args[k])) {
                            ok = false;
                            why = "the recursive call " + to_string(t) + " is not on a part of " + params[k];
                            return;
                        }
                        for (const auto& a : args) walk(a, small, shadowed);
                        return;
                    }
                    walk(h, small, shadowed);
                    for (const auto& a : args) walk(a, small, shadowed);
                    return;
                }
                case Node::K::Lam:
                case Node::K::Pi:
                    walk(t->a, small, shadowed);
                    small.erase(t->name);
                    walk(t->b, small, shadowed || t->name == f);
                    return;
                case Node::K::Ind: {
                    walk(t->b, small, shadowed);
                    const bool on_seed = is(head_name_of(t->b), Node::K::Var) &&
                                         (head_name_of(t->b)->name == params[k] || small.contains(head_name_of(t->b)->name));
                    const IndP ind = lookup_ind(t->ind);
                    for (std::size_t c = 0; c < t->args.size(); ++c) {
                        T cs = t->args[c];
                        std::set<std::string> s2 = small;
                        bool sh = shadowed;
                        if (on_seed && c < ind->constrs.size()) {
                            // the pattern's variables of the type's recursive arguments are smaller
                            T ct = ind->constrs[c].type;
                            for (std::size_t i = 0; i < ind->params.size() && is(ct, Node::K::Pi); ++i) ct = ct->b;
                            while (is(ct, Node::K::Pi) && is(cs, Node::K::Lam)) {
                                T d = ct->a;
                                while (is(d, Node::K::Pi)) d = d->b;
                                const bool rec = is_type_named(head_name_of(d), ind->name);
                                s2.erase(cs->name);
                                if (rec) s2.insert(cs->name);
                                sh = sh || cs->name == f;
                                cs = cs->b;
                                // (its induction hypothesis, if bound)
                                if (rec && is(cs, Node::K::Lam) && (cs->name.rfind("ih", 0) == 0 || cs->name.rfind("IH", 0) == 0)) cs = cs->b;
                                ct = ct->b;
                            }
                        }
                        walk(cs, s2, sh);
                    }
                    return;
                }
                case Node::K::Let:
                    for (const auto& [n, d] : t->decls) walk(d, small, shadowed);
                    walk(t->b, small, shadowed);
                    return;
                case Node::K::Fixpoint: walk(t->b, small, shadowed || t->name == f); return;
                default:
                    walk(t->a, small, shadowed);
                    walk(t->b, small, shadowed);
                    for (const auto& a : t->args) walk(a, small, shadowed);
                    return;
            }
        };
        walk(body, {}, false);
        if (ok) return std::nullopt;
    }
    return f + " is not guarded by destructors: " + why;
}

using Loaded = std::set<std::string>;

struct Failure {
    std::string reason;
};

std::optional<std::string> find_module_path(const std::string& mod, const Paths& paths) {
    std::string file = mod;
    std::replace(file.begin(), file.end(), '.', '/');
    file += ".christine";
    for (const auto& d : paths.dirs)
        if (fs::exists(fs::path(d) / file)) return (fs::path(d) / file).string();
    const std::string short_name = mod.substr(mod.rfind('.') == std::string::npos ? 0 : mod.rfind('.') + 1) + ".christine";
    for (const auto& d : paths.dirs) {
        if (!fs::is_directory(d)) continue;
        std::vector<std::string> found;
        for (const auto& e : fs::recursive_directory_iterator(d))
            if (e.is_regular_file() && e.path().filename() == short_name) found.push_back(e.path().string());
        std::sort(found.begin(), found.end());
        if (!found.empty()) return found.front();
    }
    return std::nullopt;
}

std::string read_file(const std::string& p) {
    std::ifstream in(p, std::ios::binary);
    std::stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

Env collect_local_names(const Module& m, Env env, const std::string& prefix = "local") {
    for (const auto& d : m.decls) {
        if (d.k == Decl::K::Value) env.name_to_mod.put(d.name, prefix);
        else if (d.k == Decl::K::Data) {
            env.name_to_mod.put(d.name, prefix);
            if (!options().original_desugaring)
                for (const char* suffix : {"_ind", "_rect"}) env.name_to_mod.put(d.name + suffix, prefix);
            for (const auto& c : d.constructors) env.name_to_mod.put(c.name, prefix);
        } else if (d.k == Decl::K::InductiveDecl && d.inductive) {
            env.name_to_mod.put(d.inductive->name, prefix);
            if (!options().original_desugaring)
                for (const char* suffix : {"_ind", "_rect"}) env.name_to_mod.put(d.inductive->name + suffix, prefix);
            for (const auto& c : d.inductive->constrs) env.name_to_mod.put(c.name, prefix);
        }
    }
    return env;
}

/// The names a module defines (its values, its types, their constructors and eliminators)
std::vector<std::string> defined_names(const Module& m) {
    std::vector<std::string> out;
    for (const auto& d : m.decls) {
        if (d.k == Decl::K::Value) out.push_back(d.name);
        else if (d.k == Decl::K::Data) {
            out.push_back(d.name);
            for (const char* suffix : {"_ind", "_rect"}) out.push_back(d.name + suffix);
            for (const auto& c : d.constructors) out.push_back(c.name);
        } else if (d.k == Decl::K::InductiveDecl && d.inductive) {
            out.push_back(d.inductive->name);
            for (const char* suffix : {"_ind", "_rect"}) out.push_back(d.inductive->name + suffix);
            for (const auto& c : d.inductive->constrs) out.push_back(c.name);
        }
    }
    return out;
}

/// A name is defined once: a module may not define a name twice, nor one that the prelude or a
/// module it imports defines (Matita and Coq let a later definition hide an earlier one, and then
/// what a name means depends on what was loaded before; here it is an error).  The error, if any.
std::optional<std::string> redefinition(const Module& m, const Env& env, const std::string& module) {
    if (options().original_desugaring) return std::nullopt;  // (the original's behaviour, for the golden tests)
    std::set<std::string> seen;
    for (const auto& n : defined_names(m)) {
        if (!seen.insert(n).second) return "{:redefinition, \"" + n + "\", \"" + module + "\", \"defined twice in " + module + "\"}";
        if (const auto* where = env.name_to_mod.get(n))
            return "{:redefinition, \"" + n + "\", \"" + module + "\", \"already defined in " + (*where == "local" ? std::string("this module") : *where) + "\"}";
    }
    return std::nullopt;
}

/// populate_local_env: the error (tactic_error), or the environment
std::variant<Env, std::string> populate_local_env(const Module& m, Env acc, std::string& out, const std::optional<std::string>& prefix = std::nullopt) {
    auto full = [&](const std::string& n) { return prefix ? *prefix + "." + n : n; };
    for (const auto& d : m.decls) {
        switch (d.k) {
            case Decl::K::Value: {
                const std::string n_full = full(d.name);
                info(acc, out, "⚙ Defining " + n_full);
                if (d.tactics) {
                    auto s = solve_with_tactics(n_full, d.type, *d.tactics, acc, out);
                    if (!s.ok) return "{:tactic_error, \"" + n_full + "\", " + s.error + "}";
                    acc.global_ctx.put(n_full, d.type);
                    acc.defs.put(n_full, s.term);
                } else if (d.expr) {
                    if (!options().original_desugaring && is(d.expr, Node::K::Fixpoint))
                        if (auto g = guarded(acc, d.expr)) return "{:not_guarded, \"" + n_full + "\", \"" + *g + "\"}";
                    T ty = infer(acc, d.expr);
                    if (!options().original_desugaring && d.type) {
                        // (a result inferred as Any -- a match, say --: the type as declared, as Coq records it)
                        T r = ty;
                        while (is(r, Node::K::Pi)) r = r->b;
                        T rd = d.type;
                        while (is(rd, Node::K::Pi)) rd = rd->b;
                        if (is(r, Node::K::Var) && r->name == "Any" && !(is(rd, Node::K::Var) && rd->name == "Any")) ty = d.type;
                    }
                    acc.defs.put(n_full, d.expr);
                    if (written_type(d.type)) {
                        // (with the corrected desugaring, the type as declared, as Coq records it:
                        // Christine's inference is not trusted for it -- the kernel checks the body)
                        if (!options().original_desugaring) ty = d.type;
                    } else {
                        acc.untyped.put(n_full, true);
                    }
                    acc.global_ctx.put(n_full, ty);
                } else {
                    acc.ctx = acc.ctx.push(n_full, d.type);
                    acc.global_ctx.put(n_full, d.type);
                }
                acc.last_decl = n_full;
                break;
            }
            case Decl::K::InductiveDecl: {
                const std::string n_full = full(d.inductive->name);
                info(acc, out, "⚙ Defining Inductive " + n_full);
                auto named = std::make_shared<Inductive>(*d.inductive);
                named->name = n_full;
                const IndP ind = named;
                if (!options().original_desugaring)
                    if (auto p = positivity(ind)) return "{:not_positive, \"" + n_full + "\", \"" + *p + "\"}";
                const T ind_ty = infer(acc, inductive(ind));
                acc.env.put(n_full, ind);
                for (const auto& c : ind->constrs) {
                    const T term = make_constr_term(c.index, ind, c.type, {});
                    acc.defs.put(ind->name + "." + c.name, term);
                    acc.defs.put(c.name, term);
                    acc.global_ctx.put(ind->name + "." + c.name, c.type);
                    acc.global_ctx.put(c.name, c.type);
                }
                acc.global_ctx.put(n_full, ind_ty);
                if (!options().original_desugaring) {
                    // its elimination principles (not in the original): I_ind, I_rect
                    const auto [term, ty] = elimination(ind, d.inductive->name);
                    for (const char* suffix : {"_ind", "_rect"}) {
                        acc.defs.put(n_full + suffix, term);
                        acc.global_ctx.put(n_full + suffix, ty);
                    }
                }
                acc.last_decl = n_full;
                break;
            }
            case Decl::K::Command: {
                if (d.command == "check_kw") {
                    T ty;
                    std::string crash;
                    try {
                        ty = infer(acc, d.expr);
                    } catch (const Crash& e) {
                        crash = e.what();
                    }
                    print(out, "⊢ Check: " + to_string(d.expr));
                    if (ty) print_result(out, ty, nullptr);
                    else print(out, "TYPE: {:error, {:typechecker_crash, \"" + crash + "\"}}");
                } else if (d.command == "eval_kw") {
                    T ty, res;
                    std::string crash;
                    try {
                        ty = infer(acc, d.expr);
                    } catch (const Crash&) {
                        ty = nullptr;
                    }
                    try {
                        res = normalize(acc, d.expr);
                    } catch (const Crash& e) {
                        crash = e.what();
                    }
                    print(out, "⊢ Eval: " + to_string(d.expr));
                    print_result(out, ty, res, crash);
                } else if (d.command == "print_kw" && is(d.expr, Node::K::Var)) {
                    const std::string& name = d.expr->name;
                    std::optional<std::pair<std::string, T>> found;
                    for (const auto& [n, ty] : acc.global_ctx.map())
                        if (names_match(n, name)) {
                            found = std::make_pair(n, ty);
                            break;
                        }
                    if (!found)
                        if (const auto* c = acc.ctx.find_if([&](const std::string& n, const T&) { return names_match(n, name); }))
                            found = std::make_pair(c->name, c->type);
                    if (found) {
                        const T* term = acc.defs.get(found->first);
                        print_declaration(out, found->first, found->second, term ? *term : nullptr);
                    } else {
                        print(out, "Error: " + name + " is not defined");
                    }
                }
                break;
            }
            case Decl::K::Proof: {
                if (!acc.last_decl) break;
                const std::string n = *acc.last_decl;
                const auto* c = acc.ctx.find(n);
                if (!c) break;
                auto s = solve_with_tactics(n, c->type, d.proof, acc, out);
                if (!s.ok) return "{:tactic_error, \"" + n + "\", " + s.error + "}";
                acc.defs.put(n, s.term);
                break;
            }
            default: break;
        }
    }
    return acc;
}

std::variant<Env, std::string> load_module_to_env(const std::string& mod, const Env& env, const Loaded& loaded, const Paths& paths, std::string& out);

std::variant<Env, std::string> resolve_imports(const Module& m, const Env& env, const Loaded& loaded0, const Paths& paths, std::string& out) {
    if (loaded0.contains(m.name)) return env;
    Loaded loaded = loaded0;
    loaded.insert(m.name);
    Env acc = env;
    // the implicit prelude
    if (!(m.name == "Coq" || loaded.contains("Coq"))) {
        auto r = load_module_to_env("Coq", acc, loaded, paths, out);
        if (auto* e = std::get_if<Env>(&r)) {
            acc = *e;
            if (options().original_desugaring) loaded.insert("Coq");
        } else if (std::get<std::string>(r) != ":module_not_found") {
            return std::get<std::string>(r);
        }
    }
    std::set<std::string> merged;
    for (const auto& d : m.decls) {
        if (d.k != Decl::K::Import) continue;
        if (!merged.insert(d.name).second) continue;
        auto r = load_module_to_env(d.name, acc, loaded, paths, out);
        if (auto* e = std::get_if<std::string>(&r)) return "{:failed_to_import, \"" + d.name + "\", " + *e + "}";
        acc = std::get<Env>(r);
        if (options().original_desugaring) loaded.insert(d.name);
    }
    return acc;
}

/// env with the definitions of a module's environment added: every name keeps one meaning -- a
/// short name two modules define is a clash, an error
std::variant<Env, std::string> merge(Env acc, const Env& add, const std::string& mod) {
    for (const auto& [n, m] : add.name_to_mod.map()) {
        if (const auto* had = acc.name_to_mod.get(n)) {
            if (*had != m)
                return "{:name_clash, \"" + n + "\", \"" + (*had == "local" ? std::string("this module") : *had) + "\", \"" + m +
                       "\", \"importing " + mod + "\"}";
            continue;
        }
        acc.name_to_mod.put(n, m);
    }
    for (const auto& [n, v] : add.defs.map())
        if (!acc.defs.get(n)) acc.defs.put(n, v);
    for (const auto& [n, v] : add.global_ctx.map())
        if (!acc.global_ctx.get(n)) acc.global_ctx.put(n, v);
    for (const auto& [n, v] : add.untyped.map())
        if (!acc.untyped.get(n)) acc.untyped.put(n, v);
    for (const auto& [n, v] : add.env.map())
        if (!acc.env.get(n)) acc.env.put(n, v);
    auto items = add.ctx.items();
    for (auto it = items.rbegin(); it != items.rend(); ++it)
        if (!acc.ctx.find(it->first)) acc.ctx = acc.ctx.push(it->first, it->second);
    return acc;
}

/// the modules loaded, each in an environment of its own (the prelude and its own imports): its
/// names mean the same whoever imports it (by path, with the source it was read from)
struct Cached {
    std::string source;
    Env env;
};
std::map<std::string, Cached>& module_cache() {
    thread_local std::map<std::string, Cached> c;
    return c;
}

std::variant<Env, std::string> load_module_to_env(const std::string& mod, const Env& env, const Loaded& loaded, const Paths& paths, std::string& out) {
    if (loaded.contains(mod)) {
        if (options().original_desugaring || mod == "Coq") return env;
        return std::string("{:import_cycle, \"" + mod + "\"}");
    }
    auto path = find_module_path(mod, paths);
    if (!path) return std::string(":module_not_found");
    const std::string source = read_file(*path);
    Loaded inner = loaded;
    inner.insert(mod);
    try {
        if (!options().original_desugaring) {
            // the module alone, then joined to env
            const std::string key = *path + "|" + mod;
            if (auto it = module_cache().find(key); it != module_cache().end() && it->second.source == source) return merge(env, it->second.env, mod);
            auto lexed = lex(source);
            if (auto* e = std::get_if<std::string>(&lexed)) return "{:error, {:error, \"" + *e + "\"}}";
            auto p = parse_module(layout(std::get<std::vector<Token>>(lexed)));
            if (!p.ok) return "{:error, {:error, " + p.error + "}}";
            Env own;
            own.deadline = env.deadline;
            own.verbose = env.verbose;
            auto r = resolve_imports(p.module, own, loaded, paths, out);  // (it adds the module to the ancestors)
            if (auto* e = std::get_if<std::string>(&r)) return "{:error, {:error, " + *e + "}}";
            if (auto err = redefinition(p.module, std::get<Env>(r), mod)) return "{:error, " + *err + "}";
            const Env with_locals = collect_local_names(p.module, std::get<Env>(r), mod);
            const Module desugared = desugar(p.module, with_locals);
            auto done = populate_local_env(desugared, with_locals, out, mod);
            if (auto* e = std::get_if<std::string>(&done)) return *e;
            Env result = std::get<Env>(done);
            // checked as a module compiled alone is (christine/christine.hpp: check_module)
            if (auto err = check_module(desugared, result)) return "{:type_error, " + *err + "}";
            result.deadline.reset();
            result.last_decl.reset();
            module_cache()[key] = Cached{source, result};
            return merge(env, result, mod);
        }
        auto lexed = lex(source);
        if (auto* e = std::get_if<std::string>(&lexed)) return "{:error, {:error, \"" + *e + "\"}}";
        auto p = parse_module(layout(std::get<std::vector<Token>>(lexed)));
        if (!p.ok) return "{:error, {:error, " + p.error + "}}";
        auto r = resolve_imports(p.module, env, inner, paths, out);
        if (auto* e = std::get_if<std::string>(&r)) return "{:error, {:error, " + *e + "}}";
        const Env with_locals = collect_local_names(p.module, std::get<Env>(r), mod);
        return populate_local_env(desugar(p.module, with_locals), with_locals, out, mod);
    } catch (const Crash& e) {
        return std::string("{:compiler_crash, ") + e.what() + "}";
    }
}

}  // namespace

Paths Paths::standard() {
    Paths p;
    if (const char* e = std::getenv("CHRISTINE_PATH")) {
        std::string s = e;
        std::size_t from = 0;
        while (true) {
            const auto c = s.find(':', from);
            const std::string d = s.substr(from, c == std::string::npos ? std::string::npos : c - from);
            if (!d.empty()) p.dirs.push_back(d);
            if (c == std::string::npos) break;
            from = c + 1;
        }
    }
    // the corrected library first (a name is defined once: christine/corrected replaces the
    // original's modules that redefine the prelude's names), then the original's
    if (!options().original_desugaring) {
        p.dirs.push_back(std::string(CHRISTINE_DIR) + "/corrected/lib");
        p.dirs.push_back(std::string(CHRISTINE_DIR) + "/corrected/test");
    }
    p.dirs.push_back(std::string(CHRISTINE_DIR) + "/lib");
    p.dirs.push_back(std::string(CHRISTINE_DIR) + "/test");
    return p;
}

std::optional<std::string> load_module(const std::string& name, Env& env, std::vector<std::string>& loaded, const Paths& paths, std::string& out) {
    const Loaded l(loaded.begin(), loaded.end());
    auto r = load_module_to_env(name, env, l, paths, out);
    if (auto* e = std::get_if<std::string>(&r)) return *e;
    env = std::get<Env>(r);
    if (std::find(loaded.begin(), loaded.end(), name) == loaded.end()) loaded.push_back(name);
    return std::nullopt;
}

Compiled compile_module(const std::string& source, std::string& out, const Paths& paths, bool verbose, std::chrono::milliseconds timeout) {
    Compiled c;
    auto lexed = lex(source);
    if (auto* e = std::get_if<std::string>(&lexed)) {
        c.error = "{:error, \"" + *e + "\"}";
        return c;
    }
    auto p = parse_module(layout(std::get<std::vector<Token>>(lexed)));
    if (!p.ok) {
        c.error = "{:error, " + p.error + "}";
        return c;
    }
    Env env;
    env.deadline = std::chrono::steady_clock::now() + timeout;
    env.verbose = verbose;
    auto r = resolve_imports(p.module, env, {}, paths, out);
    if (auto* e = std::get_if<std::string>(&r)) {
        c.error = *e;
        return c;
    }
    if (auto err = redefinition(p.module, std::get<Env>(r), p.module.name.empty() ? "this module" : p.module.name)) {
        c.error = *err;
        return c;
    }
    env = collect_local_names(p.module, std::get<Env>(r));
    const Module desugared = desugar(p.module, env);
    Env start = env;
    start.ctx = start.ctx.push("String", universe(0)).push("Number", universe(0));
    auto f = populate_local_env(desugared, start, out);
    if (auto* e = std::get_if<std::string>(&f)) {
        c.error = *e;
        return c;
    }
    c.env = std::get<Env>(f);
    if (auto err = check_module(desugared, c.env)) {
        c.error = "{:type_error, " + *err + "}";
        return c;
    }
    if (!options().original_desugaring && options().kernel) {
        // the kernel decides (Christine's checker above is the front end)
        const KernelReport k = kernel_check(c.env, desugared);
        if (!k.refused.empty()) {
            c.error = "{:kernel_refused, \"" + k.refused.front().first + "\", \"" + k.refused.front().second + "\"}";
            return c;
        }
        c.kernel_checked = k.checked;
        c.kernel_unchecked = k.untranslated;
        for (const auto& [n, why] : k.untranslated) out += "⚠ Not checked by the kernel: " + n + " (" + why + ")\n";
    }
    c.ok = true;
    c.env.deadline.reset();  // (the time limit is the compilation's, not its users')
    c.module = desugared.name;
    c.desugared = desugared;
    return c;
}

// ================================================================ the REPL

Repl::Repl(const Paths& paths, bool load_all) : paths_(paths) {
    if (!load_all) return;
    // every module of the library and of the tests, in order
    for (const auto& d : paths_.dirs) {
        if (!fs::is_directory(d)) continue;
        std::vector<fs::path> files;
        for (const auto& e : fs::recursive_directory_iterator(d))
            if (e.is_regular_file() && e.path().extension() == ".christine") files.push_back(e.path());
        std::sort(files.begin(), files.end());
        for (const auto& f : files) {
            fs::path rel = fs::relative(f, d);
            rel.replace_extension();
            std::string mod;
            for (const auto& part : rel) mod += (mod.empty() ? "" : ".") + part.string();
            std::string printed;  // (what loading prints, as the original does)
            std::variant<Env, std::string> r;
            try {
                r = load_module_to_env(mod, env_, {}, paths_, printed);
            } catch (const Crash& e) {
                r = std::string(e.what());
            }
            loaded_ += printed;
            if (auto* e = std::get_if<Env>(&r)) {
                env_ = *e;
                loaded_ += "Loaded: " + mod + "\n";
            }
        }
    }
}

std::string Repl::banner() const {
    return "🧊 Christine Theorem Prover version 0.3.11 [Coq 6.3 Syntax]\n"
           "Copyright (c) 2016-2026 Groupoid Infinity\n"
           "https://groupoid.github.io/christine/\n\n" +
           loaded_;
}

std::string Repl::prompt() const { return proof_ ? "Proof> " : "Christine> "; }

bool Repl::line(const std::string& raw, std::string& out) {
    if (raw == ":q") return false;
    if (raw.empty()) return true;
    const std::string input = trim(raw);
    auto starts = [&](const char* p) { return input.rfind(p, 0) == 0; };
    try {
        if (starts("Theorem") || starts("Lemma") || starts("Corollary")) {
            auto lexed = lex(input);
            if (auto* e = std::get_if<std::string>(&lexed)) {
                print(out, "Error: {:error, \"" + *e + "\"}");
                proof_.reset();
                return true;
            }
            auto p = parse_declaration(layout(std::get<std::vector<Token>>(lexed)));
            if (!p.ok || p.decls.empty() || p.decls[0].k != Decl::K::Value) {
                print(out, "Error: " + (p.ok ? std::string("no theorem") : "{:error, " + p.error + "}"));
                proof_.reset();
                return true;
            }
            const std::string name = p.decls[0].name;
            print(out, "Proof started for " + name);
            const T target = desugar_expression(p.decls[0].type, env_);
            env_.global_ctx.put(name, target);
            proof_ = start_proof(name, target, env_);
            return true;
        }
        static const std::regex print_re(R"(^Print\s+\S+\.?$)");
        if (std::regex_match(input, print_re)) {
            std::string name = trim(input.substr(5));
            while (!name.empty() && name.back() == '.') name.pop_back();
            if (proof_ && proof_->name == name) {
                print_declaration(out, name, proof_->target, proof_->proof_term);
                return true;
            }
            if (const auto* c = env_.ctx.find(name)) {
                const T* d = env_.defs.get(name);
                print_declaration(out, name, c->type, d ? *d : nullptr);
                return true;
            }
            const std::string* mod = env_.name_to_mod.get(name);
            const std::string prefix = !mod || *mod == "local" ? "" : *mod + ".";
            const std::string full = name.find('.') != std::string::npos ? name : prefix + name;
            const T* ty = env_.global_ctx.get(full);
            if (!ty) ty = env_.global_ctx.get(name);
            if (ty) {
                const T* d = env_.defs.get(full);
                if (!d) d = env_.defs.get(name);
                print_declaration(out, full, *ty, d ? *d : nullptr);
                return true;
            }
            const IndP* i = env_.env.get(full);
            if (!i) i = env_.env.get(name);
            if (i) print(out, to_string(**i));
            else print(out, name + " is not defined");
            return true;
        }
        if (proof_) {
            if (input == "Qed.") {
                if (proof_->goals.empty()) {
                    print(out, "Proof complete!");
                    if (proof_->proof_term) {
                        env_.defs.put(proof_->name, proof_->proof_term);
                        env_.global_ctx.put(proof_->name, proof_->target);
                    }
                    proof_.reset();
                } else {
                    print(out, "Error: Proof not finished. Remaining goals: " + std::to_string(proof_->goals.size()));
                }
                return true;
            }
            auto r = apply_tactic(*proof_, input);
            if (!r.ok) {
                print(out, "Error: " + r.error);
                return true;
            }
            proof_ = r.ps;
            if (proof_->goals.empty()) print(out, "All goals solved!");
            else print(out, std::to_string(proof_->goals.size()) + " goals remaining.");
            return true;
        }
        // (an extension) :trace e -- the head reduction of e, step by step (christine/semantics.hpp)
        std::string expr_src = input;
        const bool tracing = starts(":trace ");
        if (tracing) expr_src = trim(input.substr(7));
        // an expression: its type and its normal form
        auto lexed = lex(expr_src);
        if (auto* e = std::get_if<std::string>(&lexed)) {
            print(out, "Error: {:error, \"" + *e + "\"}");
            return true;
        }
        auto p = parse_expression(layout(std::get<std::vector<Token>>(lexed)));
        if (!p.ok) {
            print(out, "Error: {:error, " + p.error + "}");
            return true;
        }
        const T d = desugar_expression(p.expr, env_);
        if (tracing) {
            HeadReduction h(env_);
            const auto tr = h.trace(d, 10000);
            print(out, "   " + to_string(d));
            for (const auto& [label, t] : tr) print(out, "⟶ " + label + "\n   " + to_string(t));
            print(out, "STEPS: " + std::to_string(tr.size()));
            return true;
        }
        const T type = infer(env_, d);
        const T result = normalize(env_, d);
        print_result(out, type, result);
    } catch (const Crash& e) {
        print(out, std::string("Error: ") + e.what());
    }
    return true;
}


// =========================================================================== the proof assistant

namespace {

bool blank(char c) { return c == ' ' || c == '\n' || c == '\t' || c == '\r'; }

std::string first_word(const std::string& t, std::size_t from = 0) {
    std::size_t i = from;
    while (i < t.size() && blank(t[i])) ++i;
    std::size_t j = i;
    while (j < t.size() && (std::isalnum(static_cast<unsigned char>(t[j])) || t[j] == '_' || t[j] == '.' || t[j] == '\'')) ++j;
    return t.substr(i, j - i);
}

/// the text without its comments (to classify a sentence by its first word)
std::string uncommented(const std::string& t) {
    std::string out;
    for (std::size_t i = 0; i < t.size();) {
        if (t.compare(i, 2, "(*") == 0) {
            int depth = 0;
            do {
                if (t.compare(i, 2, "(*") == 0) { ++depth; i += 2; }
                else if (t.compare(i, 2, "*)") == 0) { --depth; i += 2; }
                else ++i;
            } while (depth > 0 && i < t.size());
            out += ' ';
            continue;
        }
        if (t.compare(i, 2, "--") == 0) {
            while (i < t.size() && t[i] != '\n') ++i;
            continue;
        }
        out += t[i++];
    }
    return out;
}

const std::set<std::string>& theorem_words() {
    static const std::set<std::string> w{"Theorem", "Lemma", "Corollary", "Example", "Remark", "Fact", "Proposition", "Goal"};
    return w;
}

}  // namespace

std::vector<Sentence> sentences(const std::string& s) {
    std::vector<Sentence> out;
    const std::size_t n = s.size();
    std::size_t start = std::string::npos;
    for (std::size_t i = 0; i < n;) {
        if (s.compare(i, 2, "(*") == 0) {  // a comment: part of the sentence it is in, or of none
            int depth = 0;
            do {
                if (s.compare(i, 2, "(*") == 0) { ++depth; i += 2; }
                else if (s.compare(i, 2, "*)") == 0) { --depth; i += 2; }
                else ++i;
            } while (depth > 0 && i < n);
            continue;
        }
        if (s.compare(i, 2, "--") == 0) {
            while (i < n && s[i] != '\n') ++i;
            continue;
        }
        const char c = s[i];
        if (c == '"') {
            if (start == std::string::npos) start = i;
            for (++i; i < n && s[i] != '"'; ++i)
                if (s[i] == '\\') ++i;
            ++i;
            continue;
        }
        if (!blank(c) && start == std::string::npos) start = i;
        if (c == '.') {
            if (i + 1 < n && s[i + 1] == '.') {
                i += 2;
                continue;
            }
            if (i + 1 == n || blank(s[i + 1])) {
                if (start != std::string::npos && start < i) out.push_back(Sentence{Sentence::K::decl, start, i + 1, trim(s.substr(start, i - start))});
                start = std::string::npos;
            }
        }
        ++i;
    }
    // what each is: by its first word, and whether a proof is open
    bool in_proof = false, pending = false;
    for (auto& x : out) {
        const std::string t = uncommented(x.text);
        const std::string w = first_word(t);
        if (w == "Proof" && trim(t) == "Proof") {
            x.k = Sentence::K::proof;
            in_proof = true;
            pending = false;
        } else if (w == "Qed" || w == "Defined") {
            x.k = Sentence::K::qed;
            in_proof = pending = false;
        } else if (w == "Admitted" || w == "Abort") {
            x.k = Sentence::K::admitted;
            in_proof = pending = false;
        } else if (in_proof || pending) {
            x.k = Sentence::K::tactic;
            in_proof = true;
            pending = false;
        } else if (w == "Module") {
            x.k = Sentence::K::module;
        } else if (w == "End") {
            x.k = Sentence::K::end;
        } else if (w == "Import" || w == "Require") {
            x.k = Sentence::K::import;
        } else if (theorem_words().contains(w) ||
                   ((w == "Definition" || w == "Fixpoint") && t.find(":=") == std::string::npos)) {
            x.k = Sentence::K::theorem;
            pending = true;
        } else {
            x.k = Sentence::K::decl;
        }
    }
    return out;
}

namespace {

/// (λx. b) a, everywhere: the hypotheses as the tactics leave them, readable
T beta(const T& t) {
    if (!t) return t;
    switch (t->k) {
        case Node::K::App: {
            const T f = beta(t->a), x = beta(t->b);
            if (f && f->k == Node::K::Lam) return beta(subst(f->name, x, f->b));
            return f == t->a && x == t->b ? t : app(f, x);
        }
        case Node::K::Pi: {
            const T a = beta(t->a), b = beta(t->b);
            return a == t->a && b == t->b ? t : pi(t->name, a, b);
        }
        default: return t;
    }
}

GoalView goal_view(const Ctx& c, const T& g) {
    GoalView v;
    auto items = c.items();  // the newest first: a name bound twice is shown once, where first bound
    std::reverse(items.begin(), items.end());
    std::map<std::string, std::size_t> at;
    for (const auto& [n, ty] : items) {
        const std::string t = pretty(beta(ty));
        if (auto it = at.find(n); it != at.end()) v.hyps[it->second].second = t;
        else {
            at.emplace(n, v.hyps.size());
            v.hyps.emplace_back(n, t);
        }
    }
    v.conclusion = pretty(beta(g));
    return v;
}

/// the environment after the prelude (Coq), cached: every execution starts from it
struct Prelude {
    Env env;
    std::string error;
};
const Prelude& prelude(const Paths& paths) {
    static std::map<std::string, Prelude> cache;
    std::string key;
    for (const auto& d : paths.dirs) key += d + ":";
    auto it = cache.find(key);
    if (it != cache.end()) return it->second;
    Prelude p;
    std::string out;
    Module m;
    m.name = "Script";
    Env env;
    env.deadline = std::chrono::steady_clock::now() + std::chrono::seconds(30);
    auto r = resolve_imports(m, env, {}, paths, out);
    if (auto* e = std::get_if<std::string>(&r)) p.error = *e;
    else p.env = std::get<Env>(r);
    p.env.deadline.reset();
    return cache.emplace(key, std::move(p)).first->second;
}

}  // namespace

ScriptState execute(const std::string& script, std::size_t upto, const Paths& paths) {
    ScriptState st;
    st.sentences = sentences(script);
    upto = std::min(upto, st.sentences.size());
    const Prelude& pre = prelude(paths);
    Env env = pre.env;
    env.ctx = env.ctx.push("String", universe(0)).push("Number", universe(0));
    Loaded loaded{"Coq", "Script"};
    std::optional<ProofState> ps;
    std::string theorem;
    T target;
    std::size_t theorem_entry = 0;
    auto entry = [&](std::string name, std::string kind, const T& type, std::string body, std::string status, std::size_t at) {
        st.browser.push_back(BrowserEntry{std::move(name), std::move(kind), type ? pretty(type) : "", std::move(body), std::move(status), "", at, ""});
    };
    // a declaration of the script: parsed alone, its names local, desugared and defined in env
    auto declare = [&](const std::string& text, std::string& out, std::size_t at) -> std::optional<std::string> {
        auto lexed = lex(text + ".");
        if (auto* e = std::get_if<std::string>(&lexed)) return *e;
        auto p = parse_declaration(layout(std::get<std::vector<Token>>(lexed)));
        if (!p.ok) return p.error;
        Module m;
        m.name = "Script";
        m.decls = p.decls;
        if (auto err = redefinition(m, env, "the script")) return *err;
        const Env with = collect_local_names(m, env);
        const Module d = desugar(m, with);
        if (auto err = check_module(d, with)) return *err;
        auto r = populate_local_env(d, with, out);
        if (auto* e = std::get_if<std::string>(&r)) return *e;
        env = std::get<Env>(r);
        for (const auto& x : d.decls) {
            if (x.k == Decl::K::Value) {
                const T* ty = env.global_ctx.get(x.name);
                const bool fix = x.is_fixpoint || (x.expr && x.expr->k == Node::K::Fixpoint);
                entry(x.name, x.expr ? (fix ? "fixpoint" : "definition") : "axiom", ty ? *ty : x.type, text, x.expr ? "defined" : "admitted", at);
            } else if (x.k == Decl::K::InductiveDecl && x.inductive) {
                const T* ty = env.global_ctx.get(x.inductive->name);
                entry(x.inductive->name, "inductive", ty ? *ty : nullptr, text, "defined", at);
                for (const auto& c : x.inductive->constrs) entry(c.name, "constructor", c.type, "", "defined", at);
                for (const char* suffix : {"_ind", "_rect"})
                    if (const T* e = env.global_ctx.get(x.inductive->name + suffix)) entry(x.inductive->name + suffix, "eliminator", *e, "", "defined", at);
            }
        }
        return std::nullopt;
    };
    if (!pre.error.empty()) {
        st.error_at = 0;
        st.error = "the prelude does not load: " + pre.error;
        return st;
    }
    for (std::size_t i = 0; i < upto; ++i) {
        const Sentence& se = st.sentences[i];
        std::string out;
        std::optional<std::string> err;
        env.deadline = std::chrono::steady_clock::now() + std::chrono::seconds(10);
        try {
            switch (se.k) {
                case Sentence::K::module:
                case Sentence::K::end: break;
                case Sentence::K::import: {
                    const std::string name = first_word(uncommented(se.text), uncommented(se.text).find(' ') + 1);
                    auto r = load_module_to_env(name, env, loaded, paths, out);
                    if (auto* e = std::get_if<std::string>(&r)) err = "cannot import " + name + ": " + *e;
                    else {
                        env = std::get<Env>(r);
                        loaded.insert(name);
                    }
                    break;
                }
                case Sentence::K::theorem: {
                    if (!theorem.empty()) {
                        err = "the proof of " + theorem + " is not finished (Qed or Admitted first)";
                        break;
                    }
                    auto lexed = lex(se.text + ".");
                    if (auto* e = std::get_if<std::string>(&lexed)) {
                        err = *e;
                        break;
                    }
                    auto p = parse_declaration(layout(std::get<std::vector<Token>>(lexed)));
                    if (!p.ok || p.decls.empty() || p.decls[0].k != Decl::K::Value) {
                        err = p.ok ? std::string("not a statement") : p.error;
                        break;
                    }
                    const std::string name = p.decls[0].name;
                    if (!options().original_desugaring)
                        if (const auto* where = env.name_to_mod.get(name)) {
                            err = name + " is already defined" + (*where == "local" ? std::string() : " in " + *where) + ": a name is defined once";
                            break;
                        }
                    target = desugar_expression(p.decls[0].type, env);
                    const T sort = infer(env, target);
                    if (sort && sort->k == Node::K::Error) {
                        err = "the statement does not type: " + to_string(sort);
                        break;
                    }
                    theorem = name;
                    ps = start_proof(name, target, env);
                    theorem_entry = st.browser.size();
                    entry(name, "theorem", target, se.text, "open", i);
                    break;
                }
                case Sentence::K::proof:
                    if (theorem.empty()) err = "no statement to prove";
                    break;
                case Sentence::K::tactic: {
                    if (theorem.empty() || !ps) {
                        err = "no statement to prove";
                        break;
                    }
                    if (ps->goals.empty()) {
                        err = "no goal left: Qed.";
                        break;
                    }
                    auto r = apply_to_all_goals(*ps, uncommented(se.text));
                    if (!r.ok) err = "the tactic does not apply: " + r.error;
                    else ps = r.ps;
                    break;
                }
                case Sentence::K::qed: {
                    if (theorem.empty() || !ps) {
                        err = "no proof to close";
                        break;
                    }
                    if (!ps->goals.empty()) {
                        err = std::to_string(ps->goals.size()) + " goal" + (ps->goals.size() > 1 ? "s" : "") + " left: the proof is not finished";
                        break;
                    }
                    env.global_ctx.put(theorem, target);
                    if (ps->proof_term) env.defs.put(theorem, ps->proof_term);
                    env.name_to_mod.put(theorem, "local");
                    st.browser[theorem_entry].status = "proved";
                    if (ps->proof_term) {
                        st.browser[theorem_entry].body = to_string(ps->proof_term);
                        st.browser[theorem_entry].program = while_of_proof(theorem, target, ps->proof_term);
                    }
                    out = theorem + " is proved";
                    theorem.clear();
                    ps.reset();
                    break;
                }
                case Sentence::K::admitted:
                    if (theorem.empty()) {
                        err = "no proof to give up";
                        break;
                    }
                    env.global_ctx.put(theorem, target);
                    env.ctx = env.ctx.push(theorem, target);
                    env.name_to_mod.put(theorem, "local");
                    st.browser[theorem_entry].status = "admitted";
                    out = theorem + " is admitted (an axiom)";
                    theorem.clear();
                    ps.reset();
                    break;
                case Sentence::K::decl:
                    if (!theorem.empty()) {
                        err = "the proof of " + theorem + " is not finished (Qed or Admitted first)";
                        break;
                    }
                    err = declare(se.text, out, i);
                    break;
            }
        } catch (const Crash& e) {
            err = e.what();
        } catch (const std::exception& e) {
            err = e.what();
        }
        if (err) {
            st.error_at = i;
            st.error = *err + (out.empty() ? "" : "\n" + out);
            break;
        }
        st.output.push_back(out);
        st.executed = i + 1;
    }
    env.deadline.reset();
    st.proving = theorem;
    if (ps) {
        for (const auto& [c, g] : ps->goals) st.goals.push_back(goal_view(c, g));
        // the proof so far: each open goal a hole
        try {
            std::vector<T> holes;
            for (std::size_t k = 0; k < ps->goals.size(); ++k) holes.push_back(var("?" + std::to_string(k + 1)));
            const T partial = ps->goals.empty() ? ps->proof_term : ps->reconstructor(holes);
            st.program = while_of_proof(theorem, target, partial);
        } catch (const std::exception&) {
        }
    }
    for (const auto& [name, ty] : pre.env.global_ctx.map()) {
        const std::string* mod = pre.env.name_to_mod.get(name);
        const IndP* ind = pre.env.env.get(name);
        std::string kind = ind ? "inductive" : name.size() > 4 && (name.ends_with("_ind") || name.ends_with("_rect")) ? "eliminator" : "definition";
        st.imported.push_back(BrowserEntry{name, kind, pretty(ty), "", "defined", mod ? *mod : "Coq", 0, ""});
    }
    return st;
}

void with_big_stack(const std::function<void()>& f, std::size_t bytes) {
    std::exception_ptr ep;
#if defined(__unix__) || defined(__APPLE__)
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, bytes);
    struct Arg {
        const std::function<void()>* f;
        std::exception_ptr* ep;
    } arg{&f, &ep};
    pthread_t th;
    auto run = [](void* p) -> void* {
        auto* a = static_cast<Arg*>(p);
        try {
            (*a->f)();
        } catch (...) {
            *a->ep = std::current_exception();
        }
        return nullptr;
    };
    if (pthread_create(&th, &attr, run, &arg) == 0) {
        pthread_join(th, nullptr);
    } else {
        f();
    }
    pthread_attr_destroy(&attr);
#else
    (void)bytes;
    f();
#endif
    if (ep) std::rethrow_exception(ep);
}

}  // namespace christine
