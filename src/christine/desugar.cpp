// formallogic -- Christine: desugaring (lib/christine/desugar.ex): binders into lambdas and
// products, match into eliminators (recursive calls into induction hypotheses), numerals into
// Succ/Zero, infix operators into their functions, inductive declarations into inductives.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include <algorithm>
#include <functional>

#include "christine/christine.hpp"

namespace christine {

Options& options() {
    static Options o;
    return o;
}

namespace {

std::pair<T, std::vector<T>> flatten_app(const T& e) {
    std::vector<T> args;
    T f = e;
    while (is(f, Node::K::App)) {
        args.insert(args.begin(), f->b);
        f = f->a;
    }
    return {f, args};
}
T build_app(T f, const std::vector<T>& args) {
    for (const auto& a : args) f = app(f, a);
    return f;
}

T replace_recursion(const T& e, const std::optional<std::string>& func_name, const std::string& k, const std::string& ih) {
    auto [f, args] = flatten_app(e);
    if (func_name && is_var(f, *func_name)) {
        for (std::size_t i = 0; i < args.size(); ++i) {
            const T& a = args[i];
            if (is_var(a, k)) {
                std::vector<T> before(args.begin(), args.begin() + static_cast<long>(i)), after(args.begin() + static_cast<long>(i) + 1, args.end());
                T r = build_app(var(ih), before);
                for (auto& x : after) x = replace_recursion(x, func_name, k, ih);
                return build_app(r, after);
            }
            if (is(a, Node::K::App) && is_var(a->a, k)) {
                std::vector<T> before(args.begin(), args.begin() + static_cast<long>(i)), after(args.begin() + static_cast<long>(i) + 1, args.end());
                T r = app(build_app(var(ih), before), a->b);
                for (auto& x : after) x = replace_recursion(x, func_name, k, ih);
                return build_app(r, after);
            }
        }
        for (auto& x : args) x = replace_recursion(x, func_name, k, ih);
        return build_app(f, args);
    }
    if (is(e, Node::K::App)) return app(replace_recursion(e->a, func_name, k, ih), replace_recursion(e->b, func_name, k, ih));
    if (is(e, Node::K::Lam)) return lam(e->name, replace_recursion(e->a, func_name, k, ih), replace_recursion(e->b, func_name, k, ih));
    if (is(e, Node::K::Case)) {
        std::vector<std::pair<T, T>> bs;
        for (const auto& [p, b] : e->branches) bs.emplace_back(p, replace_recursion(b, func_name, k, ih));
        return case_(replace_recursion(e->a, func_name, k, ih), bs);
    }
    return e;
}


// ---------------------------------------------------------------- pattern matching, as Coq does

/// The surface variables free in e
bool mentions(const T& e, const std::string& x) {
    if (!e) return false;
    switch (e->k) {
        case Node::K::Var: return e->name == x;
        case Node::K::Lambda: {
            for (const auto& [n, ty] : e->decls) {
                if (mentions(ty, x)) return true;
                if (n == x) return false;
            }
            return mentions(e->b, x);
        }
        case Node::K::Pi:
        case Node::K::Lam: return mentions(e->a, x) || (e->name != x && mentions(e->b, x));
        case Node::K::Let: {
            for (const auto& [n, d] : e->decls) {
                if (mentions(d, x)) return true;
                if (n == x) return false;
            }
            return mentions(e->b, x);
        }
        case Node::K::Case: {
            if (mentions(e->a, x)) return true;
            for (const auto& [p, b] : e->branches) {
                std::vector<std::string> bound;
                std::function<void(const T&)> collect = [&](const T& q) {
                    if (is(q, Node::K::Var)) bound.push_back(q->name);
                    else if (is(q, Node::K::BinderCons)) {
                        if (q->args.empty()) bound.push_back(q->name);
                        for (const auto& a : q->args) collect(a);
                    }
                };
                collect(p);
                if (std::find(bound.begin(), bound.end(), x) == bound.end() && mentions(b, x)) return true;
            }
            return false;
        }
        default:
            if (mentions(e->a, x) || mentions(e->b, x)) return true;
            for (const auto& a : e->args)
                if (mentions(a, x)) return true;
            return false;
    }
}

/// e[x := r] on surface terms (r: a variable or a closed scrutinee: no capture to fear)
T surface_subst(const T& e, const std::string& x, const T& r) {
    if (!e) return e;
    switch (e->k) {
        case Node::K::Var: return e->name == x ? r : e;
        case Node::K::App: return app(surface_subst(e->a, x, r), surface_subst(e->b, x, r));
        case Node::K::Lambda: {
            std::vector<std::pair<std::string, T>> ds;
            bool shadow = false;
            for (const auto& [n, ty] : e->decls) {
                ds.emplace_back(n, shadow ? ty : surface_subst(ty, x, r));
                if (n == x) shadow = true;
            }
            return lambda(ds, shadow ? e->b : surface_subst(e->b, x, r));
        }
        case Node::K::Pi: return pi(e->name, surface_subst(e->a, x, r), e->name == x ? e->b : surface_subst(e->b, x, r));
        case Node::K::Lam: return lam(e->name, surface_subst(e->a, x, r), e->name == x ? e->b : surface_subst(e->b, x, r));
        case Node::K::Let: {
            std::vector<std::pair<std::string, T>> ds;
            bool shadow = false;
            for (const auto& [n, d] : e->decls) {
                ds.emplace_back(n, shadow ? d : surface_subst(d, x, r));
                if (n == x) shadow = true;
            }
            return let(ds, shadow ? e->b : surface_subst(e->b, x, r));
        }
        case Node::K::Case: {
            std::vector<std::pair<T, T>> bs;
            for (const auto& [p, b] : e->branches) bs.emplace_back(p, mentions(case_(var("_"), {{p, var(x)}}), x) ? surface_subst(b, x, r) : b);
            return case_(surface_subst(e->a, x, r), bs);
        }
        default: return e;
    }
}

struct CtorRef {
    IndP ind;
    const Constructor* c = nullptr;
    std::size_t arity = 0;  ///< the arguments of a pattern (the parameters left out)
};

std::optional<CtorRef> find_ctor(const Env& env, const std::string& name0) {
    const std::string name = name0 == "::" ? "cons" : name0;
    for (const auto& [n, d] : env.env.map())
        for (const auto& c : d->constrs)
            if (c.name == name) {
                std::size_t pis = 0;
                for (T t = c.type; is(t, Node::K::Pi); t = t->b) ++pis;
                return CtorRef{d, &c, pis >= d->params.size() ? pis - d->params.size() : 0};
            }
    return std::nullopt;
}

/// A numeral pattern is Succ (… Zero)
T pattern_of(const T& p) {
    if (is(p, Node::K::Number)) {
        T q = binder_cons("Zero", {});
        for (long long i = 0; i < p->value; ++i) q = binder_cons("Succ", {q});
        return q;
    }
    if (is(p, Node::K::BinderCons)) {
        std::vector<T> as;
        for (const auto& a : p->args) as.push_back(pattern_of(a));
        return binder_cons(p->name, as);
    }
    return p;
}

int fresh_counter = 0;
std::string fresh(const std::string& base) { return base + "'" + std::to_string(++fresh_counter); }

struct Row {
    std::vector<std::pair<std::string, T>> tests;  ///< variable ↦ pattern
    T body;
};

/// A variable pattern: a name that is no constructor (or "_")
std::optional<std::string> variable_pattern(const Env& env, const T& p) {
    // (a bare name is a variable, unless it names a constructor: Succ Zero)
    if ((is(p, Node::K::Var) || (is(p, Node::K::BinderCons) && p->args.empty())) && !find_ctor(env, p->name)) return p->name;
    return std::nullopt;
}

/// The rows as nested flat matches: each constructor once, with variables for its arguments
T compile_rows(const Env& env, std::vector<Row> rows) {
    if (rows.empty()) return var("missing_branch");
    // the variable patterns bind the variable tested
    for (auto& r : rows) {
        std::vector<std::pair<std::string, T>> kept;
        for (const auto& [x, p] : r.tests) {
            if (auto v = variable_pattern(env, p)) {
                if (*v != "_" && *v != x) r.body = surface_subst(r.body, *v, var(x));
            } else {
                kept.emplace_back(x, p);
            }
        }
        r.tests = kept;
    }
    if (rows.front().tests.empty()) return rows.front().body;
    const auto [x, p0] = rows.front().tests.front();
    const auto ref = find_ctor(env, p0->name);
    if (!ref) throw Crash("not a constructor in a pattern: " + p0->name);
    std::vector<std::pair<T, T>> branches;
    for (const auto& c : ref->ind->constrs) {
        std::size_t arity = 0;
        for (T t = c.type; is(t, Node::K::Pi); t = t->b) ++arity;
        arity = arity >= ref->ind->params.size() ? arity - ref->ind->params.size() : 0;
        // the names of its arguments: those of the first row naming it with variables, or fresh
        std::vector<std::string> names(arity);
        for (const auto& r : rows) {
            auto it = std::find_if(r.tests.begin(), r.tests.end(), [&](const auto& t) { return t.first == x; });
            if (it == r.tests.end()) continue;
            const T& q = it->second;
            const std::string qn = q->name == "::" ? "cons" : q->name;
            if (qn != c.name) continue;
            for (std::size_t i = 0; i < arity && i < q->args.size(); ++i)
                if (names[i].empty())
                    if (auto v = variable_pattern(env, q->args[i]); v && *v != "_") names[i] = *v;
            break;
        }
        for (auto& n : names)
            if (n.empty()) n = fresh("x");
        std::vector<Row> sub;
        for (const auto& r : rows) {
            auto it = std::find_if(r.tests.begin(), r.tests.end(), [&](const auto& t) { return t.first == x; });
            if (it == r.tests.end()) {
                sub.push_back(r);
                continue;
            }
            const T q = it->second;
            const std::string qn = q->name == "::" ? "cons" : q->name;
            if (qn != c.name) continue;
            Row nr;
            nr.body = r.body;
            for (const auto& t : r.tests)
                if (t.first != x) nr.tests.push_back(t);
            for (std::size_t i = 0; i < arity && i < q->args.size(); ++i) nr.tests.emplace_back(names[i], q->args[i]);
            sub.push_back(nr);
        }
        std::vector<T> vars;
        for (const auto& n : names) vars.push_back(var(n));
        branches.emplace_back(binder_cons(c.name, vars), sub.empty() ? var("missing_branch_" + c.name) : compile_rows(env, sub));
    }
    return case_(var(x), branches);
}

/// A match as nested flat matches (each constructor once, variables for its arguments)
T flatten_case(const Env& env, const T& e) {
    const bool on_var = is(e->a, Node::K::Var);
    const std::string s = on_var ? e->a->name : fresh("s");
    std::vector<Row> rows;
    for (const auto& [p, b] : e->branches) rows.push_back(Row{{{s, pattern_of(p)}}, b});
    // no constructor anywhere (match e with x => b): the body
    bool any = false;
    for (const auto& r : rows)
        if (!variable_pattern(env, r.tests.front().second)) any = true;
    if (!any && e->branches.empty()) return e;
    T out = compile_rows(env, rows);
    return on_var ? out : surface_subst(out, s, e->a);
}

T nat_to_succ(long long n) {
    T t = var("Zero");
    for (long long i = 0; i < n; ++i) t = app(var("Succ"), t);
    return t;
}

}  // namespace

T desugar_expression(const T& expr, const Env& env, const std::optional<std::string>& func_name) {
    if (!expr) return expr;
    switch (expr->k) {
        case Node::K::Lambda: {
            T acc = desugar_expression(expr->b, env, func_name);
            for (auto it = expr->decls.rbegin(); it != expr->decls.rend(); ++it) acc = lam(it->first, desugar_expression(it->second, env), acc);
            return acc;
        }
        case Node::K::Case: {
            if (!options().original_desugaring) {
                const T flat = flatten_case(env, expr);
                if (!is(flat, Node::K::Case)) return desugar_expression(flat, env, func_name);
                if (flat != expr) {
                    // its scrutinee and branches as the original takes them: flat, one per constructor
                    const T target = desugar_expression(flat->a, env, func_name);
                    const auto ref = flat->branches.empty() ? std::nullopt : find_ctor(env, flat->branches.front().first->name);
                    if (!ref) return desugar_expression(var("missing_branch"), env, func_name);
                    std::vector<T> cases;
                    for (const auto& [p, b] : flat->branches) {
                        const auto r = find_ctor(env, p->name);
                        // which arguments are recursive (as the eliminator sees them: apply_args)
                        std::vector<bool> rec;
                        {
                            T t = r ? r->c->type : nullptr;
                            for (std::size_t i = 0; r && i < r->ind->params.size() && is(t, Node::K::Pi); ++i) t = t->b;
                            for (; is(t, Node::K::Pi); t = t->b) {
                                T h = t->a;
                                while (is(h, Node::K::App)) h = h->a;
                                rec.push_back((is(h, Node::K::Var) && names_match(h->name, r->ind->name)) ||
                                              (is(h, Node::K::Inductive) && names_match(h->ind->name, r->ind->name)));
                            }
                        }
                        T acc = desugar_expression(b, env, func_name);
                        for (std::size_t i = p->args.size(); i-- > 0;) {
                            const std::string k = p->args[i]->name;
                            // a recursive argument is followed by its induction hypothesis, unused: the
                            // recursive calls stay calls of the fixpoint
                            if (i < rec.size() && rec[i]) acc = lam("ih_" + k, var("Any"), acc);
                            acc = lam(k, var("Any"), acc);
                        }
                        cases.push_back(acc);
                    }
                    return ind_elim(ref->ind, lam("_", inductive(ref->ind), var("Any")), cases, target);
                }
            }
            IndP ind;
            if (expr->branches.empty()) {
                auto e = std::make_shared<Inductive>();
                e->name = "Empty";
                ind = e;
            } else {
                const T& first = expr->branches.front().first;
                if (is(first, Node::K::BinderCons)) {
                    const std::string& cname = first->name;
                    for (const auto& [n, d] : env.env.map()) {
                        for (const auto& c : d->constrs)
                            if (c.name == cname || (cname == "::" && c.name == "cons")) {
                                ind = d;
                                break;
                            }
                        if (ind) break;
                    }
                }
            }
            if (!ind) {
                auto u = std::make_shared<Inductive>();
                u->name = "Unknown";
                ind = u;
            }
            const T target = desugar_expression(expr->a, env, func_name);
            std::vector<T> cases;
            for (const auto& c : ind->constrs) {
                const std::pair<T, T>* branch = nullptr;
                for (const auto& br : expr->branches) {
                    const T& p = br.first;
                    if (!is(p, Node::K::BinderCons)) continue;
                    if (p->name == c.name || (p->name == "::" && c.name == "cons") || (p->name == "Nil" && c.name == "nil") ||
                        (p->name == "nil" && c.name == "Nil") || (p->name == "Cons" && c.name == "cons")) {
                        branch = &br;
                        break;
                    }
                }
                if (!branch) {
                    cases.push_back(var("missing_branch_" + c.name));
                    continue;
                }
                const T& pat = branch->first;
                if (!pat->args.empty()) {
                    T acc = desugar_expression(branch->second, env, func_name);
                    for (auto it = pat->args.rbegin(); it != pat->args.rend(); ++it) {
                        if (!is(*it, Node::K::Var) && !is(*it, Node::K::BinderCons))
                            throw Crash("no function clause matching in desugar (a pattern argument " + to_string(*it) + ")");
                        const std::string k = (*it)->name;
                        const std::string ih = "ih_" + k;
                        acc = lam(k, var("Any"), lam(ih, var("Any"), options().original_desugaring ? replace_recursion(acc, func_name, k, ih) : acc));
                    }
                    cases.push_back(acc);
                } else {
                    cases.push_back(desugar_expression(branch->second, env, func_name));
                }
            }
            return ind_elim(ind, lam("_", inductive(ind), var("Any")), cases, target);
        }
        case Node::K::Number: return nat_to_succ(expr->value);
        case Node::K::Pi: return pi(expr->name, desugar_expression(expr->a, env, func_name), desugar_expression(expr->b, env, func_name));
        case Node::K::App: {
            static const std::map<std::string, std::string> ops = {{"::", "cons"}, {"+", "plus"}, {"-", "minus"}, {"*", "mult"}, {"/", "div"},
                                                                   {"<=", "le"},  {"<", "lt"},   {">=", "ge"},   {">", "gt"},    {"=", "eq"},
                                                                   {"/\\", "and"}, {"\\/", "or"}, {"<->", "iff"}, {":", ":"}};
            if (is(expr->a, Node::K::App) && is(expr->a->a, Node::K::Var) && ops.contains(expr->a->a->name)) {
                const std::string& op = expr->a->a->name;
                const T l = desugar_expression(expr->a->b, env, func_name), r = desugar_expression(expr->b, env, func_name);
                if (op == "::") return app(app(app(var("cons"), var("Any")), l), r);
                if (op == "=") return app(app(app(var("eq"), var("Any")), l), r);
                return app(app(var(ops.at(op)), l), r);
            }
            return app(desugar_expression(expr->a, env, func_name), desugar_expression(expr->b, env, func_name));
        }
        case Node::K::Let: {
            std::vector<std::pair<std::string, T>> ds;
            for (const auto& [n, e] : expr->decls) ds.emplace_back(n, desugar_expression(e, env, n));
            return let(ds, desugar_expression(expr->b, env, func_name));
        }
        default: return expr;
    }
}

Decl desugar_decl(const Decl& d, const Env& env) {
    fresh_counter = 0;  // (the names of the pattern variables, per declaration)
    switch (d.k) {
        case Decl::K::Command: {
            Decl o = d;
            o.expr = desugar_expression(d.expr, env);
            return o;
        }
        case Decl::K::Value: {
            Decl o;
            o.k = Decl::K::Value;
            o.name = d.name;
            if (d.expr) {
                T body = desugar_expression(d.expr, env, d.name);
                for (auto it = d.binders.rbegin(); it != d.binders.rend(); ++it) body = lam(it->first, desugar_expression(it->second, env), body);
                T full = d.type ? desugar_expression(d.type, env) : var("Any");
                for (auto it = d.binders.rbegin(); it != d.binders.rend(); ++it) full = pi(it->first, desugar_expression(it->second, env), full);
                // (a recursive Definition is a fixpoint too, unless desugaring as the original)
                const bool recursive = !options().original_desugaring && mentions(d.expr, d.name);
                o.expr = d.is_fixpoint || recursive ? fixpoint(d.name, full, body) : body;
                o.type = full;
            } else {
                T full = desugar_expression(d.type, env);
                for (auto it = d.binders.rbegin(); it != d.binders.rend(); ++it) full = pi(it->first, desugar_expression(it->second, env), full);
                o.type = full;
            }
            return o;
        }
        case Decl::K::Data: {
            auto ind = std::make_shared<Inductive>();
            ind->name = d.name;
            ind->params = d.binders;
            if (d.type) ind->arity = desugar_expression(d.type, env);
            T def_res = var(d.name);
            for (const auto& [pn, pt] : d.binders) def_res = app(def_res, var(pn));
            int idx = 1;
            for (const auto& c : d.constructors) {
                T res = c.type ? desugar_expression(c.type, env) : def_res;
                // (the arguments keep their names: a later one's type may name an earlier one, Sup (x : A) (f : B x -> W A B);
                // the original drops them)
                for (auto it = c.params.rbegin(); it != c.params.rend(); ++it)
                    res = pi(options().original_desugaring || it->first.empty() ? "_" : it->first, desugar_expression(it->second, env), res);
                for (auto it = d.binders.rbegin(); it != d.binders.rend(); ++it) res = pi(it->first, desugar_expression(it->second, env), res);
                std::vector<std::string> names;
                for (const auto& [pn, pt] : c.params) names.push_back(pn);
                ind->constrs.push_back(Constructor{idx++, c.name, res, names});
            }
            Decl o;
            o.k = Decl::K::InductiveDecl;
            o.name = d.name;
            o.inductive = ind;
            return o;
        }
        default: return d;
    }
}

Module desugar(const Module& m, const Env& env) {
    std::vector<Decl> ds;
    for (const auto& d : m.decls) ds.push_back(d.k == Decl::K::Data ? desugar_decl(d, env) : d);
    Env with_types = env;
    for (const auto& d : ds)
        if (d.k == Decl::K::InductiveDecl) with_types.env.put(d.inductive->name, d.inductive);
    Module out{m.name, {}};
    for (const auto& d : ds) out.decls.push_back(d.k == Decl::K::InductiveDecl ? d : desugar_decl(d, with_types));
    return out;
}

}  // namespace christine
