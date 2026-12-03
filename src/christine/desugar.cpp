// formallogic -- Christine: desugaring (lib/christine/desugar.ex): binders into lambdas and
// products, match into eliminators (recursive calls into induction hypotheses), numerals into
// Succ/Zero, infix operators into their functions, inductive declarations into inductives.
// GNU GPL v3 or later (see COPYING); the original under the DHARMA License.
#include "christine/christine.hpp"

namespace christine {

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
                        acc = lam(k, var("Any"), lam(ih, var("Any"), replace_recursion(acc, func_name, k, ih)));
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
                o.expr = d.is_fixpoint ? fixpoint(d.name, full, body) : body;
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
            T def_res = var(d.name);
            for (const auto& [pn, pt] : d.binders) def_res = app(def_res, var(pn));
            int idx = 1;
            for (const auto& c : d.constructors) {
                T res = c.type ? desugar_expression(c.type, env) : def_res;
                for (auto it = c.params.rbegin(); it != c.params.rend(); ++it) res = pi("_", desugar_expression(it->second, env), res);
                for (auto it = d.binders.rbegin(); it != d.binders.rend(); ++it) res = pi(it->first, desugar_expression(it->second, env), res);
                ind->constrs.push_back(Constructor{idx++, c.name, res});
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
