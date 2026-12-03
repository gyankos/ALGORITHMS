// formallogic -- finite-control mobile ambients with Multi-CCS: syntax and normal form.
// GNU GPL v3 or later (see COPYING).
#include "ambient/process.hpp"

#include <algorithm>
#include <functional>
#include <regex>
#include <stdexcept>

#include "mdf/print.hpp"

namespace amb {

// --------------------------------------------------------------------------- actions

Origin& current_origin() {
    thread_local Origin o;
    return o;
}
static Action located(Action a) {
    a.line = current_origin().line;
    a.origin = current_origin().where;
    return a;
}

Action tau() { return located({}); }
Action send(std::string chan, std::vector<Expr> args) {
    Action a;
    a.kind = Action::Kind::send;
    a.name = std::move(chan);
    a.args = std::move(args);
    return located(a);
}
Action recv(std::string chan, std::vector<nat> params) {
    Action a;
    a.kind = Action::Kind::recv;
    a.name = std::move(chan);
    a.params = std::move(params);
    return located(a);
}
static Action cap(Action::Kind k, std::string n) {
    Action a;
    a.kind = k;
    a.name = std::move(n);
    return located(a);
}
Action in(std::string n) { return cap(Action::Kind::in, std::move(n)); }
Action out(std::string n) { return cap(Action::Kind::out, std::move(n)); }
Action open(std::string n) { return cap(Action::Kind::open, std::move(n)); }
Action effect(Effect e) {
    Action a;
    a.kind = Action::Kind::effect;
    a.effect = std::move(e);
    return located(a);
}
Action guard(BExpr b) { return effect(Effect::guard(std::move(b))); }
Action assign(nat x, Expr v) { return effect(Effect::assign(x, std::move(v))); }
Action input(nat x, InputMode m) { return effect(Effect::input(x, m)); }
Action event(std::string name) { return effect(Effect::event_(std::move(name))); }

// --------------------------------------------------------------------------- printing

namespace {

std::string rename_vars(const std::string& src, const Naming& names) {
    if (!names) return src;
    static const std::regex var(R"(\bx(\d+)\b)");
    std::string out;
    auto it = std::sregex_iterator(src.begin(), src.end(), var);
    std::size_t last = 0;
    for (; it != std::sregex_iterator(); ++it) {
        out += src.substr(last, static_cast<std::size_t>(it->position()) - last);
        out += names(static_cast<nat>(std::stoull((*it)[1].str())));
        last = static_cast<std::size_t>(it->position() + it->length());
    }
    return out + src.substr(last);
}

std::string reg(nat x, const Naming& names) { return names ? names(x) : "x" + std::to_string(x); }

}  // namespace

std::string show(const Expr& e, const Naming& names) { return rename_vars(mdf::to_source(e), names); }
std::string show(const BExpr& b, const Naming& names) { return rename_vars(mdf::to_source(b), names); }

std::string show(const Effect& e, const Naming& names) {
    switch (e.kind) {
        case Effect::Kind::guard: return "[" + show(*e.cond, names) + "]";
        case Effect::Kind::assign: return reg(e.reg, names) + ":=" + show(*e.value, names);
        case Effect::Kind::input:
            switch (e.mode) {
                case InputMode::any: return "read " + reg(e.reg, names);
                case InputMode::local_fresh: return "read " + reg(e.reg, names) + "•";
                case InputMode::global_fresh: return "read " + reg(e.reg, names) + "⊛";
            }
            break;
        case Effect::Kind::event: return "@" + e.event;
    }
    return "?";
}

std::string show(const Action& a, const Naming& names) {
    switch (a.kind) {
        case Action::Kind::tau: return "τ";
        case Action::Kind::send: {
            std::string s = a.name + "!";
            if (!a.args.empty()) {
                s += "(";
                for (std::size_t i = 0; i < a.args.size(); ++i) s += (i ? "," : "") + show(a.args[i], names);
                s += ")";
            }
            return s;
        }
        case Action::Kind::recv: {
            std::string s = a.name + "?";
            if (!a.params.empty()) {
                s += "(";
                for (std::size_t i = 0; i < a.params.size(); ++i) s += (i ? "," : "") + reg(a.params[i], names);
                s += ")";
            }
            return s;
        }
        case Action::Kind::in: return "in " + a.name;
        case Action::Kind::out: return "out " + a.name;
        case Action::Kind::open: return "open " + a.name;
        case Action::Kind::effect: return show(*a.effect, names);
    }
    return "?";
}

std::string show(const P& p, const Naming& names) {
    switch (p->kind()) {
        case Proc::Kind::nil: return "0";
        case Proc::Kind::prefix: {
            std::string a = show(p->action(), names);
            if (p->strong()) a = "⌊" + a + "⌋";
            if (p->body()->kind() == Proc::Kind::nil) return a;
            return a + "." + show(p->body(), names);
        }
        case Proc::Kind::amb: {
            const P& b = p->body();
            return p->name() + "[" + (b->kind() == Proc::Kind::nil ? "" : show(b, names)) + "]";
        }
        case Proc::Kind::par:
        case Proc::Kind::sum: {
            const char* sep = p->kind() == Proc::Kind::par ? " | " : " + ";
            std::string s = "(";
            for (std::size_t i = 0; i < p->kids().size(); ++i) s += (i ? sep : "") + show(p->kids()[i], names);
            return s + ")";
        }
        case Proc::Kind::res: return "(ν" + p->name() + ")" + show(p->body(), names);
        case Proc::Kind::constant: return p->name();
    }
    return "?";
}

// --------------------------------------------------------------------------- construction

P Proc::make(Kind k, Action a, bool strong, std::string name, std::vector<P> kids) {
    auto p = std::make_shared<Proc>();
    p->kind_ = k;
    p->act_ = std::move(a);
    p->strong_ = strong;
    p->name_ = std::move(name);
    p->kids_ = std::move(kids);
    p->key_ = show(P(p));
    p->hash_ = std::hash<std::string>{}(p->key_);
    return p;
}

P nil() {
    static const P z = Proc::make(Proc::Kind::nil, {}, false, {}, {});
    return z;
}

P pre(Action a, P cont) {
    if (!cont) throw std::invalid_argument("ambient: null continuation");
    return Proc::make(Proc::Kind::prefix, std::move(a), false, {}, {std::move(cont)});
}

P strong(Action a, P cont) {
    if (a.capability()) throw std::invalid_argument("ambient: capabilities cannot be strong prefixes");
    return Proc::make(Proc::Kind::prefix, std::move(a), true, {}, {std::move(cont)});
}

P ambient(std::string n, P body) { return Proc::make(Proc::Kind::amb, {}, false, std::move(n), {std::move(body)}); }

static P flat(Proc::Kind k, std::vector<P> ps, bool sort) {
    std::vector<P> kids;
    for (auto& q : ps) {
        if (!q || q->kind() == Proc::Kind::nil) continue;
        if (q->kind() == k) kids.insert(kids.end(), q->kids().begin(), q->kids().end());
        else kids.push_back(std::move(q));
    }
    if (sort) std::stable_sort(kids.begin(), kids.end(), [](const P& a, const P& b) { return a->key() < b->key(); });
    if (kids.empty()) return nil();
    if (kids.size() == 1) return kids[0];
    return Proc::make(k, {}, false, {}, std::move(kids));
}

P par(std::vector<P> ps) { return flat(Proc::Kind::par, std::move(ps), false); }
P sum(std::vector<P> ps) { return flat(Proc::Kind::sum, std::move(ps), false); }
P res(std::string a, P body) { return Proc::make(Proc::Kind::res, {}, false, std::move(a), {std::move(body)}); }
P constant(std::string k) { return Proc::make(Proc::Kind::constant, {}, false, std::move(k), {}); }

P seq(std::vector<Action> as, P cont) {
    for (auto it = as.rbegin(); it != as.rend(); ++it) cont = pre(*it, std::move(cont));
    return cont;
}

// --------------------------------------------------------------------------- names

namespace {

void action_names(const Action& a, std::set<std::string>& out) {
    if (a.kind != Action::Kind::tau && a.kind != Action::Kind::effect) out.insert(a.name);
}

void free_names_rec(const P& p, const Defs& defs, std::set<std::string>& out, std::set<std::string>& seen_consts) {
    switch (p->kind()) {
        case Proc::Kind::nil: return;
        case Proc::Kind::prefix:
            action_names(p->action(), out);
            free_names_rec(p->body(), defs, out, seen_consts);
            return;
        case Proc::Kind::amb:
            out.insert(p->name());
            free_names_rec(p->body(), defs, out, seen_consts);
            return;
        case Proc::Kind::par:
        case Proc::Kind::sum:
            for (const P& k : p->kids()) free_names_rec(k, defs, out, seen_consts);
            return;
        case Proc::Kind::res: {
            std::set<std::string> inner;
            free_names_rec(p->body(), defs, inner, seen_consts);
            inner.erase(p->name());
            out.insert(inner.begin(), inner.end());
            return;
        }
        case Proc::Kind::constant: {
            if (!seen_consts.insert(p->name()).second) return;
            auto it = defs.find(p->name());
            if (it != defs.end()) free_names_rec(it->second, defs, out, seen_consts);
            return;
        }
    }
}

/// Free names of the constants occurring in p (not under a rebinding of `a`).
bool constant_uses(const P& p, const std::string& a, const Defs& defs) {
    switch (p->kind()) {
        case Proc::Kind::nil: return false;
        case Proc::Kind::prefix:
        case Proc::Kind::amb: return constant_uses(p->body(), a, defs);
        case Proc::Kind::par:
        case Proc::Kind::sum:
            return std::any_of(p->kids().begin(), p->kids().end(), [&](const P& k) { return constant_uses(k, a, defs); });
        case Proc::Kind::res: return p->name() != a && constant_uses(p->body(), a, defs);
        case Proc::Kind::constant: return free_names(p, defs).contains(a);
    }
    return false;
}

P rename(const P& p, const std::string& from, const std::string& to) {
    switch (p->kind()) {
        case Proc::Kind::nil:
        case Proc::Kind::constant: return p;
        case Proc::Kind::prefix: {
            Action a = p->action();
            if (a.kind != Action::Kind::tau && a.kind != Action::Kind::effect && a.name == from) a.name = to;
            P b = rename(p->body(), from, to);
            return p->strong() ? strong(std::move(a), std::move(b)) : pre(std::move(a), std::move(b));
        }
        case Proc::Kind::amb: return ambient(p->name() == from ? to : p->name(), rename(p->body(), from, to));
        case Proc::Kind::par:
        case Proc::Kind::sum: {
            std::vector<P> ks;
            for (const P& k : p->kids()) ks.push_back(rename(k, from, to));
            return Proc::make(p->kind(), {}, false, {}, std::move(ks));
        }
        case Proc::Kind::res:
            if (p->name() == from) return p;  // rebound
            return res(p->name(), rename(p->body(), from, to));
    }
    return p;
}

std::string fresh_variant(const std::string& a, const std::set<std::string>& taken) {
    for (std::size_t k = 1;; ++k) {
        std::string c = a + "#" + std::to_string(k);
        if (!taken.contains(c)) return c;
    }
}

std::vector<P> active_rec(const P& p, const Defs& defs, std::vector<std::string>& nus, std::set<std::string>& taken,
                          std::vector<std::string>& unfolding) {
    switch (p->kind()) {
        case Proc::Kind::nil: return {};
        case Proc::Kind::prefix: return {p};
        case Proc::Kind::sum: {
            std::vector<P> branches;
            for (const P& k : p->kids()) {
                const std::size_t before = nus.size();
                for (P& e : active_rec(k, defs, nus, taken, unfolding)) {
                    if (e->kind() == Proc::Kind::prefix) branches.push_back(e);
                    else if (e->kind() == Proc::Kind::sum) branches.insert(branches.end(), e->kids().begin(), e->kids().end());
                    else throw std::invalid_argument("ambient: a branch of a choice must be guarded: " + show(k));
                }
                if (nus.size() != before) throw std::invalid_argument("ambient: restriction in a branch of a choice: " + show(k));
            }
            std::stable_sort(branches.begin(), branches.end(), [](const P& a, const P& b) { return a->key() < b->key(); });
            if (branches.empty()) return {};
            if (branches.size() == 1) return {branches[0]};
            return {Proc::make(Proc::Kind::sum, {}, false, {}, std::move(branches))};
        }
        case Proc::Kind::amb: {
            std::vector<P> body = active_rec(p->body(), defs, nus, taken, unfolding);
            std::stable_sort(body.begin(), body.end(), [](const P& a, const P& b) { return a->key() < b->key(); });
            return {ambient(p->name(), flat(Proc::Kind::par, std::move(body), false))};
        }
        case Proc::Kind::par: {
            std::vector<P> out;
            for (const P& k : p->kids())
                for (P& e : active_rec(k, defs, nus, taken, unfolding)) out.push_back(std::move(e));
            return out;
        }
        case Proc::Kind::res: {
            std::string a = p->name();
            P body = p->body();
            if (taken.contains(a)) {
                if (constant_uses(body, a, defs))
                    throw std::invalid_argument("ambient: restriction (ν" + a + ") would capture a free name of a constant;"
                                                " rename the binder");
                const std::string b = fresh_variant(a, taken);
                body = rename(body, a, b);
                a = b;
            }
            taken.insert(a);
            nus.push_back(a);
            return active_rec(body, defs, nus, taken, unfolding);
        }
        case Proc::Kind::constant: {
            if (std::find(unfolding.begin(), unfolding.end(), p->name()) != unfolding.end())
                throw std::invalid_argument("ambient: unguarded recursion through " + p->name());
            auto it = defs.find(p->name());
            if (it == defs.end()) throw std::invalid_argument("ambient: unknown constant " + p->name());
            unfolding.push_back(p->name());
            auto out = active_rec(it->second, defs, nus, taken, unfolding);
            unfolding.pop_back();
            return out;
        }
    }
    return {};
}

}  // namespace

std::set<std::string> free_names(const P& p, const Defs& defs) {
    std::set<std::string> out, seen;
    free_names_rec(p, defs, out, seen);
    return out;
}

std::vector<P> active_elements(const P& p, const Defs& defs, std::vector<std::string>& nus,
                               std::set<std::string>& taken) {
    std::vector<std::string> unfolding;
    return active_rec(p, defs, nus, taken, unfolding);
}

Term normalize(const std::vector<std::string>& nus, const std::vector<P>& level, const Defs& defs) {
    std::set<std::string> taken(nus.begin(), nus.end());
    for (const P& e : level) {
        auto f = free_names(e, defs);
        taken.insert(f.begin(), f.end());
    }
    Term t;
    t.nus = nus;
    for (const P& e : level)
        for (P& x : active_elements(e, defs, t.nus, taken)) t.level.push_back(std::move(x));
    std::stable_sort(t.level.begin(), t.level.end(), [](const P& a, const P& b) { return a->key() < b->key(); });
    // drop unused restrictions
    std::set<std::string> used;
    for (const P& e : t.level) {
        auto f = free_names(e, defs);
        used.insert(f.begin(), f.end());
    }
    std::vector<std::string> keep;
    for (const auto& a : t.nus)
        if (used.contains(a)) keep.push_back(a);
    std::sort(keep.begin(), keep.end());
    keep.erase(std::unique(keep.begin(), keep.end()), keep.end());
    t.nus = std::move(keep);
    t.key = show(t);
    return t;
}

Term normalize(const P& p, const Defs& defs) { return normalize({}, {p}, defs); }

P to_process(const Term& t) {
    P body = flat(Proc::Kind::par, t.level, false);
    for (auto it = t.nus.rbegin(); it != t.nus.rend(); ++it) body = res(*it, body);
    return body;
}

std::string show(const Term& t, const Naming& names) {
    if (t.level.empty() && t.nus.empty() && !t.key.empty() && t.key != "0") return t.key;  // e.g. an aborted computation
    std::string s;
    if (!t.nus.empty()) {
        s = "(ν";
        for (std::size_t i = 0; i < t.nus.size(); ++i) s += (i ? "," : "") + t.nus[i];
        s += ")";
    }
    if (t.level.empty()) return s + "0";
    if (t.level.size() == 1) return s + show(t.level[0], names);
    s += "(";
    for (std::size_t i = 0; i < t.level.size(); ++i) s += (i ? " | " : "") + show(t.level[i], names);
    return s + ")";
}

// --------------------------------------------------------------------------- finite control

namespace {

void collect_constants(const P& p, std::set<std::string>& out) {
    if (p->kind() == Proc::Kind::constant) out.insert(p->name());
    for (const P& k : p->kids()) collect_constants(k, out);
}

void collect_opens(const P& p, std::set<std::string>& out) {
    if (p->kind() == Proc::Kind::prefix && p->action().kind == Action::Kind::open) out.insert(p->action().name);
    for (const P& k : p->kids()) collect_opens(k, out);
}

struct Ctx {
    bool guarded = false;
    bool under_par = false;
    std::string in_ambient;  ///< the innermost non-transient ambient, if any
};

void check_body(const P& p, const std::string& owner, const std::set<std::string>& scc, const FiniteControl& fc,
                Ctx c, std::vector<std::string>& problems) {
    switch (p->kind()) {
        case Proc::Kind::nil: return;
        case Proc::Kind::prefix: c.guarded = true; check_body(p->body(), owner, scc, fc, c, problems); return;
        case Proc::Kind::amb:
            if (!fc.transient.contains(p->name())) c.in_ambient = p->name();
            check_body(p->body(), owner, scc, fc, c, problems);
            return;
        case Proc::Kind::par: {
            std::size_t live = 0;
            for (const P& k : p->kids()) live += k->kind() != Proc::Kind::nil;
            if (live > 1) c.under_par = true;
            for (const P& k : p->kids()) check_body(k, owner, scc, fc, c, problems);
            return;
        }
        case Proc::Kind::sum:
            for (const P& k : p->kids()) check_body(k, owner, scc, fc, c, problems);
            return;
        case Proc::Kind::res: check_body(p->body(), owner, scc, fc, c, problems); return;
        case Proc::Kind::constant:
            if (!scc.contains(p->name())) return;
            if (!c.guarded) problems.push_back(owner + ": unguarded recursive call " + p->name());
            if (c.under_par) problems.push_back(owner + ": recursive call " + p->name() + " under a parallel composition");
            if (!c.in_ambient.empty())
                problems.push_back(owner + ": recursive call " + p->name() + " inside the non-transient ambient " +
                                   c.in_ambient + "[…] (no open " + c.in_ambient + ")");
            return;
    }
}

std::size_t bound(const P& p, const Defs& defs, std::vector<std::string>& stack) {
    switch (p->kind()) {
        case Proc::Kind::nil: return 0;
        case Proc::Kind::prefix:
        case Proc::Kind::res: return bound(p->body(), defs, stack);
        case Proc::Kind::amb: return 1 + bound(p->body(), defs, stack);
        case Proc::Kind::par: {
            std::size_t s = 0;
            for (const P& k : p->kids()) s += bound(k, defs, stack);
            return s;
        }
        case Proc::Kind::sum: {
            std::size_t m = 0;
            for (const P& k : p->kids()) m = std::max(m, bound(k, defs, stack));
            return m;
        }
        case Proc::Kind::constant: {
            if (std::find(stack.begin(), stack.end(), p->name()) != stack.end()) return 0;  // tail: one live copy
            auto it = defs.find(p->name());
            if (it == defs.end()) return 0;
            stack.push_back(p->name());
            const std::size_t b = bound(it->second, defs, stack);
            stack.pop_back();
            return b;
        }
    }
    return 0;
}

}  // namespace

FiniteControl finite_control(const P& p, const Defs& defs) {
    FiniteControl fc;
    // constants reachable from p
    std::set<std::string> reach;
    std::vector<std::string> todo;
    {
        std::set<std::string> c;
        collect_constants(p, c);
        todo.assign(c.begin(), c.end());
    }
    while (!todo.empty()) {
        std::string k = todo.back();
        todo.pop_back();
        if (!reach.insert(k).second) continue;
        auto it = defs.find(k);
        if (it == defs.end()) {
            fc.ok = false;
            fc.problems.push_back("unknown constant " + k);
            continue;
        }
        std::set<std::string> c;
        collect_constants(it->second, c);
        todo.insert(todo.end(), c.begin(), c.end());
    }
    collect_opens(p, fc.transient);
    for (const auto& k : reach)
        if (auto it = defs.find(k); it != defs.end()) collect_opens(it->second, fc.transient);
    // call graph and its strongly connected components (Tarjan)
    std::map<std::string, std::set<std::string>> calls;
    for (const auto& k : reach)
        if (auto it = defs.find(k); it != defs.end()) collect_constants(it->second, calls[k]);
    std::map<std::string, int> index, low;
    std::vector<std::string> stack;
    std::set<std::string> on_stack;
    std::map<std::string, std::set<std::string>> scc_of;
    int counter = 0;
    std::function<void(const std::string&)> strong_connect = [&](const std::string& v) {
        index[v] = low[v] = counter++;
        stack.push_back(v);
        on_stack.insert(v);
        for (const auto& w : calls[v]) {
            if (!reach.contains(w)) continue;
            if (!index.contains(w)) {
                strong_connect(w);
                low[v] = std::min(low[v], low[w]);
            } else if (on_stack.contains(w)) {
                low[v] = std::min(low[v], index[w]);
            }
        }
        if (low[v] == index[v]) {
            std::set<std::string> comp;
            std::string w;
            do {
                w = stack.back();
                stack.pop_back();
                on_stack.erase(w);
                comp.insert(w);
            } while (w != v);
            for (const auto& x : comp) scc_of[x] = comp;
        }
    };
    for (const auto& k : reach)
        if (!index.contains(k)) strong_connect(k);
    for (const auto& k : reach) {
        auto it = defs.find(k);
        if (it == defs.end()) continue;
        const auto& scc = scc_of[k];
        const bool recursive = scc.size() > 1 || calls[k].contains(k);
        if (!recursive) continue;
        check_body(it->second, k, scc, fc, Ctx{}, fc.problems);
    }
    if (!fc.problems.empty()) fc.ok = false;
    std::vector<std::string> st;
    if (fc.ok) fc.ambient_bound = bound(p, defs, st);
    return fc;
}

}  // namespace amb
