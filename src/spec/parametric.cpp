// formallogic -- the functions and the clients as parametric automata (spec.hpp, ParametricLts):
// registers with no value (FRA), transactions, loops as cycles.
// GNU GPL v3 or later (see COPYING).
#include <algorithm>
#include <functional>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>

#include "mdf/safe_math.hpp"

#include "spec/spec.hpp"

namespace spec {

std::string ParametricLts::Edge::label() const {
    std::string s;
    if (!guard.empty()) {
        s += "[";
        for (std::size_t i = 0; i < guard.size(); ++i) s += (i ? " ∧ " : "") + guard[i];
        s += "]";
    }
    if (!updates.empty()) {
        s += (s.empty() ? "" : " ") + std::string("{");
        for (std::size_t i = 0; i < updates.size(); ++i) s += (i ? "; " : "") + updates[i];
        s += "}";
    }
    if (!action.empty()) s += (s.empty() ? "" : " ") + action;
    return s.empty() ? "τ" : s;
}

std::string ParametricLts::to_string() const {
    std::ostringstream o;
    o << name << "(";
    for (std::size_t i = 0; i < parameters && i < registers.size(); ++i) o << (i ? ", " : "") << registers[i];
    o << ")" << (location.empty() ? "" : " at " + location) << ": " << nodes << " states, " << edges.size() << " transitions; registers";
    for (std::size_t i = 0; i < registers.size(); ++i) o << (i ? ", " : " ") << registers[i];
    o << "\n";
    for (const auto& e : edges)
        o << "  q" << e.src << (e.src == initial ? "(start)" : "") << " -> q" << e.dst << (e.dst == final ? "(end)" : "") << ": " << e.label() << "\n";
    return o.str();
}

namespace {

class Build {
public:
    Build(ParametricLts& out, const Report& rep, std::string where, std::set<std::string> location_vars = {})
        : out_(out), rep_(rep), where_(std::move(where)), location_vars_(std::move(location_vars)) {
        out_.initial = node();
        out_.final = node();
        cur_ = out_.initial;
    }

    void statements(const std::vector<Statement>& ss) {
        for (const auto& st : ss) statement(st);
    }

    void finish() {
        flush(out_.final);
        compact();
    }

private:
    ParametricLts& out_;
    const Report& rep_;
    std::string where_;
    std::set<std::string> location_vars_;  ///< (not shadowed by a parameter or a local)
    std::size_t cur_ = 0;
    std::vector<std::string> guard_, updates_;
    std::vector<Cond> guards_;
    std::vector<Statement> stmts_;
    std::size_t steps_ = 0;

    std::size_t node() { return out_.nodes++; }

    /// the transaction pending, as an edge to `to` (an edge even if empty, when it moves)
    void flush(std::size_t to, const std::string& action = "", const std::optional<Statement>& call = std::nullopt) {
        if (cur_ == to && guard_.empty() && updates_.empty() && action.empty() && steps_ == 0) return;
        ParametricLts::Edge e{cur_, to, guard_, updates_, action, guards_, stmts_, call, steps_};
        out_.edges.push_back(std::move(e));
        guard_.clear();
        updates_.clear();
        guards_.clear();
        stmts_.clear();
        steps_ = 0;
        cur_ = to;
    }
    /// the transaction pending, to a new state (nothing if there is none)
    void cut(const std::string& action = "", const std::optional<Statement>& call = std::nullopt) {
        if (guard_.empty() && updates_.empty() && action.empty() && steps_ == 0) return;
        flush(node(), action, call);
    }
    void when(const Cond& c, bool holds) {
        guard_ = {(holds ? "" : "¬") + to_string(c)};
        Cond g = c;
        if (!holds) {
            g = Cond{};
            g.kind = Cond::Kind::negation;
            g.kids = {c};
        }
        guards_ = {g};
    }

    static std::string args(const std::vector<Expr>& es) {
        std::string s;
        for (const auto& e : es) s += (s.empty() ? "" : ", ") + to_string(e);
        return s;
    }

    void statement(const Statement& st) {
        switch (st.kind) {
            case Statement::Kind::skip: break;
            case Statement::Kind::assign:
                updates_.push_back(st.target->to_string() + " := " + to_string(st.value));
                stmts_.push_back(st);
                ++steps_;
                break;
            case Statement::Kind::ret:
                updates_.push_back("return " + to_string(st.value));
                stmts_.push_back(st);
                flush(out_.final);
                cur_ = node();  // (unreachable code after a return: a state of its own)
                break;
            case Statement::Kind::invoke: {
                const Invocation& v = *st.invocation;
                std::string call;
                if (!v.probe) {
                    call = v.service + "." + v.function + "(" + args(v.args) + ")";
                } else {
                    std::string chosen;
                    for (const auto& d : rep_.probe_discoveries)
                        if (d.where == where_ && d.probe == v.function) chosen = d.chosen;
                    std::string a;
                    for (const auto& [n, e] : v.named) a += (a.empty() ? "" : ", ") + n + " = " + to_string(e);
                    call = (chosen.empty() ? "probe \"" + v.function + "\"" : chosen) + "(" + a + ")";
                }
                cut((st.target ? st.target->to_string() + " := " : std::string()) + call, st);
                break;
            }
            case Statement::Kind::ite: {
                cut();
                const std::size_t at = cur_, join = node();
                when(st.cond, true);
                steps_ = 1;  // (the test)
                statements(st.body);
                flush(join);
                cur_ = at;
                when(st.cond, false);
                steps_ = 1;
                statements(st.otherwise);
                flush(join);
                cur_ = join;
                break;
            }
            case Statement::Kind::loop: {
                ++steps_;  // (entering the loop)
                cut();
                const std::size_t head = cur_;
                when(st.cond, true);
                steps_ = 1;  // (an iteration)
                statements(st.body);
                flush(head);  // the cycle: no unrolling
                cur_ = head;
                when(st.cond, false);  // (the exit's guard, carried into the next transaction)
                break;
            }
            case Statement::Kind::atomic: {
                // one transaction when it has no communication inside; its cost: the locks of the
                // location's variables it touches
                std::set<std::string> touched;
                std::function<void(const Expr&)> ex = [&](const Expr& e) {
                    if (e.kind == Expr::Kind::target && location_vars_.contains(e.target.name)) touched.insert(e.target.name);
                    for (const auto& k : e.kids) ex(k);
                };
                std::function<void(const Cond&)> cx = [&](const Cond& c) {
                    for (const auto& e : c.sides) ex(e);
                    for (const auto& k : c.kids) cx(k);
                };
                std::function<void(const std::vector<Statement>&)> sx = [&](const std::vector<Statement>& b) {
                    for (const auto& x : b) {
                        if (x.target && location_vars_.contains(x.target->name)) touched.insert(x.target->name);
                        ex(x.value);
                        cx(x.cond);
                        if (x.invocation) {
                            for (const auto& a : x.invocation->args) ex(a);
                            for (const auto& [n, a] : x.invocation->named) ex(a);
                        }
                        sx(x.body);
                        sx(x.otherwise);
                    }
                };
                sx(st.body);
                if (!touched.empty()) steps_ += 1 + touched.size();
                statements(st.body);
                break;
            }
        }
    }

    /// the empty edges (τ) merged away: a state left only by one is its target
    void compact() {
        bool changed = true;
        while (changed) {
            changed = false;
            for (std::size_t i = 0; i < out_.edges.size() && !changed; ++i) {
                const auto& e = out_.edges[i];
                if (!e.guard.empty() || !e.updates.empty() || !e.action.empty() || e.src == e.dst) continue;
                std::size_t leaving = 0;
                for (const auto& f : out_.edges) leaving += f.src == e.src;
                if (leaving != 1 || e.src == out_.final) continue;
                const std::size_t from = e.src, to = e.dst;
                out_.edges.erase(out_.edges.begin() + static_cast<long>(i));
                for (auto& f : out_.edges) {
                    if (f.src == from) f.src = to;
                    if (f.dst == from) f.dst = to;
                }
                if (out_.initial == from) out_.initial = to;
                changed = true;
            }
        }
        // the states reachable, numbered in order
        std::map<std::size_t, std::size_t> id;
        std::vector<std::size_t> todo{out_.initial};
        id[out_.initial] = 0;
        for (std::size_t k = 0; k < todo.size(); ++k)
            for (const auto& e : out_.edges)
                if (e.src == todo[k] && !id.count(e.dst)) {
                    id[e.dst] = id.size();
                    todo.push_back(e.dst);
                }
        if (!id.count(out_.final)) id[out_.final] = id.size();
        std::vector<ParametricLts::Edge> kept;
        for (auto e : out_.edges)
            if (id.count(e.src)) {
                e.src = id.at(e.src);
                e.dst = id.at(e.dst);
                kept.push_back(std::move(e));
            }
        out_.edges = std::move(kept);
        out_.initial = 0;
        out_.final = id.at(out_.final);
        out_.nodes = id.size();
    }
};

}  // namespace

std::vector<ParametricLts> parametric_lts(const Specification& s, const Report& rep) {
    std::vector<ParametricLts> out;
    for (const auto& sv : s.services)
        for (const auto& f : sv.functions) {
            ParametricLts l;
            l.name = sv.name + "." + f.name;
            l.location = sv.location;
            for (const auto& p : f.params) l.registers.push_back(p.name);
            l.parameters = f.params.size();
            for (const auto& [n, t] : sv.locals) l.registers.push_back(n);
            for (const auto& [n, c] : sv.records) l.registers.push_back(n);
            std::set<std::string> lv;
            for (const auto& loc : s.locations)
                if (loc.name == sv.location)
                    for (const auto& v : loc.variables) {
                        l.registers.push_back(sv.location + "." + v.name);
                        bool shadowed = false;
                        for (const auto& p : f.params) shadowed = shadowed || p.name == v.name;
                        for (const auto& [n, t] : sv.locals) shadowed = shadowed || n == v.name;
                        if (!shadowed) lv.insert(v.name);
                    }
            Build b(l, rep, l.name, lv);
            b.statements(f.body);
            b.finish();
            out.push_back(std::move(l));
        }
    // the clients: parametric functions of their arguments (x1, …, xn), not of their data
    for (const auto& i : s.intents) {
        ParametricLts l;
        l.name = "client " + i.name;
        std::string a;
        for (std::size_t k = 0; k < i.data.size(); ++k) {
            l.registers.push_back("x" + std::to_string(k + 1));
            a += (k ? ", " : "") + l.registers.back();
        }
        l.parameters = l.registers.size();
        l.registers.push_back("result");
        l.nodes = 2;
        l.initial = 0;
        l.final = 1;
        Statement call;
        call.kind = Statement::Kind::invoke;
        Target t;
        t.name = "result";
        t.path = {"result"};
        call.target = t;
        Invocation v;
        v.service = i.service;
        v.function = i.function;
        for (std::size_t k = 0; k < i.data.size(); ++k) {
            Expr x;
            x.kind = Expr::Kind::target;
            x.target.name = "x" + std::to_string(k + 1);
            x.target.path = {x.target.name};
            v.args.push_back(x);
        }
        call.invocation = v;
        ParametricLts::Edge e{0, 1, {}, {}, "result := " + i.service + "." + i.function + "(" + a + ")"};
        e.call = call;
        l.edges.push_back(std::move(e));
        out.push_back(std::move(l));
    }
    return out;
}

// ================================================================ the compact runs

namespace {

using mdf::Number;

struct Frame {
    std::size_t a = 0, q = 0;   ///< the automaton, its state
    std::size_t resume = 0;     ///< (a caller) where it goes on when its callee returns
    std::string target;         ///< (a caller) the register the result goes to ("" for none)
};
struct Thread {
    std::string user;
    std::vector<Frame> stack;
    bool done = false;
};
struct State {
    std::map<std::string, Number> store;
    std::vector<Thread> threads;
    std::map<std::string, std::size_t> owner;  ///< location ↦ the thread it serves
    bool aborted = false;
    std::string key() const {
        std::ostringstream o;
        for (const auto& [k, v] : store) o << k << '=' << v.to_string() << ';';
        o << '|';
        for (const auto& t : threads) {
            o << t.done << ':';
            for (const auto& f : t.stack) o << f.a << ',' << f.q << ',' << f.resume << ',' << f.target << '/';
            o << '|';
        }
        for (const auto& [l, t] : owner) o << l << '>' << t << ';';
        o << aborted;
        return o.str();
    }
};

class Runs {
public:
    Runs(const Specification& s, const Report& rep) : s_(s), rep_(rep) {
        for (std::size_t i = 0; i < rep.parametric.size(); ++i) index_[rep.parametric[i].name] = i;
    }

    std::shared_ptr<LtsExport> run(std::size_t max_states) {
        auto out = std::make_shared<LtsExport>();
        State init;
        for (const auto& l : s_.locations)
            for (const auto& v : l.variables)
                if (v.init) init.store[l.name + "." + v.name] = Number(*v.init);
        for (const auto& i : s_.intents) {
            Thread t;
            t.user = i.name;
            t.stack.push_back(Frame{index_.at("client " + i.name), 0, 0, ""});
            for (std::size_t k = 0; k < i.data.size(); ++k) init.store[i.name + ".x" + std::to_string(k + 1)] = Number(i.data[k]);
            init.threads.push_back(std::move(t));
        }
        std::vector<State> states{init};
        std::unordered_map<std::string, std::size_t> seen{{init.key(), 0}};
        for (std::size_t q = 0; q < states.size(); ++q) {
            if (states[q].aborted) continue;
            for (std::size_t t = 0; t < states[q].threads.size(); ++t) {
                if (states[q].threads[t].done) continue;
                const Frame top = states[q].threads[t].stack.back();
                const ParametricLts& A = rep_.parametric[top.a];
                for (const auto& e : A.edges) {
                    if (e.src != top.q) continue;
                    auto next = take(states[q], t, A, e);
                    if (!next) continue;
                    auto& [st, edge] = *next;
                    const std::string k = st.key();
                    auto it = seen.find(k);
                    std::size_t d;
                    if (it != seen.end()) d = it->second;
                    else {
                        if (states.size() >= max_states) {
                            complete_ = false;
                            continue;
                        }
                        d = states.size();
                        seen.emplace(k, d);
                        states.push_back(std::move(st));
                    }
                    edge.src = q;
                    edge.dst = d;
                    out->edges.push_back(std::move(edge));
                }
            }
        }
        // the registers: the locations' variables, the services' registers, the clients'
        std::set<std::string> names;
        for (const auto& st : states)
            for (const auto& [k, v] : st.store) names.insert(k);
        out->registers.assign(names.begin(), names.end());
        std::map<std::string, std::size_t> col;
        for (std::size_t r = 0; r < out->registers.size(); ++r) col[out->registers[r]] = r;
        std::vector<std::size_t> outdeg(states.size(), 0);
        for (const auto& e : out->edges) ++outdeg[e.src];
        for (std::size_t q = 0; q < states.size(); ++q) {
            std::vector<std::string> v(out->registers.size());
            for (const auto& [k, x] : states[q].store) v[col.at(k)] = x.to_string();
            out->stores.push_back(std::move(v));
            out->aborted.push_back(states[q].aborted);
            out->final.push_back(outdeg[q] == 0);
        }
        out->initial = 0;
        return out;
    }

    bool complete_ = true;

private:
    const Specification& s_;
    const Report& rep_;
    std::map<std::string, std::size_t> index_;

    const Service* service(const std::string& n) const {
        for (const auto& sv : s_.services)
            if (sv.name == n) return &sv;
        return nullptr;
    }
    const FunctionDecl* function(const Service& sv, const std::string& f) const {
        for (const auto& x : sv.functions)
            if (x.name == f) return &x;
        return nullptr;
    }

    /// the register a name of the code of automaton A stands for
    std::string reg(const ParametricLts& A, const Target& t) const {
        if (A.name.rfind("client ", 0) == 0) return A.name.substr(7) + "." + t.name;
        const auto dot = A.name.find('.');
        const std::string sv = A.name.substr(0, dot), fn = A.name.substr(dot + 1);
        const Service* S = service(sv);
        const std::string field = t.field ? "." + *t.field : "";
        if (S) {
            if (const FunctionDecl* f = function(*S, fn))
                for (const auto& p : f->params)
                    if (p.name == t.name) return A.name + "." + t.name + field;
            for (const auto& [n, ty] : S->locals)
                if (n == t.name) return sv + "." + t.name;
            for (const auto& [n, c] : S->records)
                if (n == t.name) return sv + "." + t.name + field;
            for (const auto& l : s_.locations)
                if (l.name == S->location)
                    for (const auto& v : l.variables)
                        if (v.name == t.name) return l.name + "." + t.name;
        }
        return A.name + "." + t.name + field;
    }

    struct Eval {
        const Runs& r;
        const ParametricLts& A;
        State& st;
        std::size_t extra = 0;  ///< the blocks of the Christine functions called
        bool ok = true;

        Number val(const Expr& e) {
            switch (e.kind) {
                case Expr::Kind::number: return Number(e.value);
                case Expr::Kind::target: {
                    auto it = st.store.find(r.reg(A, e.target));
                    return it == st.store.end() ? Number(0) : it->second;
                }
                case Expr::Kind::neg: return ap(mdf::Fn::neg, {val(e.kids[0])});
                case Expr::Kind::binary: {
                    const Number a = val(e.kids[0]), b = val(e.kids[1]);
                    return ap(e.op == '+' ? mdf::Fn::add : e.op == '-' ? mdf::Fn::sub : e.op == '*' ? mdf::Fn::mul : mdf::Fn::div, {a, b});
                }
                case Expr::Kind::apply: {
                    std::vector<Number> xs;
                    for (const auto& k : e.kids) xs.push_back(val(k));
                    if (e.ext) {
                        if (e.ext->cost) extra += e.ext->cost(xs);
                        const mdf::Safe s = e.ext->apply(xs);
                        ok = ok && s.admissible;
                        return s.value;
                    }
                    for (const mdf::Fn f : mdf::all_fns())
                        if (e.target.name == mdf::fn_name(f)) return ap(f, xs);
                    ok = false;
                    return Number(0);
                }
            }
            return Number(0);
        }
        Number ap(mdf::Fn f, const std::vector<Number>& xs) {
            const mdf::Safe s = mdf::apply(f, xs);
            ok = ok && s.admissible;
            return s.value;
        }
        bool in(const Number& x, const Interval& i) {
            if (i.lo().finite()) {
                const int c = mdf::compare_tolerant(x, Number(i.lo().value));
                if (c < 0 || (i.lo().open && c == 0)) return false;
            }
            if (i.hi().finite()) {
                const int c = mdf::compare_tolerant(x, Number(i.hi().value));
                if (c > 0 || (i.hi().open && c == 0)) return false;
            }
            return true;
        }
        bool holds(const Cond& c) {
            switch (c.kind) {
                case Cond::Kind::tt: return true;
                case Cond::Kind::ff: return false;
                case Cond::Kind::compare: {
                    const int k = mdf::compare_tolerant(val(c.sides[0]), val(c.sides[1]));
                    if (c.op == "<") return k < 0;
                    if (c.op == "<=") return k <= 0;
                    if (c.op == "==") return k == 0;
                    if (c.op == "!=") return k != 0;
                    if (c.op == ">=") return k >= 0;
                    return k > 0;
                }
                case Cond::Kind::member: return in(val(c.sides[0]), c.range);
                case Cond::Kind::negation: return !holds(c.kids[0]);
                case Cond::Kind::conjunction: {
                    bool all = true;
                    for (const auto& k : c.kids) all = holds(k) && all;
                    return all;
                }
                case Cond::Kind::disjunction: {
                    bool any = false;
                    for (const auto& k : c.kids) any = holds(k) || any;
                    return any;
                }
            }
            return true;
        }
    };

    static std::string location_of(const ParametricLts& A) { return A.location; }

    /// one transaction of thread t: the next state and its edge, or nullopt if not enabled
    std::optional<std::pair<State, LtsExport::Edge>> take(const State& from, std::size_t t, const ParametricLts& A, const ParametricLts::Edge& e) const {
        State st = from;
        Eval ev{*this, A, st};
        for (const auto& g : e.guards)
            if (!ev.holds(g)) return std::nullopt;
        Thread& th = st.threads[t];
        LtsExport::Edge out;
        out.user = th.user;
        out.location = A.location;
        out.label = (A.location.empty() ? th.user : A.location) + ": " + e.label();
        std::optional<Number> returned;
        for (const auto& x : e.stmts) {
            if (x.kind == Statement::Kind::assign) {
                const std::string r = reg(A, *x.target);
                st.store[r] = ev.val(x.value);
                out.writes.push_back(r);
                check_invariant(st, r);
            } else if (x.kind == Statement::Kind::ret) {
                returned = ev.val(x.value);
            }
        }
        std::size_t weight = e.steps;
        if (e.call) {
            // the callee: the function called, or the one the probe was resolved to
            const Invocation& v = *e.call->invocation;
            std::string cs = v.service, cf = v.function;
            std::vector<std::optional<Expr>> by;
            const FunctionDecl* F = nullptr;
            if (v.probe) {
                const ProbeDiscovery* d = nullptr;
                for (const auto& x : rep_.probe_discoveries)
                    if (x.where == A.name && x.probe == v.function && !x.chosen.empty()) d = &x;
                if (!d) return std::nullopt;
                cs = d->chosen.substr(0, d->chosen.find('.'));
                cf = d->chosen.substr(d->chosen.find('.') + 1);
            }
            const Service* S = service(cs);
            F = S ? function(*S, cf) : nullptr;
            if (!F) return std::nullopt;
            by.resize(F->params.size());
            if (v.probe) {
                const ProbeDiscovery* d = nullptr;
                for (const auto& x : rep_.probe_discoveries)
                    if (x.where == A.name && x.probe == v.function) d = &x;
                for (const auto& [arg, param] : d->mapping)
                    for (std::size_t i = 0; i < F->params.size(); ++i)
                        if (F->params[i].name == param)
                            for (const auto& [n, x] : v.named)
                                if (n == arg) by[i] = x;
            } else {
                for (std::size_t i = 0; i < v.args.size() && i < by.size(); ++i) by[i] = v.args[i];
            }
            // a location serves one client at a time
            if (auto it = st.owner.find(S->location); it != st.owner.end() && it->second != t) return std::nullopt;
            const std::string callee = cs + "." + cf;
            const ParametricLts& B = rep_.parametric[index_.at(callee)];
            // the arguments, into the callee's parameters (records field by field, by name)
            std::size_t n = 0;
            for (std::size_t i = 0; i < F->params.size(); ++i) {
                if (!by[i]) continue;
                ++n;
                const std::string p = callee + "." + F->params[i].name;
                if (F->params[i].concept_name && by[i]->kind == Expr::Kind::target) {
                    // (after the transaction's own updates)
                    const std::string src = reg(A, by[i]->target) + ".";
                    const auto now = st.store;
                    // the fields by the alignment of the two services' concepts, else by name
                    std::map<std::string, std::string> rename;
                    const std::string here = A.name.substr(0, A.name.find('.'));
                    auto last = [](const std::string& x) { return x.substr(x.rfind('.') == std::string::npos ? 0 : x.rfind('.') + 1); };
                    for (const auto& l : rep_.links)
                        if (l.caller == here && l.callee == cs)
                            for (const auto& ca : l.alignment)
                                if (last(ca.concept_pair.dst) == *F->params[i].concept_name)
                                    for (const auto& fa : ca.fields) rename[last(fa.src)] = last(fa.dst);
                    for (const auto& [k, x] : now)
                        if (k.rfind(src, 0) == 0) {
                            const std::string field = k.substr(src.size());
                            st.store[p + "." + (rename.count(field) ? rename.at(field) : field)] = x;
                        }
                } else {
                    st.store[p] = ev.val(*by[i]);
                }
                out.writes.push_back(p);
                for (const auto& c : F->contract)
                    if (c.kind == ContractItem::Kind::requires_ && c.name == F->params[i].name && !F->params[i].concept_name)
                        if (!ev.in(st.store[p], c.range)) st.aborted = true;
            }
            // the cost model of the certification: arguments, messengers across locations, result
            const bool result = e.call->target.has_value() && F->result_type.has_value();
            const std::string here = A.name.rfind("client ", 0) == 0 ? "" : A.name.substr(0, A.name.find('.'));
            if (here == cs) weight += n + (e.call->target ? 1 : 0);
            else if (!A.location.empty() && service(here) && service(here)->location == S->location) weight += 2 + (result ? 1 : 0);
            else if (!A.location.empty()) weight += n + 9 + (result ? 1 : 0);
            th.stack.back().resume = e.dst;
            th.stack.back().target = e.call->target ? reg(A, *e.call->target) : "";
            th.stack.push_back(Frame{index_.at(callee), B.initial, 0, ""});
            st.owner[S->location] = t;
            out.kind = "call";
            out.owner = callee;
            out.caller = A.name.rfind("client ", 0) == 0 ? th.user : A.name;
        } else {
            th.stack.back().q = e.dst;
            out.kind = "step";
            out.owner = A.name;
            // a return: the frames done popped, each caller going on
            while (!th.stack.empty() && th.stack.back().q == rep_.parametric[th.stack.back().a].final) {
                const ParametricLts& D = rep_.parametric[th.stack.back().a];
                th.stack.pop_back();
                if (out.kind == "step") {
                    out.kind = "ret";
                    out.owner = D.name.rfind("client ", 0) == 0 ? th.user : D.name;
                }
                // its location free when the thread has no frame there any more
                if (!D.location.empty()) {
                    bool still = false;
                    for (const auto& f : th.stack) still = still || rep_.parametric[f.a].location == D.location;
                    if (!still) st.owner.erase(D.location);
                }
                if (th.stack.empty()) {
                    th.done = true;
                    break;
                }
                Frame& caller = th.stack.back();
                if (!caller.target.empty() && returned) {
                    st.store[caller.target] = *returned;
                    out.writes.push_back(caller.target);
                }
                caller.q = caller.resume;
                returned.reset();
            }
        }
        if (!ev.ok) st.aborted = true;
        weight += ev.extra;
        if (ev.extra) out.label += " {cost +" + std::to_string(ev.extra) + "}";
        // (a client's own call costs nothing: the costs are the functions', as certified)
        out.weight = A.name.rfind("client ", 0) == 0 ? weight : std::max<std::size_t>(weight, 1);
        return std::make_pair(std::move(st), std::move(out));
    }

    void check_invariant(State& st, const std::string& r) const {
        for (const auto& l : s_.locations)
            for (const auto& v : l.variables)
                if (v.range && r == l.name + "." + v.name) {
                    Eval ev{*this, rep_.parametric.front(), st};
                    if (!ev.in(st.store[r], *v.range)) st.aborted = true;
                }
    }
};

}  // namespace

std::shared_ptr<LtsExport> compact_runs(const Specification& s, const Report& rep, std::size_t max_states) {
    Runs r(s, rep);
    return r.run(max_states);
}

}  // namespace spec
