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

}  // namespace spec
