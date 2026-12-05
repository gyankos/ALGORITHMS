// formallogic -- Declare to LTLf to HML to a graph, and traces from the graph.
// GNU GPL v3 or later (see COPYING).
#include "spec/declare.hpp"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <functional>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>

namespace spec::declare {

// ================================================================ Declare → LTLf

namespace {

using namespace spec::ltlf;
using L = Ltl;
L ltlf(const std::string& t, std::size_t n, bool polyadic) { return ltlf::declare(t, n, polyadic); }

// ---------------------------------------------------------------- HML builders

Hml h_tt() { return Hml{Hml::Kind::tt, false, {}, {}, {}}; }
Hml h_ff() { return Hml{Hml::Kind::ff, false, {}, {}, {}}; }
Hml h_bin(Hml::Kind k, Hml a, Hml b) { return Hml{k, false, {}, {std::move(a), std::move(b)}, {}}; }
Hml h_dia(Hml k) { return Hml{Hml::Kind::diamond, true, {}, {std::move(k)}, {}}; }
Hml h_box(Hml k) { return Hml{Hml::Kind::box, true, {}, {std::move(k)}, {}}; }
Hml h_var(const std::string& n) {
    Hml h{Hml::Kind::var, false, {}, {}, {}};
    h.name = n;
    return h;
}
Hml h_data(Cond c) {
    Hml h{Hml::Kind::data, false, {}, {}, {}};
    h.data = std::move(c);
    return h;
}
Hml h_acts(Hml::Kind k, const ActionSpec& a, bool complement, Hml kid) {
    Hml h{k, false, {a}, {std::move(kid)}, {}};
    h.complement = complement;
    return h;
}
/// T (the user's table): LTLf over the clause's arguments to HML.
Hml T(const L& f, const std::vector<DeclareAct>& args, Env& env) {
    switch (f.k) {
        case Ltl::K::tt: return h_tt();
        case Ltl::K::ff: return h_ff();
        case Ltl::K::prop: {  // ∨_{a∋p} <a>tt: the step is the activity, its payload satisfies the condition
            const auto& a = args.at(f.p);
            return h_acts(Hml::Kind::diamond, a.action, false, a.where ? h_data(*a.where) : h_tt());
        }
        case Ltl::K::nprop: {
            // ∨_{a∌p} <a>tt: another activity, or this one with the condition false -- or no step at all:
            // the positions of the trace are its states, and the last one carries no step, where LTLf has
            // no position, so a negated proposition holds there vacuously ([-]ff)
            const auto& a = args.at(f.p);
            Hml other = h_bin(Hml::Kind::disjunction, h_acts(Hml::Kind::diamond, a.action, true, h_tt()), h_box(h_ff()));
            if (!a.where) return other;
            Cond n{Cond::Kind::negation, "", {}, {}, {*a.where}};
            return h_bin(Hml::Kind::disjunction, std::move(other), h_acts(Hml::Kind::diamond, a.action, false, h_data(n)));
        }
        case Ltl::K::conj: return h_bin(Hml::Kind::conjunction, T(f.kids[0], args, env), T(f.kids[1], args, env));
        case Ltl::K::disj: return h_bin(Hml::Kind::disjunction, T(f.kids[0], args, env), T(f.kids[1], args, env));
        case Ltl::K::next: return h_dia(T(f.kids[0], args, env));
        case Ltl::K::wnext: return h_box(T(f.kids[0], args, env));
        case Ltl::K::until: {  // μZ. T(ψ) ∨ (T(φ) ∧ <->Z)
            const std::string z = env.fresh_name();
            Hml body = h_bin(Hml::Kind::disjunction, T(f.kids[1], args, env),
                             h_bin(Hml::Kind::conjunction, T(f.kids[0], args, env), h_dia(h_var(z))));
            env.defs[z] = Env::Def{true, std::move(body)};
            return h_var(z);
        }
        case Ltl::K::release: {  // νZ. T(ψ) ∧ (T(φ) ∨ [-]Z)
            const std::string z = env.fresh_name();
            Hml body = h_bin(Hml::Kind::conjunction, T(f.kids[1], args, env),
                             h_bin(Hml::Kind::disjunction, T(f.kids[0], args, env), h_box(h_var(z))));
            env.defs[z] = Env::Def{false, std::move(body)};
            return h_var(z);
        }
    }
    return h_tt();
}

}  // namespace

Hml ltlf_to_hml(const ltlf::Ltl& f, const std::vector<DeclareAct>& atoms, Env& env) { return T(f, atoms, env); }

Hml declare_to_hml(const Hml& clause, Env& env) {
    return T(ltlf(clause.name, clause.count.value_or(1), env.polyadic), clause.args, env);
}

Hml expand(const Hml& h, Env& env) {
    switch (h.kind) {
        case Hml::Kind::declare: return declare_to_hml(h, env);
        case Hml::Kind::always: {  // νZ. φ ∧ [-]Z
            const std::string z = env.fresh_name();
            env.defs[z] = Env::Def{false, h_bin(Hml::Kind::conjunction, expand(h.kids[0], env), h_box(h_var(z)))};
            return h_var(z);
        }
        case Hml::Kind::possibly: {  // μZ. φ ∨ <->Z
            const std::string z = env.fresh_name();
            env.defs[z] = Env::Def{true, h_bin(Hml::Kind::disjunction, expand(h.kids[0], env), h_dia(h_var(z)))};
            return h_var(z);
        }
        case Hml::Kind::eventually: {  // μZ. φ ∨ (<->tt ∧ [-]Z)
            const std::string z = env.fresh_name();
            env.defs[z] = Env::Def{true, h_bin(Hml::Kind::disjunction, expand(h.kids[0], env),
                                               h_bin(Hml::Kind::conjunction, h_dia(h_tt()), h_box(h_var(z))))};
            return h_var(z);
        }
        case Hml::Kind::mu:
        case Hml::Kind::nu: {
            env.defs[h.name] = Env::Def{h.kind == Hml::Kind::mu, expand(h.kids[0], env)};
            return h_var(h.name);
        }
        default: {
            Hml out = h;
            for (auto& k : out.kids) k = expand(k, env);
            return out;
        }
    }
}

// ================================================================ the alphabet

std::string Letter::to_string() const { return to_string(payload); }

std::string Letter::to_string(const std::map<std::string, double>& values) const {
    std::string s = label;
    if (!values.empty()) {
        s += "{";
        bool first = true;
        for (const auto& [k, v] : values) {
            std::ostringstream o;
            o << v;
            s += (first ? "" : ", ") + k + "=" + o.str();
            first = false;
        }
        s += "}";
    }
    return s;
}

std::size_t Alphabet::activity(const ActionSpec& a) const {
    if (auto it = activity_index.find(a); it != activity_index.end()) return it->second;
    for (std::size_t i = 0; i < activities.size(); ++i)
        if (activities[i] == a) return i;
    throw std::logic_error("activity not in the alphabet: " + a.to_string());
}

std::size_t Alphabet::condition(const Cond& c) const {
    if (auto it = condition_index.find(c); it != condition_index.end()) return it->second;
    for (std::size_t i = 0; i < conditions.size(); ++i)
        if (conditions[i] == c) return i;
    throw std::logic_error("condition not in the alphabet: " + spec::to_string(c));
}

namespace {
void collect(const Hml& h, Alphabet& a, const std::vector<std::size_t>& above = {}) {
    std::vector<std::size_t> here = above;
    if (h.kind == Hml::Kind::diamond || h.kind == Hml::Kind::box) {
        here.clear();
        if (!h.any)
            for (const auto& s : h.actions) {
                if (a.activity_index.emplace(s, a.activities.size()).second) a.activities.push_back(s);
                if (!h.complement) here.push_back(a.activity(s));
            }
    }
    if (h.kind == Hml::Kind::data) {
        if (a.condition_index.emplace(h.data, a.conditions.size()).second) {
            a.conditions.push_back(h.data);
            a.attached.emplace_back();
        }
        auto& at = a.attached[a.condition(h.data)];
        for (std::size_t i : above)
            if (std::find(at.begin(), at.end(), i) == at.end()) at.push_back(i);
        if (above.empty()) at.push_back(SIZE_MAX);  // also at any step
    }
    for (const auto& k : h.kids) collect(k, a, here);
}
}  // namespace

Alphabet alphabet(const Hml& expanded, const Env& env) {
    Alphabet a;
    std::set<std::string> seen;
    std::function<void(const Hml&)> vars = [&](const Hml& h) {  // the definitions reachable from h
        if (h.kind == Hml::Kind::var && seen.insert(h.name).second)
            if (auto it = env.defs.find(h.name); it != env.defs.end()) {
                collect(it->second.body, a);
                vars(it->second.body);
            }
        for (const auto& k : h.kids) vars(k);
    };
    collect(expanded, a);
    vars(expanded);
    return a;
}

// ---------------------------------------------------------------- data conditions on named values

namespace {
double value(const Expr& e, const std::map<std::string, double>& v) {
    const double nan = std::numeric_limits<double>::quiet_NaN();
    switch (e.kind) {
        case Expr::Kind::number: return e.value.to_double();
        case Expr::Kind::target: {
            auto it = v.find(e.target.to_string());
            return it == v.end() ? nan : it->second;
        }
        case Expr::Kind::neg: return -value(e.kids[0], v);
        case Expr::Kind::binary: {
            const double a = value(e.kids[0], v), b = value(e.kids[1], v);
            switch (e.op) {
                case '+': return a + b;
                case '-': return a - b;
                case '*': return a * b;
                default: return b == 0 ? nan : a / b;
            }
        }
        case Expr::Kind::apply: {
            std::vector<double> x;
            for (const auto& k : e.kids) x.push_back(value(k, v));
            const auto& f = e.target.name;
            if (f == "max" && x.size() == 2) return std::max(x[0], x[1]);
            if (f == "min" && x.size() == 2) return std::min(x[0], x[1]);
            if (f == "abs" && x.size() == 1) return std::abs(x[0]);
            if (f == "sqrt" && x.size() == 1) return x[0] < 0 ? nan : std::sqrt(x[0]);
            return nan;
        }
    }
    return nan;
}
bool constant(const Expr& e) {
    if (e.kind == Expr::Kind::target) return false;
    for (const auto& k : e.kids)
        if (!constant(k)) return false;
    return true;
}
}  // namespace

bool holds(const Cond& c, const std::map<std::string, double>& v) {
    switch (c.kind) {
        case Cond::Kind::tt: return true;
        case Cond::Kind::ff: return false;
        case Cond::Kind::negation: return !holds(c.kids[0], v);
        case Cond::Kind::conjunction:
            for (const auto& k : c.kids)
                if (!holds(k, v)) return false;
            return true;
        case Cond::Kind::disjunction:
            for (const auto& k : c.kids)
                if (holds(k, v)) return true;
            return false;
        case Cond::Kind::member: {
            const double x = value(c.sides[0], v);
            if (std::isnan(x)) return false;
            return c.range.contains(mdf::Number(x));
        }
        case Cond::Kind::compare: {
            const double a = value(c.sides[0], v), b = value(c.sides[1], v);
            if (std::isnan(a) || std::isnan(b)) return false;
            if (c.op == "<") return a < b;
            if (c.op == "<=") return a <= b;
            if (c.op == "==") return a == b;
            if (c.op == "!=") return a != b;
            if (c.op == ">=") return a >= b;
            return a > b;
        }
    }
    return false;
}

namespace {
/// The constants each variable is compared with (the borders of its atoms).
void borders(const Cond& c, std::map<std::string, std::set<double>>& out) {
    for (const auto& k : c.kids) borders(k, out);
    auto vars = [&](const Expr& e, auto&& self) -> void {
        if (e.kind == Expr::Kind::target) out[e.target.to_string()];
        for (const auto& k : e.kids) self(k, self);
    };
    for (const auto& s : c.sides) vars(s, vars);
    if (c.kind == Cond::Kind::member && c.sides[0].kind == Expr::Kind::target) {
        auto& b = out[c.sides[0].target.to_string()];
        if (c.range.lo().finite()) b.insert(c.range.lo().value.to_double());
        if (c.range.hi().finite()) b.insert(c.range.hi().value.to_double());
    }
    if (c.kind == Cond::Kind::compare)
        for (int i = 0; i < 2; ++i)
            if (c.sides[i].kind == Expr::Kind::target && constant(c.sides[1 - i]))
                out[c.sides[i].target.to_string()].insert(value(c.sides[1 - i], {}));
}

/// Whether the variable is part of the activity's payload: the parameters of the function called
/// (S.f.x for call S.f, any S.… for call S), the variables of an event or action named so.
bool owns(const ActionSpec& a, const std::string& v) {
    std::string e;
    switch (a.kind) {
        case ActionSpec::Kind::together:
            for (const auto& p : a.parts)
                if (owns(p, v)) return true;
            return false;
        case ActionSpec::Kind::call:
        case ActionSpec::Kind::ret: e = a.text; break;
        case ActionSpec::Kind::link: e = a.to; break;
        case ActionSpec::Kind::event:
        case ActionSpec::Kind::action: e = a.text; break;
    }
    return v.rfind(e + ".", 0) == 0;
}

std::string representative(const ActionSpec& a) {
    auto fn = [](const std::string& e) { return e.find('.') == std::string::npos ? e + ".?" : e; };
    switch (a.kind) {
        case ActionSpec::Kind::together: {
            std::string s;
            for (const auto& p : a.parts) s += (s.empty() ? "" : constituent_separator()) + representative(p);
            return s;
        }
        case ActionSpec::Kind::event: return "@" + a.text;
        case ActionSpec::Kind::call: return "τ⟨call:" + fn(a.text) + "⟩";
        case ActionSpec::Kind::ret: return "τ⟨ret:" + fn(a.text) + "⟩";
        case ActionSpec::Kind::link: return "τ⟨call:" + fn(a.to) + "⟩ @link:" + a.text + "->" + fn(a.to);
        case ActionSpec::Kind::action: return a.text;
    }
    return "τ";
}
}  // namespace

std::vector<Letter> representative_letters(const Alphabet& a, bool polyadic) {
    // the labels
    std::vector<std::string> labels;
    for (const auto& s : a.activities) {
        const auto l = representative(s);
        if (std::find(labels.begin(), labels.end(), l) == labels.end()) labels.push_back(l);
    }
    const std::size_t singles = labels.size();
    if (polyadic)  // pairs of constituents (checked below for write conflicts)
        for (std::size_t i = 0; i < singles; ++i)
            for (std::size_t j = i + 1; j < singles; ++j)
                if (labels[i].find(constituent_separator()) == std::string::npos &&
                    labels[j].find(constituent_separator()) == std::string::npos)
                    labels.push_back(labels[i] + constituent_separator() + labels[j]);
    labels.push_back("τ");  // a step that is none of the activities
    // each condition: its variables, and its convex pieces (true / false); nullopt: not linear
    const std::size_t k = a.conditions.size();
    std::vector<std::set<std::string>> vars_of(k);
    std::vector<std::optional<std::vector<poly::Polyhedron>>> yes(k), no(k);
    for (std::size_t i = 0; i < k; ++i) {
        std::map<std::string, std::set<double>> v;
        borders(a.conditions[i], v);
        for (const auto& [x, cs] : v) vars_of[i].insert(x);
        yes[i] = poly::pieces(a.conditions[i], true);
        no[i] = poly::pieces(a.conditions[i], false);
    }
    std::vector<Letter> out;
    for (const auto& l : labels) {
        Letter base;
        base.label = l;
        for (const auto& s : a.activities) base.matched.push_back(s.matches(l));
        bool activity = false;
        for (char m : base.matched) activity = activity || m;
        // the conditions describing the step: those on its activities, and those on any step
        std::vector<std::size_t> relevant;
        for (std::size_t i = 0; i < k; ++i) {
            bool on_it = false, on_any = false;
            for (std::size_t act : a.attached[i]) {
                if (act == SIZE_MAX) on_any = true;
                else if (base.matched[act]) on_it = true;
            }
            if (on_it || on_any) relevant.push_back(i);
            // the payload, what the step writes: the variables of its activities (call S.f: S.f.*) in
            // the conditions on them; the others (another event's payload: a correlation) are read.
            // A step of no activity writes the variables owned by no activity (the global state).
            for (const auto& v : vars_of[i]) {
                if (on_it) {
                    for (std::size_t act = 0; act < a.activities.size(); ++act)
                        if (base.matched[act] && owns(a.activities[act], v)) base.writes.insert(v);
                    if (!base.writes.contains(v)) base.reads.insert(v);
                } else if (!activity && on_any) {
                    bool owned = false;
                    for (const auto& act : a.activities) owned = owned || owns(act, v);
                    if (!owned) base.writes.insert(v);
                }
            }
        }
        if (relevant.size() > 12) throw std::runtime_error("more than 12 data conditions describe one step");
        // a pair whose constituents write the same variable cannot happen together
        if (const auto at = l.find(constituent_separator()); at != std::string::npos) {
            const std::string l1 = l.substr(0, at), l2 = l.substr(at + constituent_separator().size());
            auto writes_of = [&](const std::string& one) {
                std::set<std::string> w;
                for (std::size_t i = 0; i < k; ++i)
                    for (std::size_t act : a.attached[i])
                        if (act != SIZE_MAX && a.activities[act].matches(one))
                            for (const auto& v : vars_of[i])
                                if (owns(a.activities[act], v)) w.insert(v);
                return w;
            };
            const auto w1 = writes_of(l1), w2 = writes_of(l2);
            bool conflict = false;
            for (const auto& v : w1) conflict = conflict || w2.contains(v);
            if (conflict) continue;
        }
        // every valuation of the relevant conditions, in convex pieces
        for (std::size_t mask = 0; mask < (std::size_t{1} << relevant.size()); ++mask) {
            std::vector<poly::Polyhedron> cells{poly::Polyhedron::top()};
            Letter x = base;
            x.valuation.assign(k, 0);
            for (std::size_t r = 0; r < relevant.size() && !cells.empty(); ++r) {
                const std::size_t i = relevant[r];
                const bool truth = (mask >> r) & 1;
                x.valuation[i] = truth;
                const auto& p = truth ? yes[i] : no[i];
                if (!p) continue;  // not linear: free
                std::vector<poly::Polyhedron> next;
                for (const auto& c : cells)
                    for (const auto& q : *p) {
                        auto m = c.meet(q);
                        if (!m.empty()) next.push_back(std::move(m));
                    }
                cells = std::move(next);
            }
            for (const auto& c : cells) {
                Letter y = x;
                y.cell = c;
                if (auto pt = c.point())
                    for (const auto& v : y.writes)
                        if (pt->contains(v)) y.payload[v] = pt->at(v).to_double();
                out.push_back(std::move(y));
            }
        }
    }
    return out;
}

// ================================================================ the graph (progression)

namespace {

struct Progress {
    const Env& env;
    const Alphabet& a;
    std::map<std::string, std::vector<std::size_t>> acts_of;  // a modality's activities, by its key

    std::vector<std::size_t> acts(const Hml& h) {
        std::vector<std::size_t> out;
        for (const auto& s : h.actions) out.push_back(a.activity(s));
        return out;
    }
    bool match(const Hml& h, const Letter& l) {
        if (h.any) return true;
        bool in = false;
        for (std::size_t i : acts(h)) in = in || l.matched[i];
        return h.complement ? !in : in;
    }

    /// Flattened, tt/ff absorbed, duplicates (by value) dropped, the parts in a canonical order
    /// (by hash; equal formulas hash alike, so a ∧ b and b ∧ a become the same formula).
    static Hml simplify(Hml h) {
        if (h.kind != Hml::Kind::conjunction && h.kind != Hml::Kind::disjunction) return h;
        const bool c = h.kind == Hml::Kind::conjunction;
        std::vector<Hml> parts;
        std::unordered_set<std::size_t> hashes;
        struct Add {
            Hml::Kind kind;
            bool c;
            std::vector<Hml>& parts;
            bool operator()(Hml&& k) const {  // false: absorbed
                if (k.kind == kind) {
                    for (auto& kk : k.kids)
                        if (!(*this)(std::move(kk))) return false;
                    return true;
                }
                if (k.kind == (c ? Hml::Kind::ff : Hml::Kind::tt)) return false;
                if (k.kind == (c ? Hml::Kind::tt : Hml::Kind::ff)) return true;
                parts.push_back(std::move(k));
                return true;
            }
        };
        const Add add{h.kind, c, parts};
        for (auto& k : h.kids)
            if (!add(std::move(k))) return c ? h_ff() : h_tt();
        std::vector<std::pair<std::size_t, std::size_t>> order;  // (hash, position)
        order.reserve(parts.size());
        for (std::size_t i = 0; i < parts.size(); ++i) order.emplace_back(fl::hash(parts[i]), i);
        std::sort(order.begin(), order.end());
        // which to keep: the first of each equal run (an equal one has the same hash, so it is
        // among the previous ones of the same hash); decided before any is moved
        std::vector<char> keep(order.size(), 1);
        for (std::size_t i = 0; i < order.size(); ++i)
            for (std::size_t j = i; keep[i] && j-- > 0 && order[j].first == order[i].first;)
                if (keep[j] && parts[order[j].second] == parts[order[i].second]) keep[i] = 0;
        Hml out{h.kind, false, {}, {}, {}};
        for (std::size_t i = 0; i < order.size(); ++i)
            if (keep[i]) out.kids.push_back(std::move(parts[order[i].second]));
        if (out.kids.empty()) return c ? h_tt() : h_ff();
        if (out.kids.size() == 1) return std::move(out.kids.front());
        return out;
    }

    /// The formula at a configuration with the data `val`: variables unfolded
    /// and data conditions decided up to the modalities.
    Hml now(Hml h, const std::vector<char>* val, std::vector<std::string>& unfolding) {
        switch (h.kind) {
            case Hml::Kind::data: {
                if (!val) throw std::invalid_argument("data");
                return (*val)[a.condition(h.data)] ? h_tt() : h_ff();
            }
            case Hml::Kind::var: {
                auto it = env.defs.find(h.name);
                if (it == env.defs.end()) throw std::invalid_argument("unknown variable " + h.name);
                if (std::find(unfolding.begin(), unfolding.end(), h.name) != unfolding.end())
                    throw std::invalid_argument("the variable " + h.name + " refers to itself outside a modality");
                unfolding.push_back(h.name);
                Hml out = now(it->second.body, val, unfolding);
                unfolding.pop_back();
                return out;
            }
            case Hml::Kind::conjunction:
            case Hml::Kind::disjunction: {
                for (auto& k : h.kids) k = now(std::move(k), val, unfolding);
                return simplify(std::move(h));
            }
            default: return h;  // tt, ff, diamond, box
        }
    }
    Hml step(const Hml& h, const Letter& l) {
        switch (h.kind) {
            case Hml::Kind::diamond: return match(h, l) ? h.kids[0] : h_ff();
            case Hml::Kind::box: return match(h, l) ? h.kids[0] : h_tt();
            case Hml::Kind::conjunction:
            case Hml::Kind::disjunction: {
                Hml out{h.kind, false, {}, {}, {}};
                for (const auto& k : h.kids) out.kids.push_back(step(k, l));
                return out;
            }
            default: return h;
        }
    }
    static bool end(const Hml& h) {
        switch (h.kind) {
            case Hml::Kind::tt: return true;
            case Hml::Kind::ff: return false;
            case Hml::Kind::diamond: return false;
            case Hml::Kind::box: return true;
            case Hml::Kind::conjunction:
                for (const auto& k : h.kids)
                    if (!end(k)) return false;
                return true;
            case Hml::Kind::disjunction:
                for (const auto& k : h.kids)
                    if (end(k)) return true;
                return false;
            default: return false;
        }
    }
};

}  // namespace

std::size_t Graph::edge_count() const {
    std::size_t n = 0;
    for (const auto& e : edges) n += e.size();
    return n;
}

Graph build(const Hml& expanded, const Env& env, const Alphabet& a, std::vector<Letter> letters, std::size_t max_states) {
    Progress pr{env, a, {}};
    // the polyhedra, interned (hash-consed): a state refers to its polyhedron by number, and equal
    // polyhedra (canonical after normalisation) have the same number
    std::vector<poly::Polyhedron> polys;
    std::unordered_multimap<std::size_t, std::size_t> poly_index;
    auto intern = [&](poly::Polyhedron p) {
        const std::size_t h = p.hash();
        for (auto [it, end] = poly_index.equal_range(h); it != end; ++it)
            if (polys[it->second] == p) return it->second;
        poly_index.emplace(h, polys.size());
        polys.push_back(std::move(p));
        return polys.size() - 1;
    };
    const std::size_t top = intern(poly::Polyhedron::top());
    // a state: the formula still to satisfy (and its hash), and (when generating) the polyhedron of
    // the data, by number
    struct S {
        Hml f;
        std::size_t fh = 0;
        std::size_t pid = 0;
        bool start = false;
    };
    std::vector<S> st;
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> edges;
    // the states by value: (formula, polyhedron), or the start; by hash, compared structurally
    std::unordered_multimap<std::size_t, std::size_t> index;
    auto state = [&](const Hml& f, std::size_t fh, std::size_t pid, bool start = false) {
        const std::size_t key = start ? 0x5a17 : fh * 31 + pid;
        for (auto [it, end] = index.equal_range(key); it != end; ++it) {
            const S& y = st[it->second];
            if (y.start == start && (start || (y.pid == pid && y.fh == fh && y.f == f))) return std::make_pair(it->second, false);
        }
        if (st.size() >= max_states)
            throw std::runtime_error("the graph of the specification exceeds " + std::to_string(max_states) + " states");
        index.emplace(key, st.size());
        st.push_back(S{f, fh, pid, start});
        edges.emplace_back();
        return std::make_pair(st.size() - 1, true);
    };
    const bool data = std::any_of(letters.begin(), letters.end(), [](const Letter& l) { return l.cell.has_value(); });
    std::set<std::string> all_vars;
    for (const auto& l : letters) all_vars.insert(l.writes.begin(), l.writes.end());
    for (const auto& c : a.conditions) {
        std::map<std::string, std::set<double>> v;
        borders(c, v);
        for (const auto& [x, cs] : v) all_vars.insert(x);
    }
    auto step_data = [&](const poly::Polyhedron& p, const Letter& l) {
        return l.cell ? poly::post(p, l.writes, *l.cell) : p;
    };
    // the data step of letter i from polyhedron pid, computed once: the polyhedron after it, by
    // number, or SIZE_MAX when empty (the data cannot be so)
    std::unordered_map<std::uint64_t, std::size_t> posts;
    auto post_of = [&](std::size_t pid, std::size_t i) {
        if (!letters[i].cell) return pid;
        const std::uint64_t k = static_cast<std::uint64_t>(pid) * letters.size() + i;
        if (auto it = posts.find(k); it != posts.end()) return it->second;
        poly::Polyhedron p = step_data(polys[pid], letters[i]);
        const std::size_t r = p.empty() ? SIZE_MAX : intern(std::move(p));
        posts.emplace(k, r);
        return r;
    };
    // the letters by signature: the formula's step depends only on the activities a letter matches
    // and its valuation (not on its cell), so it is computed once per signature
    std::vector<std::size_t> sig(letters.size()), sig_rep;
    {
        std::unordered_multimap<std::size_t, std::size_t> by;
        for (std::size_t i = 0; i < letters.size(); ++i) {
            std::size_t h = 0;
            for (char c : letters[i].matched) h = h * 3 + static_cast<unsigned char>(c);
            for (char c : letters[i].valuation) h = h * 3 + static_cast<unsigned char>(c) + 7;
            std::size_t found = SIZE_MAX;
            for (auto [it, end] = by.equal_range(h); it != end && found == SIZE_MAX; ++it) {
                const Letter& r = letters[sig_rep[it->second]];
                if (r.matched == letters[i].matched && r.valuation == letters[i].valuation) found = it->second;
            }
            if (found == SIZE_MAX) {
                found = sig_rep.size();
                sig_rep.push_back(i);
                by.emplace(h, found);
            }
            sig[i] = found;
        }
    }
    std::vector<std::string> unfolding;
    std::deque<std::size_t> todo;
    std::size_t initial;
    std::vector<Letter> all = letters;
    bool start_data = false;
    try {
        Hml f0 = pr.now(expanded, nullptr, unfolding);
        initial = state(f0, fl::hash(f0), top).first;
        todo.push_back(initial);
    } catch (const std::invalid_argument& e) {
        if (std::string(e.what()) != "data") throw;
        start_data = true;
    }
    if (start_data) {
        // a virtual first step, "@start", carrying the first configuration: it writes every variable
        initial = state(h_tt(), 0, top, true).first;
        std::vector<const Letter*> seen;  // (by valuation and cell)
        for (const auto& l : letters) {
            bool activity = false;
            for (char m : l.matched) activity = activity || m;
            if (data ? activity : false) continue;  // generating: the valuations of a step of no activity
            if (std::any_of(seen.begin(), seen.end(), [&](const Letter* o) { return o->valuation == l.valuation && o->cell == l.cell; }))
                continue;
            seen.push_back(&l);
            Letter s0 = l;
            s0.label = "@start";
            std::fill(s0.matched.begin(), s0.matched.end(), 0);
            s0.writes = all_vars;
            unfolding.clear();
            auto p = step_data(poly::Polyhedron::top(), s0);
            Hml f0 = pr.now(expanded, &s0.valuation, unfolding);
            all.push_back(std::move(s0));
            if (p.empty()) continue;
            const auto [d, fresh] = state(f0, fl::hash(f0), intern(std::move(p)));
            edges[initial].emplace_back(all.size() - 1, d);
            if (fresh) todo.push_back(d);
        }
    }
    std::set<std::size_t> done;
    std::vector<char> computed(sig_rep.size());
    std::vector<Hml> next(sig_rep.size());
    std::vector<std::size_t> next_h(sig_rep.size());
    while (!todo.empty()) {
        const std::size_t q = todo.front();
        todo.pop_front();
        if (!done.insert(q).second) continue;
        if (st[q].f.kind == Hml::Kind::ff) continue;  // dead
        const Hml f = st[q].f;  // (st grows below)
        const std::size_t pid = st[q].pid;
        std::fill(computed.begin(), computed.end(), 0);
        for (std::size_t i = 0; i < letters.size(); ++i) {
            const std::size_t g = sig[i];
            if (!computed[g]) {
                unfolding.clear();
                const Letter& r = letters[sig_rep[g]];
                next[g] = pr.now(pr.step(f, r), &r.valuation, unfolding);
                next_h[g] = next[g].kind == Hml::Kind::ff ? 0 : fl::hash(next[g]);
                computed[g] = 1;
            }
            if (next[g].kind == Hml::Kind::ff) continue;  // a step that violates
            const std::size_t p = post_of(pid, i);
            if (p == SIZE_MAX) continue;  // the data cannot be so
            const auto [d, fresh] = state(next[g], next_h[g], p);
            edges[q].emplace_back(i, d);
            if (fresh) todo.push_back(d);
        }
    }
    // accepting, then pruning the states from which no accepting one is reachable
    const std::size_t n = st.size();
    std::vector<char> acc(n, 0), live(n, 0);
    for (std::size_t q = 0; q < n; ++q) acc[q] = !st[q].start && Progress::end(st[q].f);
    std::vector<std::vector<std::size_t>> pred(n);
    for (std::size_t q = 0; q < n; ++q)
        for (const auto& [l, d] : edges[q]) pred[d].push_back(q);
    std::deque<std::size_t> back;
    for (std::size_t q = 0; q < n; ++q)
        if (acc[q]) {
            live[q] = 1;
            back.push_back(q);
        }
    while (!back.empty()) {
        const auto q = back.front();
        back.pop_front();
        for (std::size_t p : pred[q])
            if (!live[p]) {
                live[p] = 1;
                back.push_back(p);
            }
    }
    Graph out;
    out.letters = std::move(all);
    if (!live[initial]) {  // unsatisfiable: nothing left
        out.pruned = n;
        return out;
    }
    std::vector<std::size_t> renumber(n, SIZE_MAX);
    for (std::size_t q = 0; q < n; ++q)
        if (live[q]) {
            renumber[q] = out.states.size();
            out.states.push_back(st[q].start ? "<start>" : st[q].f.to_string() + (data ? " | " + polys[st[q].pid].key() : ""));
            out.accepting.push_back(acc[q]);
        }
    out.pruned = n - out.states.size();
    out.edges.resize(out.states.size());
    for (std::size_t q = 0; q < n; ++q)
        if (live[q])
            for (const auto& [l, d] : edges[q])
                if (live[d]) out.edges[renumber[q]].emplace_back(l, renumber[d]);
    out.initial = renumber[initial];
    return out;
}

bool consistent(const Graph& g, const std::vector<std::size_t>& trace) {
    // as witness: a fresh copy of a variable at each write, the steps' pieces over the current copies
    std::map<std::string, std::size_t> version;
    std::vector<poly::Constraint> all;
    for (std::size_t i : trace) {
        const Letter& l = g.letters.at(i);
        for (const auto& v : l.writes) ++version[v];
        if (!l.cell) continue;
        for (const auto& c : l.cell->constraints()) {
            poly::Constraint r{poly::Linear{{}, c.e.constant}, c.strict};
            for (const auto& [x, a] : c.e.coef) r.e.coef[x + "#" + std::to_string(version[x])] = a;
            all.push_back(r);
        }
    }
    return !poly::Polyhedron(all).empty();
}

std::vector<std::map<std::string, double>> witness(const Graph& g, const std::vector<std::size_t>& trace) {
    // rename: each write makes a fresh copy of the variable; the steps' pieces over the current copies
    std::map<std::string, std::size_t> version;
    auto name = [&](const std::string& v) { return v + "#" + std::to_string(version[v]); };
    std::vector<poly::Constraint> all;
    std::vector<std::map<std::string, std::string>> written(trace.size());
    for (std::size_t i = 0; i < trace.size(); ++i) {
        const Letter& l = g.letters.at(trace[i]);
        for (const auto& v : l.writes) {
            ++version[v];
            written[i][v] = name(v);
        }
        for (const auto& v : l.reads)
            if (!l.writes.contains(v)) written[i][v] = name(v);  // shown: the value it is correlated with
        if (!l.cell) continue;
        for (const auto& c : l.cell->constraints()) {
            poly::Constraint r{poly::Linear{{}, c.e.constant}, c.strict};
            for (const auto& [x, a] : c.e.coef) r.e.coef[name(x)] = a;
            all.push_back(r);
        }
    }
    std::vector<std::map<std::string, double>> out(trace.size());
    const poly::Polyhedron p(all);
    const auto pt = p.point();
    if (!pt) return out;  // cannot happen on a path of the graph (its polyhedra are exact)
    for (std::size_t i = 0; i < trace.size(); ++i)
        for (const auto& [v, n] : written[i]) {
            auto it = pt->find(n);
            // a write no constraint mentions: any value (the step's own witness)
            const auto& l = g.letters.at(trace[i]);
            if (it != pt->end()) out[i][v] = it->second.to_double();
            else if (l.payload.contains(v)) out[i][v] = l.payload.at(v);
        }
    return out;
}

// ================================================================ traces (BoundedBFS, FastDepthGT)

namespace {

/// The change-making problem: the fewest coins (circuit lengths) summing to n; empty if none.
std::vector<std::pair<std::size_t, std::size_t>> change(const std::vector<std::size_t>& coins, std::size_t n) {
    const std::size_t inf = SIZE_MAX / 2;
    std::vector<std::size_t> best(n + 1, inf), last(n + 1, 0);
    best[0] = 0;
    for (std::size_t r = 1; r <= n; ++r)
        for (std::size_t c : coins)
            if (c && c <= r && best[r - c] + 1 < best[r]) {
                best[r] = best[r - c] + 1;
                last[r] = c;
            }
    std::vector<std::pair<std::size_t, std::size_t>> out;
    if (best[n] >= inf) return out;
    std::map<std::size_t, std::size_t> times;
    for (std::size_t r = n; r > 0; r -= last[r]) ++times[last[r]];
    for (const auto& [c, t] : times) out.emplace_back(c, t);
    return out;
}

}  // namespace

std::vector<std::vector<std::size_t>> traces(const Graph& g, std::size_t n, std::size_t min, std::size_t max) {
    std::vector<std::vector<std::size_t>> out;
    std::set<std::vector<std::size_t>> seen;
    if (g.empty() || n == 0) return out;
    auto emit = [&](const std::vector<std::size_t>& t) {
        if (out.size() < n && seen.insert(t).second) out.push_back(t);
    };
    // BoundedBFS: a trie of distinct prefixes, level by level
    struct Node {
        std::size_t state, parent, letter, depth;
    };
    std::vector<Node> trie{{g.initial, SIZE_MAX, SIZE_MAX, 0}};
    auto path = [&](std::size_t t) {
        std::vector<std::size_t> p;
        for (; trie[t].parent != SIZE_MAX; t = trie[t].parent) p.push_back(trie[t].letter);
        std::reverse(p.begin(), p.end());
        return p;
    };
    std::deque<std::size_t> q{0};
    std::size_t level = 0;
    std::vector<std::size_t> frontier;  // trie nodes at the deepest level
    std::set<std::size_t> frontier_states;
    while (!q.empty() && out.size() < n) {
        const std::size_t t = q.front();
        q.pop_front();
        if (trie[t].depth > level) {
            level = trie[t].depth;
            frontier.clear();
            frontier_states.clear();
        }
        frontier.push_back(t);
        frontier_states.insert(trie[t].state);
        if (frontier_states.size() == n - out.size() + 1) break;
        if (g.accepting[trie[t].state] && trie[t].depth >= min && trie[t].depth <= max) emit(path(t));
        if (trie[t].depth < max && trie.size() < 200000)
            for (const auto& [l, d] : g.edges[trie[t].state]) {
                trie.push_back({d, t, l, trie[t].depth + 1});
                q.push_back(trie.size() - 1);
            }
    }
    if (out.size() >= n) return out;
    // FastDepthGT: from the deepest prefixes, simple paths to the accepting states, padded with circuits
    // SomeCycles: the circuits closed by the back edges of a DFS
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> cycles;  // (letter, state) steps
    {
        std::vector<int> color(g.states.size(), 0);
        std::vector<std::pair<std::size_t, std::size_t>> stack;  // (letter into, state)
        std::function<void(std::size_t)> dfs = [&](std::size_t v) {
            color[v] = 1;
            for (const auto& [l, d] : g.edges[v]) {
                if (color[d] == 1) {  // a back edge: the circuit d … v d
                    std::vector<std::pair<std::size_t, std::size_t>> c;
                    std::size_t i = stack.size();
                    while (i > 0 && stack[i - 1].second != d) --i;
                    for (std::size_t k = i; k < stack.size(); ++k) c.push_back(stack[k]);
                    c.emplace_back(l, d);
                    if (d == v) c = {{l, d}};
                    cycles.push_back(c);
                } else if (color[d] == 0) {
                    stack.emplace_back(l, d);
                    dfs(d);
                    stack.pop_back();
                }
            }
            color[v] = 2;
        };
        stack.emplace_back(SIZE_MAX, g.initial);
        dfs(g.initial);
    }
    auto circuit_at = [&](std::size_t state) {  // circuits through a state, rotated to start there
        std::vector<std::vector<std::size_t>> out_;
        for (const auto& c : cycles)
            for (std::size_t i = 0; i < c.size(); ++i)
                if (c[(i + c.size() - 1) % c.size()].second == state) {
                    std::vector<std::size_t> letters;
                    for (std::size_t k = 0; k < c.size(); ++k) letters.push_back(c[(i + k) % c.size()].first);
                    out_.push_back(letters);
                    break;
                }
        return out_;
    };
    for (std::size_t t : frontier) {
        if (out.size() >= n) break;
        const std::size_t h = trie[t].depth;
        const auto prefix = path(t);
        // AllPaths from the prefix's state to the accepting states, of length ≤ max - h
        std::vector<std::size_t> letters, states{trie[t].state};
        std::vector<char> on(g.states.size(), 0);
        on[trie[t].state] = 1;
        std::function<void(std::size_t)> all = [&](std::size_t v) {
            if (out.size() >= n) return;
            if (g.accepting[v]) {
                std::vector<std::size_t> tr = prefix;
                tr.insert(tr.end(), letters.begin(), letters.end());
                if (tr.size() >= min && tr.size() <= max) {
                    emit(tr);
                } else if (tr.size() < min) {
                    // pad with circuits through a state of the path (MinCoinChange)
                    for (std::size_t k = 0; k < states.size() && out.size() < n; ++k) {
                        const auto cs = circuit_at(states[k]);
                        if (cs.empty()) continue;
                        std::vector<std::size_t> coins;
                        for (const auto& c : cs) coins.push_back(c.size());
                        for (std::size_t j = min; j <= max; ++j) {
                            const auto sol = change(coins, j - tr.size());
                            if (sol.empty()) continue;
                            std::vector<std::size_t> padded(prefix);
                            padded.insert(padded.end(), letters.begin(), letters.begin() + static_cast<long>(k));
                            for (const auto& [len, times] : sol)
                                for (const auto& c : cs)
                                    if (c.size() == len) {
                                        for (std::size_t r = 0; r < times; ++r) padded.insert(padded.end(), c.begin(), c.end());
                                        break;
                                    }
                            padded.insert(padded.end(), letters.begin() + static_cast<long>(k), letters.end());
                            emit(padded);
                            break;
                        }
                    }
                }
            }
            if (h + letters.size() >= max) return;
            for (const auto& [l, d] : g.edges[v])
                if (!on[d]) {
                    on[d] = 1;
                    letters.push_back(l);
                    states.push_back(d);
                    all(d);
                    states.pop_back();
                    letters.pop_back();
                    on[d] = 0;
                }
        };
        all(trie[t].state);
    }
    return out;
}

}  // namespace spec::declare
