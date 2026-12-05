// formallogic -- the Reducer (spec/reducer.hpp).
// GNU GPL v3 or later (see COPYING).
#include "spec/reducer.hpp"

#include <algorithm>
#include <deque>
#include <functional>
#include <set>
#include <sstream>
#include <stdexcept>

#include "spec/bitprecise.hpp"
#include "spec/declare.hpp"
#include "spec/polyhedra.hpp"

namespace spec::reducer {

using ltlf::Ltl;
using K = Ltl::K;
constexpr std::size_t none = static_cast<std::size_t>(-1);

std::string Atom::to_string() const {
    if (state) return "{ " + spec::to_string(*where) + " }";
    return action.to_string() + (where ? " where { " + spec::to_string(*where) + " }" : "");
}

namespace {

Cond negation(const Cond& c) { return Cond{Cond::Kind::negation, "", {}, {}, {c}}; }
Cond conjunction(const std::vector<Cond>& cs) {
    if (cs.size() == 1) return cs[0];
    return Cond{Cond::Kind::conjunction, "", {}, {}, cs};
}

// ---------------------------------------------------------------- the theory

/// "S.f" is named by "S.f" and by the service "S".
bool names(const std::string& endpoint, const std::string& spec) {
    return endpoint == spec || (spec.find('.') == std::string::npos && endpoint.rfind(spec + ".", 0) == 0);
}

struct Theory {
    const std::vector<Atom>& atoms;
    const Options& o;
    std::vector<poly::Constraint> range;
    std::map<std::pair<std::size_t, std::size_t>, bool> compat, impl;
    std::map<std::pair<bool, std::string>, std::optional<std::vector<poly::Polyhedron>>> piece_memo;
    std::map<std::pair<std::string, std::string>, bool> jointly_memo, entails_memo;
    std::map<std::size_t, bool> sat_memo;
    std::size_t questions = 0;
    static std::string key(const std::optional<Cond>& c) { return c ? spec::to_string(*c) : std::string("tt"); }

    Theory(const std::vector<Atom>& a, const Options& opt) : atoms(a), o(opt) {
        for (const auto& [x, r] : o.ranges) {
            if (r.lo().finite()) range.push_back({poly::Linear{{{x, poly::Q(-1)}}, r.lo().value}, r.lo().open});
            if (r.hi().finite()) range.push_back({poly::Linear{{{x, poly::Q(1)}}, -r.hi().value}, r.hi().open});
        }
    }

    /// α: the interval abstraction of a polyhedron (its constraints on one variable each); the
    /// abstraction of the Galois connection between sets of stores and boxes, an over-approximation.
    static poly::Polyhedron box(const poly::Polyhedron& p) {
        if (p.empty()) return poly::Polyhedron::bottom();
        std::vector<poly::Constraint> out;
        for (const auto& c : p.constraints())
            if (c.e.coef.size() <= 1) out.push_back(c);
        return poly::Polyhedron(out);
    }
    static bool is_box(const poly::Polyhedron& p) {
        return std::all_of(p.constraints().begin(), p.constraints().end(), [](const auto& c) { return c.e.coef.size() <= 1; });
    }

    /// the pieces of a condition (or of its negation), within the ranges; nullopt: not linear
    std::optional<std::vector<poly::Polyhedron>> pieces(const std::optional<Cond>& c, bool positive) {
        const auto k = std::make_pair(positive, key(c));
        if (auto it = piece_memo.find(k); it != piece_memo.end()) return it->second;
        return piece_memo[k] = compute_pieces(c, positive);
    }
    std::optional<std::vector<poly::Polyhedron>> compute_pieces(const std::optional<Cond>& c, bool positive) {
        if (!c) {
            if (positive) return std::vector<poly::Polyhedron>{poly::Polyhedron(range)};
            return std::vector<poly::Polyhedron>{};
        }
        auto ps = poly::pieces(*c, positive);
        if (!ps) return std::nullopt;
        std::vector<poly::Polyhedron> out;
        for (const auto& p : *ps) {
            poly::Polyhedron q = p.meet(poly::Polyhedron(range));
            if (o.intervals) q = box(q);
            if (!q.empty()) out.push_back(std::move(q));
        }
        return out;
    }

    /// some configuration satisfies both (unknown: yes -- the rules that need "no" then do not fire)
    bool jointly(const std::optional<Cond>& a, const std::optional<Cond>& b) {
        auto k = std::make_pair(key(a), key(b));
        if (k.first > k.second) std::swap(k.first, k.second);
        if (auto it = jointly_memo.find(k); it != jointly_memo.end()) return it->second;
        return jointly_memo[k] = compute_jointly(a, b);
    }
    bool compute_jointly(const std::optional<Cond>& a, const std::optional<Cond>& b) {
        ++questions;
        const auto pa = pieces(a, true), pb = pieces(b, true);
        if (!pa || !pb) return true;
        for (const auto& p : *pa)
            for (const auto& q : *pb)
                if (!p.meet(q).empty()) return true;
        return false;
    }
    /// every configuration (within the ranges) satisfying a satisfies b (unknown: no)
    bool entails(const std::optional<Cond>& a, const std::optional<Cond>& b) {
        if (!b) return true;
        const auto k = std::make_pair(key(a), key(b));
        if (auto it = entails_memo.find(k); it != entails_memo.end()) return it->second;
        return entails_memo[k] = compute_entails(a, b);
    }
    bool compute_entails(const std::optional<Cond>& a, const std::optional<Cond>& b) {
        ++questions;
        const auto pa = pieces(a, true), nb = pieces(b, false);
        if (!pa || !nb) return false;
        if (o.intervals)  // sound only when ¬b is itself a union of boxes (α(a) ⊇ a)
            for (const auto& q : *nb)
                if (!is_box(q)) return false;
        for (const auto& p : *pa)
            for (const auto& q : *nb)
                if (!p.meet(q).empty()) return false;
        return true;
    }

    /// one step may match both (the non-simultaneity axiom: one activity per step, unless polyadic)
    bool actions_together(const ActionSpec& a, const ActionSpec& b) const {
        if (o.polyadic) return true;
        if (a.kind != b.kind) return true;  // a call and an event, say: the label may carry both
        switch (a.kind) {
            case ActionSpec::Kind::event: return a.text == b.text;
            case ActionSpec::Kind::call:
            case ActionSpec::Kind::ret: return names(a.text, b.text) || names(b.text, a.text);
            default: return true;
        }
    }
    /// every step matching a matches b
    static bool action_within(const ActionSpec& a, const ActionSpec& b) {
        if (a.kind != b.kind) return false;
        switch (a.kind) {
            case ActionSpec::Kind::call:
            case ActionSpec::Kind::ret: return names(a.text, b.text);
            default: return a.to_string() == b.to_string();
        }
    }

    bool satisfiable(std::size_t i) {
        if (auto it = sat_memo.find(i); it != sat_memo.end()) return it->second;
        const auto ps = pieces(atoms[i].where, true);
        return sat_memo[i] = !ps || !ps->empty();
    }

    /// the two may hold at the same position
    bool compatible(std::size_t i, std::size_t j) {
        if (i > j) std::swap(i, j);
        auto it = compat.find({i, j});
        if (it != compat.end()) return it->second;
        const Atom &a = atoms[i], &b = atoms[j];
        bool r;
        if (i == j) r = satisfiable(i);
        else if (a.state != b.state) r = true;  // a configuration, and a step from it: independent
        else if (a.state) r = jointly(a.where, b.where);
        // Poly-DECLARE: any two steps may be constituents of one step, each with its own data, so
        // no rule may rest on two of them not sharing a step -- no short-circuit applies
        else if (o.polyadic) r = true;
        else r = actions_together(a.action, b.action) && jointly(a.where, b.where);
        return compat[{i, j}] = r;
    }
    /// wherever i holds, j holds
    bool implies(std::size_t i, std::size_t j) {
        if (i == j) return true;
        auto it = impl.find({i, j});
        if (it != impl.end()) return it->second;
        const Atom &a = atoms[i], &b = atoms[j];
        bool r = false;
        if (a.state == b.state && (a.state || action_within(a.action, b.action))) r = entails(a.where, b.where);
        return impl[{i, j}] = r;
    }
};

// ---------------------------------------------------------------- HML read on a run, as LTLf

enum class Reading { universal, existential, branching };
Reading worst(Reading a, Reading b) { return static_cast<int>(a) > static_cast<int>(b) ? a : b; }

struct Reader {
    std::vector<Atom>& atoms;
    bool polyadic = false;
    std::map<std::string, std::size_t> index;

    std::size_t atom(Atom a) {
        const std::string k = (a.state ? "S" : "A") + a.to_string();
        auto it = index.find(k);
        if (it != index.end()) return it->second;
        atoms.push_back(std::move(a));
        return index[k] = atoms.size() - 1;
    }
    std::size_t step(const ActionSpec& act, std::optional<Cond> where) {
        Atom a;
        a.action = act;
        a.where = std::move(where);
        return atom(std::move(a));
    }
    std::size_t state(const Cond& c) {
        Atom a;
        a.state = true;
        a.where = c;
        return atom(std::move(a));
    }

    /// how the formula reads on a run; nullopt: it cannot be read (an equation variable, …)
    static std::optional<Reading> reading(const Hml& h) {
        switch (h.kind) {
            case Hml::Kind::tt:
            case Hml::Kind::ff:
            case Hml::Kind::data:
            case Hml::Kind::declare: return Reading::universal;
            case Hml::Kind::var:
            case Hml::Kind::mu:
            case Hml::Kind::nu: return std::nullopt;
            case Hml::Kind::conjunction: {
                Reading r = Reading::universal;
                int existential = 0;
                for (const auto& k : h.kids) {
                    auto x = reading(k);
                    if (!x) return std::nullopt;
                    if (*x != Reading::universal) ++existential;
                    r = worst(r, *x);
                }
                // two existentials: each may choose its own path
                return existential > 1 ? Reading::branching : r;
            }
            case Hml::Kind::disjunction: {
                Reading r = Reading::universal;
                for (const auto& k : h.kids) {
                    auto x = reading(k);
                    if (!x) return std::nullopt;
                    r = worst(r, *x);
                }
                return r;
            }
            case Hml::Kind::diamond:
            case Hml::Kind::possibly: {
                if (h.complement) return std::nullopt;
                auto x = reading(h.kids[0]);
                if (!x) return std::nullopt;
                return *x == Reading::branching ? Reading::branching : Reading::existential;
            }
            case Hml::Kind::box:
            case Hml::Kind::always:
            case Hml::Kind::eventually: {
                if (h.complement) return std::nullopt;
                auto x = reading(h.kids[0]);
                if (!x) return std::nullopt;
                return *x == Reading::universal ? Reading::universal : Reading::branching;
            }
        }
        return std::nullopt;
    }

    Ltl read(const Hml& h) {
        switch (h.kind) {
            case Hml::Kind::tt: return ltlf::tt_();
            case Hml::Kind::ff: return ltlf::ff_();
            case Hml::Kind::data: return ltlf::prop(state(h.data));
            case Hml::Kind::conjunction:
            case Hml::Kind::disjunction: {
                Ltl out = read(h.kids[0]);
                for (std::size_t i = 1; i < h.kids.size(); ++i)
                    out = h.kind == Hml::Kind::conjunction ? ltlf::conj(out, read(h.kids[i])) : ltlf::disj(out, read(h.kids[i]));
                return out;
            }
            case Hml::Kind::always: return ltlf::G(read(h.kids[0]));
            case Hml::Kind::eventually:
            case Hml::Kind::possibly: return ltlf::F(read(h.kids[0]));
            case Hml::Kind::diamond: {
                if (h.any) return ltlf::next(read(h.kids[0]));
                // <a> φ: the step is a, and φ after it; the conditions on the configuration it leads
                // to become the step's `where` (Declare's argument)
                std::vector<Cond> where;
                std::vector<Hml> rest;
                const std::vector<Hml> parts = h.kids[0].kind == Hml::Kind::conjunction ? h.kids[0].kids : std::vector<Hml>{h.kids[0]};
                for (const auto& p : parts) {
                    if (p.kind == Hml::Kind::data) where.push_back(p.data);
                    else if (p.kind != Hml::Kind::tt) rest.push_back(p);
                }
                std::optional<Ltl> after;
                for (const auto& r : rest) after = after ? ltlf::conj(*after, read(r)) : read(r);
                std::optional<Ltl> out;
                for (const auto& a : h.actions) {
                    Ltl s = ltlf::prop(step(a, where.empty() ? std::nullopt : std::optional<Cond>(conjunction(where))));
                    if (after) s = ltlf::conj(s, ltlf::next(*after));
                    out = out ? ltlf::disj(*out, s) : s;
                }
                return *out;
            }
            case Hml::Kind::box: {
                if (h.any) return ltlf::wnext(read(h.kids[0]));
                std::optional<Ltl> out;
                for (const auto& a : h.actions) {
                    Ltl s;
                    if (h.kids[0].kind == Hml::Kind::ff) s = ltlf::nprop(step(a, std::nullopt));               // [a] ff: no a
                    else if (h.kids[0].kind == Hml::Kind::data) {  // [a]{c}: no a whose data is not c
                        const Cond& c = h.kids[0].data;
                        s = ltlf::nprop(step(a, c.kind == Cond::Kind::negation ? c.kids[0] : negation(c)));
                    }
                    else s = ltlf::disj(ltlf::nprop(step(a, std::nullopt)), ltlf::wnext(read(h.kids[0])));
                    out = out ? ltlf::conj(*out, s) : s;
                }
                return *out;
            }
            case Hml::Kind::declare: {
                std::vector<std::size_t> to;
                for (const auto& x : h.args) to.push_back(step(x.action, x.where));
                return ltlf::rename(ltlf::declare(h.name, h.count.value_or(1), polyadic), to);
            }
            default: throw std::logic_error("not read on a run");
        }
    }
};

// ---------------------------------------------------------------- LTLf, simplified

bool is_G(const Ltl& f) { return f.k == K::release && f.kids[0].k == K::ff; }
bool is_F(const Ltl& f) { return f.k == K::until && f.kids[0].k == K::tt; }

Ltl simplify(const Ltl& f, const std::function<int(std::size_t)>& truth) {
    switch (f.k) {
        case K::tt:
        case K::ff: return f;
        case K::prop:
        case K::nprop: {
            const int t = truth(f.p);  // 0: never holds (absent); else unknown
            if (t == 0) return f.k == K::prop ? ltlf::ff_() : ltlf::tt_();
            return f;
        }
        case K::conj: {
            Ltl a = simplify(f.kids[0], truth), b = simplify(f.kids[1], truth);
            if (a.k == K::ff || b.k == K::ff) return ltlf::ff_();
            if (a.k == K::tt) return b;
            if (b.k == K::tt) return a;
            if (a == b) return a;
            return ltlf::conj(a, b);
        }
        case K::disj: {
            Ltl a = simplify(f.kids[0], truth), b = simplify(f.kids[1], truth);
            if (a.k == K::tt || b.k == K::tt) return ltlf::tt_();
            if (a.k == K::ff) return b;
            if (b.k == K::ff) return a;
            if (a == b) return a;
            return ltlf::disj(a, b);
        }
        case K::next: {
            Ltl a = simplify(f.kids[0], truth);
            if (a.k == K::ff) return ltlf::ff_();  // X ff: false (and a next position exists ∧ ff)
            return ltlf::next(a);
        }
        case K::wnext: {
            Ltl a = simplify(f.kids[0], truth);
            if (a.k == K::tt) return ltlf::tt_();
            return ltlf::wnext(a);
        }
        case K::until: {  // a U b
            Ltl a = simplify(f.kids[0], truth), b = simplify(f.kids[1], truth);
            if (b.k == K::ff) return ltlf::ff_();
            if (b.k == K::tt) return ltlf::tt_();
            if (a.k == K::ff) return b;
            return ltlf::until(a, b);
        }
        case K::release: {  // a R b
            Ltl a = simplify(f.kids[0], truth), b = simplify(f.kids[1], truth);
            if (b.k == K::tt) return ltlf::tt_();
            if (b.k == K::ff) return ltlf::ff_();
            if (a.k == K::tt) return b;
            return ltlf::release(a, b);
        }
    }
    return f;
}

void conjuncts(const Ltl& f, std::vector<Ltl>& out) {
    if (f.k == K::conj) {
        conjuncts(f.kids[0], out);
        conjuncts(f.kids[1], out);
    } else {
        out.push_back(f);
    }
}

// ---------------------------------------------------------------- the clauses and the rules

struct Clause {
    std::string t;
    std::size_t a = none, b = none;
    std::size_t count = 1;
    bool alive = true;
};


struct Generic {
    Ltl f;
    Hml source;
    bool changed = false;
    bool alive = true;
};

struct Engine {
    std::vector<Atom>& atoms;
    Theory& th;
    const Options& o;
    std::vector<Clause> clauses;
    std::vector<Generic> generic;
    std::vector<char> absent, present;
    std::vector<std::string> log;
    bool contradiction = false;
    bool changed = false;

    Engine(std::vector<Atom>& a, Theory& t, const Options& opt) : atoms(a), th(t), o(opt) {}

    std::string name(std::size_t i) const { return atoms[i].to_string(); }
    std::string show(const Clause& c) const {
        if (c.b == none) return c.t + "(" + name(c.a) + (c.count > 1 ? ", " + std::to_string(c.count) : "") + ")";
        return c.t + "(" + name(c.a) + ", " + name(c.b) + ")";
    }
    void fail(const std::string& why) {
        if (contradiction) return;
        contradiction = true;
        log.push_back(why + ": the requirements cannot hold together");
    }
    /// quiet: what a requirement says itself (or what follows by implication alone): not a finding
    void make_absent(std::size_t i, const std::string& why, bool quiet = false) {
        grow();
        if (absent[i]) return;
        if (present[i]) {
            fail(why + ", so " + name(i) + " never happens; but it must happen");
            return;
        }
        absent[i] = 1;
        changed = true;
        if (!quiet) log.push_back(why + ", so " + name(i) + " never happens");
    }
    void make_present(std::size_t i, const std::string& why, bool quiet = false) {
        grow();
        if (present[i]) return;
        if (absent[i]) {
            fail(why + ", so " + name(i) + " must happen; but it never happens");
            return;
        }
        present[i] = 1;
        changed = true;
        if (!quiet) log.push_back(why + ", so " + name(i) + " must happen");
    }
    void kill(Clause& c, const std::string& why) {
        c.alive = false;
        changed = true;
        if (!why.empty()) log.push_back(show(c) + " " + why);
        ++killed;
    }
    std::size_t killed = 0;
    void grow() {
        absent.resize(atoms.size(), 0);
        present.resize(atoms.size(), 0);
    }
    bool A(std::size_t i) { grow(); return absent[i]; }
    bool P(std::size_t i) { grow(); return present[i]; }

    void add(const std::string& t, std::size_t a, std::size_t b, std::size_t count = 1) {
        // the compound templates as their parts (recomposed when written back)
        if (t == "Succession") { add("Response", a, b); add("Precedence", a, b); return; }
        if (t == "ChainSuccession") { add("ChainResponse", a, b); add("ChainPrecedence", b, a); return; }
        if (t == "CoExistence") { add("RespExistence", a, b); add("RespExistence", b, a); return; }
        if (t == "ExclChoice") { add("Choice", a, b); add("NotCoExistence", a, b); return; }
        for (const auto& c : clauses)
            if (c.alive && c.t == t && c.a == a && c.b == b && c.count == count) return;
        clauses.push_back(Clause{t, a, b, count, true});
        changed = true;
    }

    /// the shapes of the templates, in a formula read from HML (on a run)
    bool recognise(const Ltl& f) {
        // G ¬a: Absence
        if (is_G(f) && f.kids[1].k == K::nprop) { add("Absence", f.kids[1].p, none); return true; }
        // G c (always { c }): a condition at every position
        if (is_G(f) && f.kids[1].k == K::prop && atoms[f.kids[1].p].state) { add("Always", f.kids[1].p, none); return true; }
        // F a: Existence
        if (is_F(f) && f.kids[1].k == K::prop) { add("Existence", f.kids[1].p, none); return true; }
        // a at the first position: Init (a step)
        if (f.k == K::prop && !atoms[f.p].state) { add("Init", f.p, none); return true; }
        if (!is_G(f) || f.kids[1].k != K::disj) return false;
        const Ltl& d = f.kids[1];
        for (int s = 0; s < 2; ++s) {
            const Ltl &l = d.kids[s], &r = d.kids[1 - s];
            if (l.k != K::nprop || atoms[l.p].state) continue;
            const std::size_t a = l.p;
            // G(¬a ∨ X b), G(¬a ∨ X̃ b) ([a] <b> tt): a is a step, so a next position exists
            if ((r.k == K::next || r.k == K::wnext) && r.kids[0].k == K::prop && !atoms[r.kids[0].p].state) {
                add("ChainResponse", a, r.kids[0].p);
                return true;
            }
            // G(¬a ∨ X̃ F b) ([a] eventually <b> tt): strictly after a; Response when they cannot share a step
            if ((r.k == K::next || r.k == K::wnext) && is_F(r.kids[0]) && r.kids[0].kids[1].k == K::prop &&
                !atoms[r.kids[0].kids[1].p].state && !th.compatible(a, r.kids[0].kids[1].p)) {
                add("Response", a, r.kids[0].kids[1].p);
                return true;
            }
            // G(¬a ∨ X̃ G ¬b) ([a] always [b] ff): NotSuccession when they cannot share a step
            if ((r.k == K::next || r.k == K::wnext) && is_G(r.kids[0]) && r.kids[0].kids[1].k == K::nprop &&
                !atoms[r.kids[0].kids[1].p].state && !th.compatible(a, r.kids[0].kids[1].p)) {
                add("NotSuccession", a, r.kids[0].kids[1].p);
                return true;
            }
        }
        return false;
    }

    std::vector<std::size_t> alive_of(const std::string& t) {
        std::vector<std::size_t> out;
        for (std::size_t k = 0; k < clauses.size(); ++k)
            if (clauses[k].alive && clauses[k].t == t) out.push_back(k);
        return out;
    }

    // the atoms that lie on a cycle of the graph through an edge marked strict
    std::set<std::size_t> strict_cycles(const std::vector<std::vector<std::pair<std::size_t, bool>>>& adj, bool every_edge_strict) {
        const std::size_t n = adj.size();
        std::vector<std::vector<char>> reach(n, std::vector<char>(n, 0));
        for (std::size_t s = 0; s < n; ++s) {
            std::deque<std::size_t> todo{s};
            while (!todo.empty()) {
                const std::size_t u = todo.front();
                todo.pop_front();
                for (const auto& [v, st] : adj[u])
                    if (!reach[s][v]) {
                        reach[s][v] = 1;
                        todo.push_back(v);
                    }
            }
        }
        std::set<std::size_t> out;
        for (std::size_t u = 0; u < n; ++u)
            for (const auto& [v, strict] : adj[u]) {
                if (!(strict || every_edge_strict)) continue;
                if (!(v == u || reach[v][u])) continue;
                out.insert(u);
                out.insert(v);
                for (std::size_t w = 0; w < n; ++w)
                    if (reach[v][w] && reach[w][u]) out.insert(w);
            }
        return out;
    }

    void rules() {
        grow();
        const std::size_t n = atoms.size();
        // an atom no configuration satisfies (its condition, within the ranges)
        for (std::size_t i = 0; i < n; ++i)
            if (!A(i) && !th.satisfiable(i)) make_absent(i, "no value within the ranges satisfies " + name(i));
        // implication: what entails an absent atom is absent; what a present one entails is present
        for (std::size_t j = 0; j < n; ++j)
            for (std::size_t i = 0; i < n; ++i) {
                if (i == j) continue;
                if (A(j) && !A(i) && th.implies(i, j)) make_absent(i, "every " + name(i) + " is a " + name(j) + ", which never happens");
                if (P(i) && !P(j) && th.implies(i, j)) make_present(j, "every " + name(i) + " is a " + name(j) + ", and it happens", true);
            }
        for (auto& c : clauses) {
            if (!c.alive || contradiction) continue;
            const std::size_t a = c.a, b = c.b;
            const std::string why = show(c);
            if (c.t == "Existence" || c.t == "Exactly") {
                make_present(a, why, true);
                if (c.t == "Existence" && c.count == 1) kill(c, "");
            } else if (c.t == "Absence") {
                if (c.count == 1) {
                    make_absent(a, why, true);
                    kill(c, "");
                } else if (A(a)) {
                    kill(c, "holds: " + name(a) + " never happens");
                }
            } else if (c.t == "Always") {
                // every configuration satisfies the condition: a condition, or the configuration after a step,
                // that contradicts it never happens
                for (std::size_t j = 0; j < n; ++j)
                    if (j != a && !A(j) && atoms[j].where && !th.jointly(atoms[a].where, atoms[j].where))
                        make_absent(j, why + " and " + name(j) + " contradicts it");
            } else if (c.t == "Init" || c.t == "End") {
                make_present(a, why, true);
            } else if (c.t == "Response" || c.t == "AltResponse" || c.t == "ChainResponse") {
                if (A(a)) { kill(c, "holds: " + name(a) + " never happens"); continue; }
                if (A(b)) { make_absent(a, why + " and " + name(b) + " never happens"); continue; }
                if (P(a)) make_present(b, why + " and " + name(a) + " happens");
                if (c.t == "Response" && th.implies(a, b)) { kill(c, "holds: every " + name(a) + " is a " + name(b)); continue; }
                if (c.t == "AltResponse" && th.implies(a, b))  // each a needs a later b, which is a new a
                    make_absent(a, why + " and every " + name(a) + " is a " + name(b));
            } else if (c.t == "Precedence" || c.t == "AltPrecedence") {
                if (A(b)) { kill(c, "holds: " + name(b) + " never happens"); continue; }
                if (A(a)) { make_absent(b, why + " and " + name(a) + " never happens"); continue; }
                if (P(b)) make_present(a, why + " and " + name(b) + " happens");
                // monadic: at the first b, the b is also an a, which releases the precedence
                if (c.t == "Precedence" && !o.polyadic && th.implies(b, a)) kill(c, "holds: every " + name(b) + " is a " + name(a));
            } else if (c.t == "ChainPrecedence") {
                if (A(a)) kill(c, "holds: " + name(a) + " never happens");
            } else if (c.t == "RespExistence") {
                if (A(a)) { kill(c, "holds: " + name(a) + " never happens"); continue; }
                if (P(b)) { kill(c, "holds: " + name(b) + " happens"); continue; }
                if (th.implies(a, b)) { kill(c, "holds: every " + name(a) + " is a " + name(b)); continue; }
                if (A(b)) { make_absent(a, why + " and " + name(b) + " never happens"); continue; }
                if (P(a)) make_present(b, why + " and " + name(a) + " happens");
            } else if (c.t == "NotCoExistence") {
                if (A(a) || A(b)) { kill(c, "holds: one of them never happens"); continue; }
                if (th.implies(a, b)) { make_absent(a, why + " and every " + name(a) + " is a " + name(b)); continue; }
                if (th.implies(b, a)) { make_absent(b, why + " and every " + name(b) + " is a " + name(a)); continue; }
                if (P(a)) make_absent(b, why + " and " + name(a) + " happens");
                else if (P(b)) make_absent(a, why + " and " + name(b) + " happens");
            } else if (c.t == "NotSuccession") {
                if (A(a) || A(b)) { kill(c, "holds: one of them never happens"); continue; }
                if (th.implies(a, b)) make_absent(a, why + " and every " + name(a) + " is a " + name(b));
            } else if (c.t == "Choice") {
                if (P(a) || P(b)) { kill(c, "holds: one of them happens"); continue; }
                if (A(a) && A(b)) { fail(why + " and neither happens"); continue; }
                if (A(a)) { make_present(b, why + " and " + name(a) + " never happens"); kill(c, ""); continue; }
                if (A(b)) { make_present(a, why + " and " + name(b) + " never happens"); kill(c, ""); continue; }
            }
        }
        if (contradiction) return;
        // a response (or a chain) and its negation: the activation never happens
        for (std::size_t k : alive_of("NotCoExistence"))
            for (const auto& t : {"Response", "ChainResponse", "AltResponse", "RespExistence"})
                for (std::size_t r : alive_of(t)) {
                    const Clause &x = clauses[k], &y = clauses[r];
                    if (x.a == y.a && x.b == y.b) make_absent(x.a, show(y) + " and " + show(x));
                    if (x.b == y.a && x.a == y.b) make_absent(x.b, show(y) + " and " + show(x));
                }
        for (std::size_t k : alive_of("NotSuccession"))
            for (const auto& t : {"Response", "ChainResponse", "AltResponse"})
                for (std::size_t r : alive_of(t)) {
                    const Clause &x = clauses[k], &y = clauses[r];
                    if (x.a == y.a && x.b == y.b) make_absent(x.a, show(y) + " and " + show(x));
                }
        // a chain response makes the alternate one on the same atoms hold
        for (std::size_t k : alive_of("AltResponse"))
            for (std::size_t r : alive_of("ChainResponse"))
                if (clauses[k].a == clauses[r].a && clauses[k].b == clauses[r].b) kill(clauses[k], "holds: implied by " + show(clauses[r]));
        // Init, End: what shares the first (last) step
        for (const auto& t : {"Init", "End"}) {
            const auto cs = alive_of(t);
            for (std::size_t x = 0; x < cs.size(); ++x)
                for (std::size_t y = x + 1; y < cs.size(); ++y)
                    if (!th.compatible(clauses[cs[x]].a, clauses[cs[y]].a))
                        fail(show(clauses[cs[x]]) + " and " + show(clauses[cs[y]]) + ": they cannot share a step");
        }
        for (std::size_t e : alive_of("End"))
            for (std::size_t r : alive_of("ChainResponse"))
                if (th.implies(clauses[e].a, clauses[r].a))
                    fail(show(clauses[e]) + " and " + show(clauses[r]) + ": the last step has no next one");
        for (std::size_t i : alive_of("Init"))
            for (std::size_t p : alive_of("Precedence"))
                if (th.implies(clauses[i].a, clauses[p].b) && (o.polyadic || !th.compatible(clauses[i].a, clauses[p].a)))
                    fail(show(clauses[i]) + " and " + show(clauses[p]) + ": nothing can come before the first step");
        if (contradiction) return;
        // the next step of an a satisfies every target of a chain response from a (or from what a is)
        std::vector<std::vector<std::pair<std::size_t, bool>>> chain(n), resp(n), prec(n);
        for (std::size_t x = 0; x < n; ++x) {
            if (A(x)) continue;
            std::vector<std::size_t> targets;
            for (const auto& c : clauses) {
                if (!c.alive || c.b == none || A(c.b) || !th.implies(x, c.a)) continue;
                if (c.t == "ChainResponse") {
                    targets.push_back(c.b);
                    chain[x].push_back({c.b, true});
                }
                if (c.t == "ChainResponse" || c.t == "AltResponse") resp[x].push_back({c.b, true});
                if (c.t == "Response") resp[x].push_back({c.b, !th.compatible(x, c.b)});
            }
            for (std::size_t i = 0; i < targets.size() && !A(x); ++i)
                for (std::size_t j = i + 1; j < targets.size(); ++j)
                    if (!th.compatible(targets[i], targets[j])) {
                        make_absent(x, "after " + name(x) + " the next step must be both " + name(targets[i]) + " and " + name(targets[j]) +
                                           ", which cannot share a step");
                        break;
                    }
        }
        // a precedence's target needs its activation before (strictly, in Poly-DECLARE)
        for (const auto& c : clauses) {
            if (!c.alive || (c.t != "Precedence" && c.t != "AltPrecedence")) continue;
            for (std::size_t y = 0; y < n; ++y)
                if (!A(y) && th.implies(y, c.b)) prec[y].push_back({c.a, o.polyadic || !th.compatible(c.a, y)});
        }
        for (std::size_t x : strict_cycles(chain, true))
            if (!A(x)) make_absent(x, "a cycle of chain responses through " + name(x) + " never ends, and a run is finite");
        for (std::size_t x : strict_cycles(resp, false))
            if (!A(x)) make_absent(x, "a cycle of responses through " + name(x) + " needs a later step at each turn, and a run is finite");
        for (std::size_t x : strict_cycles(prec, false))
            if (!A(x)) make_absent(x, "a cycle of precedences through " + name(x) + " has no first step");
    }

    void simplify_generic() {
        grow();
        auto truth = [&](std::size_t i) { return absent.size() > i && absent[i] ? 0 : 1; };
        std::vector<Generic> more;
        for (auto& g : generic) {
            if (!g.alive) continue;
            const Ltl s = simplify(g.f, truth);
            if (s == g.f) continue;
            g.changed = true;
            changed = true;
            if (s.k == K::ff) {
                fail(g.source.to_string() + " is false once " + "what never happens is removed");
                return;
            }
            g.alive = false;
            std::vector<Ltl> parts;
            conjuncts(s, parts);
            for (const auto& p : parts) {
                if (p.k == K::tt) continue;
                if (recognise(p)) continue;
                more.push_back(Generic{p, g.source, true, true});
            }
            log.push_back(g.source.to_string() + " simplifies, as what never happens is removed");
        }
        for (auto& m : more) generic.push_back(std::move(m));
    }

    /// Poly-DECLARE: only the blatant contradictions -- a requirement and its negation, an activity
    /// required (Existence, Exactly, Init, End) and forbidden (Absence) --, nothing derived
    void blatant() {
        grow();
        for (const auto& c : clauses) {
            if (contradiction) return;
            if (c.t == "Existence" || c.t == "Exactly" || c.t == "Init" || c.t == "End") {
                if (absent[c.a]) fail(show(c) + ", but another requirement says " + name(c.a) + " never happens (A and ¬A)");
                present[c.a] = 1;
            } else if (c.t == "Absence" && c.count == 1) {
                if (present[c.a]) fail(show(c) + ", but another requirement says " + name(c.a) + " happens (A and ¬A)");
                absent[c.a] = 1;
            }
        }
    }
    void run() {
        if (o.polyadic) {
            blatant();
            return;
        }
        changed = true;
        std::size_t rounds = 0;
        while (changed && !contradiction) {
            changed = false;
            rules();
            if (!contradiction) simplify_generic();
            if (++rounds > 4 * (atoms.size() + clauses.size() + generic.size()) + 8) break;  // (each round removes something)
        }
    }
};

// ---------------------------------------------------------------- writing back

std::optional<Hml> to_hml(const Ltl& f, const std::vector<Atom>& atoms) {
    auto kid = [&](Hml::Kind k, Hml x) {
        Hml h{k, false, {}, {std::move(x)}, {}};
        return h;
    };
    switch (f.k) {
        case K::tt: return Hml{Hml::Kind::tt, false, {}, {}, {}};
        case K::ff: return Hml{Hml::Kind::ff, false, {}, {}, {}};
        case K::prop:
        case K::nprop: {
            const Atom& a = atoms[f.p];
            if (a.state) {
                Hml h{Hml::Kind::data, false, {}, {}, {}};
                h.data = f.k == K::prop ? *a.where : negation(*a.where);
                return h;
            }
            Hml h{f.k == K::prop ? Hml::Kind::diamond : Hml::Kind::box, false, {a.action}, {}, {}};
            if (f.k == K::prop) {
                if (a.where) {
                    Hml d{Hml::Kind::data, false, {}, {}, {}};
                    d.data = *a.where;
                    h.kids.push_back(d);
                } else {
                    h.kids.push_back(Hml{Hml::Kind::tt, false, {}, {}, {}});
                }
            } else if (a.where) {
                Hml d{Hml::Kind::data, false, {}, {}, {}};
                d.data = negation(*a.where);
                h.kids.push_back(d);
            } else {
                h.kids.push_back(Hml{Hml::Kind::ff, false, {}, {}, {}});
            }
            return h;
        }
        case K::conj:
        case K::disj: {
            // <a> φ was read as a ∧ X φ: written back as a diamond, on one successor
            if (f.k == K::conj && f.kids[0].k == K::prop && !atoms[f.kids[0].p].state && f.kids[1].k == K::next) {
                auto rest = to_hml(f.kids[1].kids[0], atoms);
                if (!rest) return std::nullopt;
                const Atom& a = atoms[f.kids[0].p];
                Hml body = *rest;
                if (a.where) {
                    Hml d{Hml::Kind::data, false, {}, {}, {}};
                    d.data = *a.where;
                    body = Hml{Hml::Kind::conjunction, false, {}, {d, *rest}, {}};
                }
                return Hml{Hml::Kind::diamond, false, {a.action}, {body}, {}};
            }
            // [a] φ was read as ¬a ∨ X̃ φ
            if (f.k == K::disj && f.kids[0].k == K::nprop && !atoms[f.kids[0].p].state && !atoms[f.kids[0].p].where &&
                f.kids[1].k == K::wnext) {
                auto rest = to_hml(f.kids[1].kids[0], atoms);
                if (!rest) return std::nullopt;
                return Hml{Hml::Kind::box, false, {atoms[f.kids[0].p].action}, {*rest}, {}};
            }
            auto a = to_hml(f.kids[0], atoms), b = to_hml(f.kids[1], atoms);
            if (!a || !b) return std::nullopt;
            return Hml{f.k == K::conj ? Hml::Kind::conjunction : Hml::Kind::disjunction, false, {}, {*a, *b}, {}};
        }
        case K::next: {
            auto a = to_hml(f.kids[0], atoms);
            if (!a) return std::nullopt;
            Hml h = kid(Hml::Kind::diamond, *a);
            h.any = true;
            return h;
        }
        case K::wnext: {
            auto a = to_hml(f.kids[0], atoms);
            if (!a) return std::nullopt;
            Hml h = kid(Hml::Kind::box, *a);
            h.any = true;
            return h;
        }
        case K::until:
            if (is_F(f)) {
                auto a = to_hml(f.kids[1], atoms);
                if (!a) return std::nullopt;
                return kid(Hml::Kind::eventually, *a);
            }
            return std::nullopt;
        case K::release:
            if (is_G(f)) {
                auto a = to_hml(f.kids[1], atoms);
                if (!a) return std::nullopt;
                return kid(Hml::Kind::always, *a);
            }
            return std::nullopt;
    }
    return std::nullopt;
}

Hml clause_hml(const std::string& t, const std::vector<std::size_t>& as, std::size_t count, const std::vector<Atom>& atoms) {
    // a condition on the configuration: as HML (the templates take steps)
    if (t == "Always" || (as.size() == 1 && atoms[as[0]].state)) {
        Ltl f = t == "Absence"     ? ltlf::G(ltlf::nprop(as[0]))
                : t == "Existence" ? ltlf::F(ltlf::prop(as[0]))
                : t == "Always"    ? ltlf::G(ltlf::prop(as[0]))
                                   : ltlf::prop(as[0]);
        Hml h = *to_hml(f, atoms);
        if (t == "Absence") h.written = "never " + atoms[as[0]].to_string();
        if (t == "Always" && atoms[as[0]].where->kind == Cond::Kind::negation)
            h.written = "never { " + spec::to_string(atoms[as[0]].where->kids[0]) + " }";
        return h;
    }
    // never a step whose data is c: always [a] { not c }, written `never a where { c }`
    if (t == "Absence" && count == 1 && atoms[as[0]].where) {
        const Cond& w = *atoms[as[0]].where;
        Hml d{Hml::Kind::data, false, {}, {}, {}};
        d.data = w.kind == Cond::Kind::negation ? w.kids[0] : negation(w);
        Hml box{Hml::Kind::box, false, {atoms[as[0]].action}, {d}, {}};
        Hml out{Hml::Kind::always, false, {}, {box}, {}};
        out.written = "never " + atoms[as[0]].to_string();
        return out;
    }
    Hml h{Hml::Kind::declare, false, {}, {}, {}};
    h.name = t;
    for (std::size_t i : as) h.args.push_back(DeclareAct{atoms[i].action, atoms[i].where});
    if (count > 1) h.count = count;
    return h;
}

std::size_t size_of(const std::vector<Hml>& hs) { return hs.size(); }

}  // namespace

std::string Result::to_string() const {
    std::ostringstream o;
    const std::string n = std::to_string(before) + " requirement" + (before == 1 ? "" : "s") + " over " + std::to_string(atoms) +
                          " atom" + (atoms == 1 ? "" : "s") + ", " + std::to_string(theory_questions) + " question" + (theory_questions == 1 ? "" : "s") + " to the theory";
    if (verdict == Verdict::unsatisfiable) o << "unsatisfiable together (" << n << "):\n";
    else if (verdict == Verdict::valid) o << "always true (" << n << ")\n";
    else if (log.empty() && polyadic) o << "no blatant contradiction (" << n << "; Poly-DECLARE: no short-circuit rule applies, only A and ¬A is checked)\n";
    else if (log.empty()) o << "no short-circuit found (" << n << ")\n";
    else o << "reduced to " << after << " (" << n << "):\n";
    for (const auto& l : log) o << "  " << l << "\n";
    if (verdict == Verdict::reduced && !log.empty())
        for (const auto& r : requirements) o << "  = " << r.to_string() << "\n";
    return o.str();
}

Result reduce(const std::vector<Hml>& requirements, const Options& options) {
    Result res;
    std::vector<Atom> atoms;
    Reader rd{atoms, options.polyadic, {}};
    // the conjuncts, each read on a run
    std::vector<Hml> flat;
    std::function<void(const Hml&)> split = [&](const Hml& h) {
        if (h.kind == Hml::Kind::conjunction && Reader::reading(h) == Reading::universal)
            for (const auto& k : h.kids) split(k);
        else
            flat.push_back(h);
    };
    for (const auto& h : requirements) split(h);
    res.before = flat.size();
    struct Read {
        Hml h;
        std::optional<Reading> r;
        std::optional<Ltl> f;
    };
    std::vector<Read> reads;
    for (const auto& h : flat) {
        Read x{h, Reader::reading(h), std::nullopt};
        if (x.r && *x.r != Reading::branching && h.kind != Hml::Kind::declare) x.f = rd.read(h);
        if (h.kind == Hml::Kind::declare)
            for (const auto& a : h.args) rd.step(a.action, a.where);
        reads.push_back(std::move(x));
    }
    Theory th(atoms, options);

    // the universal requirements, then each existential one with them
    auto engine_for = [&](std::optional<std::size_t> existential) {
        Engine e(atoms, th, options);
        for (std::size_t k = 0; k < reads.size(); ++k) {
            const Read& x = reads[k];
            if (!x.r || *x.r == Reading::branching) continue;
            if (*x.r == Reading::existential && existential != k) continue;
            if (x.h.kind == Hml::Kind::declare) {
                const std::size_t a = rd.step(x.h.args[0].action, x.h.args[0].where);
                const std::size_t b = x.h.args.size() > 1 ? rd.step(x.h.args[1].action, x.h.args[1].where) : none;
                e.add(x.h.name, a, b, x.h.count.value_or(1));
                continue;
            }
            std::vector<Ltl> parts;
            conjuncts(*x.f, parts);
            for (const auto& p : parts) {
                if (p.k == K::tt) continue;
                if (p.k == K::ff) {
                    e.fail(x.h.to_string() + " is false");
                    continue;
                }
                if (!e.recognise(p)) e.generic.push_back(Generic{p, x.h, false, true});
            }
        }
        e.run();
        return e;
    };

    Engine u = engine_for(std::nullopt);
    res.atoms = atoms.size();
    res.polyadic = options.polyadic;
    res.log = u.log;
    if (u.contradiction) {
        res.verdict = Verdict::unsatisfiable;
        res.theory_questions = th.questions;
        return res;
    }
    for (std::size_t k = 0; k < reads.size(); ++k) {
        if (!reads[k].r || *reads[k].r != Reading::existential) continue;
        Engine e = engine_for(k);
        if (e.contradiction) {
            res.log.push_back("on a run where " + reads[k].h.to_string() + " holds:");
            const std::set<std::string> seen(u.log.begin(), u.log.end());
            for (const auto& l : e.log)
                if (!seen.contains(l)) res.log.push_back("  " + l);
            res.verdict = Verdict::unsatisfiable;
            res.theory_questions = th.questions;
            return res;
        }
    }

    // written back: the absences and presences (the strongest), the clauses (recomposed), the rest
    std::vector<Hml>& out = res.requirements;
    const std::size_t n = atoms.size();
    u.grow();
    for (std::size_t i = 0; i < n; ++i) {
        if (u.absent[i]) {
            bool covered = false;  // implied by another absence
            for (std::size_t j = 0; j < n && !covered; ++j)
                covered = j != i && u.absent[j] && th.implies(i, j) && (!th.implies(j, i) || j < i);
            if (!covered) out.push_back(clause_hml("Absence", {i}, 1, atoms));
        }
        if (u.present[i]) {
            bool covered = false;  // implied by a stronger presence, or by a clause kept (Exactly, Init, End, …)
            for (const auto& c : u.clauses)
                covered = covered || (c.alive && c.a == i && c.b == none && c.t != "Existence" && c.t != "Absence") ||
                          (c.alive && c.a == i && c.t == "Existence" && c.count > 1);
            for (std::size_t j = 0; j < n && !covered; ++j)
                covered = j != i && u.present[j] && th.implies(j, i) && (!th.implies(i, j) || j < i);
            if (!covered) out.push_back(clause_hml("Existence", {i}, 1, atoms));
        }
    }
    auto& cs = u.clauses;
    auto find = [&](const std::string& t, std::size_t a, std::size_t b) -> Clause* {
        for (auto& c : cs)
            if (c.alive && c.t == t && c.a == a && c.b == b) return &c;
        return nullptr;
    };
    for (auto& c : cs) {
        if (!c.alive) continue;
        if (c.t == "Existence" && c.count == 1) continue;
        if (c.t == "Absence" && c.count == 1) continue;
        if (c.t == "Response")
            if (Clause* p = find("Precedence", c.a, c.b)) {
                p->alive = c.alive = false;
                out.push_back(clause_hml("Succession", {c.a, c.b}, 1, atoms));
                continue;
            }
        if (c.t == "ChainResponse")
            if (Clause* p = find("ChainPrecedence", c.b, c.a)) {
                p->alive = c.alive = false;
                out.push_back(clause_hml("ChainSuccession", {c.a, c.b}, 1, atoms));
                continue;
            }
        if (c.t == "RespExistence")
            if (Clause* p = find("RespExistence", c.b, c.a); p && p != &c) {
                p->alive = c.alive = false;
                out.push_back(clause_hml("CoExistence", {c.a, c.b}, 1, atoms));
                continue;
            }
        if (c.t == "Choice")
            if (Clause* p = find("NotCoExistence", c.a, c.b)) {
                p->alive = c.alive = false;
                out.push_back(clause_hml("ExclChoice", {c.a, c.b}, 1, atoms));
                continue;
            }
        c.alive = false;
        if (c.b == none) out.push_back(clause_hml(c.t, {c.a}, c.count, atoms));
        else out.push_back(clause_hml(c.t, {c.a, c.b}, 1, atoms));
    }
    // the formulas the rules did not consume: simplified when written back as HML, else as written
    std::set<std::string> kept;
    for (const auto& g : u.generic) {
        if (!g.alive) continue;
        auto h = g.changed ? to_hml(g.f, atoms) : std::nullopt;
        const Hml w = h ? *h : g.source;
        if (kept.insert(w.to_string()).second) out.push_back(w);
    }
    // the existential ones and those not read on a run: as written, simplified by the absences
    auto truth = [&](std::size_t i) { return u.absent[i] ? 0 : 1; };
    for (const auto& x : reads) {
        if (x.r && *x.r == Reading::universal) continue;
        if (x.f) {
            const Ltl s = simplify(*x.f, truth);
            if (s.k == K::tt) continue;
            auto h = s == *x.f ? std::nullopt : to_hml(s, atoms);
            out.push_back(h ? *h : x.h);
        } else {
            out.push_back(x.h);
        }
    }
    res.after = size_of(out);
    res.verdict = out.empty() ? Verdict::valid : Verdict::reduced;
    res.theory_questions = th.questions;
    return res;
}

std::string Decided::to_string() const {
    std::ostringstream o;
    o << (decision == Decision::satisfiable ? "satisfiable" : decision == Decision::unsatisfiable ? "unsatisfiable" : "unknown");
    if (!reason.empty()) o << " -- " << reason;
    o << "\n" << reduction.to_string();
    if (!witness.empty()) {
        o << "  a run:";
        for (const auto& w : witness) o << " " << w;
        o << "\n";
    }
    return o.str();
}

Decided decide(const std::vector<Hml>& requirements, const Options& options, const std::vector<Equation>& equations,
               std::size_t max_states, std::size_t max_length) {
    Decided d;
    d.reduction = reduce(requirements, options);
    if (d.reduction.verdict == Verdict::unsatisfiable) {
        d.decision = Decision::unsatisfiable;
        d.reason = "by the reduction";
        return d;
    }
    if (d.reduction.verdict == Verdict::valid) {
        d.decision = Decision::satisfiable;
        d.reason = "every run satisfies them";
        return d;
    }
    // the graph of what remains
    Hml all = d.reduction.requirements.size() == 1
                  ? d.reduction.requirements[0]
                  : Hml{Hml::Kind::conjunction, false, {}, d.reduction.requirements, {}};
    declare::Env env;
    env.polyadic = options.polyadic;
    for (const auto& e : equations) env.defs[e.name] = declare::Env::Def{e.least, Hml{}};
    for (const auto& e : equations) env.defs[e.name].body = declare::expand(e.body, env);
    declare::Graph g;
    try {
        const Hml x = declare::expand(all, env);
        const auto al = declare::alphabet(x, env);
        g = declare::build(x, env, al, declare::representative_letters(al, options.polyadic), max_states);
    } catch (const std::exception& ex) {
        d.decision = Decision::unknown;
        d.reason = std::string("the graph of what remains is too large (") + ex.what() + ")";
        return d;
    }
    if (g.empty()) {
        d.decision = Decision::unsatisfiable;
        d.reason = "no run of the graph of what remains is accepted";
        return d;
    }
    if (options.machine) {  // machine data: finite, so decidable -- bit-precisely
        bitprecise::Options bo;
        bo.bits = options.machine_bits;
        bo.max_depth = max_length;
        bo.threads = options.threads;
        bo.ic3 = options.ic3;
        bo.timeout = options.timeout;
        bo.ranges = options.ranges;
        bo.reals = options.reals;
        bo.float_bits = options.float_bits;
        const auto r = bitprecise::decide(g, bo);
        d.decision = r.answer == bitprecise::Result::Answer::satisfiable     ? Decision::satisfiable
                     : r.answer == bitprecise::Result::Answer::unsatisfiable ? Decision::unsatisfiable
                                                                             : Decision::unknown;
        d.reason = r.reason + (r.engine.empty() ? "" : " (" + r.engine + ")");
        if (r.certified) d.reason += "; certified: " + r.certificate;
        for (std::size_t i = 0; i < r.trace.size(); ++i) {
            std::map<std::string, double> vals;
            for (const auto& [x, v] : r.values[i]) vals[x] = static_cast<double>(v);
            if (i < r.real_values.size())
                for (const auto& [x, v] : r.real_values[i]) vals[x] = v;
            d.witness.push_back(g.letters[r.trace[i]].to_string(vals));
        }
        return d;
    }
    bool local = true;  // every step's condition is on what it writes: every run of the graph is consistent
    for (const auto& l : g.letters)
        if (l.cell)
            for (const auto& v : l.cell->vars()) local = local && l.writes.contains(v);
    for (const auto& t : declare::traces(g, 256, 0, max_length)) {
        if (!declare::consistent(g, t)) continue;
        d.decision = Decision::satisfiable;
        d.reason = "a run satisfies them all";
        const auto values = declare::witness(g, t);
        for (std::size_t i = 0; i < t.size(); ++i) d.witness.push_back(g.letters[t[i]].to_string(values[i]));
        return d;
    }
    if (local) {  // the graph (pruned) is not empty: it accepts a run, longer than searched, and every run is consistent
        d.decision = Decision::satisfiable;
        d.reason = "the graph accepts a run longer than " + std::to_string(max_length) + " steps, and its data is consistent";
    } else {
        d.decision = Decision::unknown;
        d.reason = "no run with consistent data up to length " + std::to_string(max_length) +
                   " (a condition reads a value kept from an earlier step: only semi-decidable in general)";
    }
    return d;
}

std::optional<bool> equivalent(const std::vector<Hml>& a, const std::vector<Hml>& b, const Options& options, std::size_t max_states) {
    std::vector<Atom> atoms;
    Reader rd{atoms, options.polyadic, {}};
    auto read_all = [&](const std::vector<Hml>& hs) -> std::optional<Ltl> {
        Ltl f = ltlf::tt_();
        for (const auto& h : hs) {
            if (Reader::reading(h) != Reading::universal) return std::nullopt;
            f = ltlf::conj(f, rd.read(h));
        }
        return f;
    };
    const auto fa = read_all(a), fb = read_all(b);
    if (!fa || !fb) return std::nullopt;
    std::vector<DeclareAct> args;
    for (const auto& x : atoms) {
        if (x.state) return std::nullopt;
        args.push_back(DeclareAct{x.action, x.where});
    }
    auto empty = [&](const Ltl& f) {
        declare::Env env;
        env.polyadic = options.polyadic;
        const Hml x = declare::expand(declare::ltlf_to_hml(f, args, env), env);
        const auto al = declare::alphabet(x, env);
        return declare::build(x, env, al, declare::representative_letters(al, options.polyadic), max_states).empty();
    };
    return empty(ltlf::conj(*fa, ltlf::neg(*fb))) && empty(ltlf::conj(*fb, ltlf::neg(*fa)));
}

Options options_of(const Specification& s) {
    Options o;
    o.polyadic = s.polyadic;
    o.machine = s.machine_arithmetic;  // the data as the generated C++ holds it, unless `arithmetic exact;`
    auto real = [](onto::NativeType t) { return t == onto::NativeType::DOUBLE || t == onto::NativeType::LIST_DOUBLE; };
    for (const auto& l : s.locations)
        for (const auto& v : l.variables) {
            if (v.range) o.ranges.emplace(l.name + "." + v.name, *v.range);
            if (real(v.type)) o.reals.insert(l.name + "." + v.name);
        }
    for (const auto& sv : s.services) {
        for (const auto& [n, t] : sv.locals)
            if (real(t)) o.reals.insert(sv.name + "." + n);
        for (const auto& f : sv.functions)
            for (const auto& prm : f.params)
                if (real(prm.type)) o.reals.insert(sv.name + "." + f.name + "." + prm.name);
    }
    return o;
}

}  // namespace spec::reducer
