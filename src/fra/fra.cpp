// formallogic -- Fresh Register Automata (Tzevelekos, POPL 2011).
// GNU GPL v3 or later (see COPYING).
#include "fra/fra.hpp"

#include <algorithm>
#include <deque>
#include <stdexcept>

namespace fra {

std::string to_string(const Label& l) {
    switch (l.kind) {
        case Label::Kind::constant: return l.constant;
        case Label::Kind::known: return std::to_string(l.reg + 1);
        case Label::Kind::local_fresh: return std::to_string(l.reg + 1) + "•";
        case Label::Kind::global_fresh: return std::to_string(l.reg + 1) + "⊛";
    }
    return "?";
}

std::string to_string(const Word& w) {
    std::string out;
    for (const Letter& x : w) {
        if (!out.empty()) out += ' ';
        if (const auto* c = std::get_if<Constant>(&x)) out += *c;
        else out += "n" + std::to_string(std::get<Name>(x));
    }
    return out.empty() ? "ε" : out;
}

std::string to_string(const Configuration& c) {
    std::string out = "(q" + std::to_string(c.q) + ", {";
    for (std::size_t i = 0; i < c.sigma.size(); ++i) {
        if (i) out += ", ";
        out += "(" + std::to_string(i + 1) + "," + (c.sigma[i] ? "n" + std::to_string(*c.sigma[i]) : "♯") + ")";
    }
    out += "}, {";
    bool first = true;
    for (Name a : c.history) {
        out += (first ? "n" : ", n") + std::to_string(a);
        first = false;
    }
    return out + "})";
}

Registers Automaton::initial_registers() const {
    Registers r = sigma0;
    r.resize(registers);
    return r;
}

void Automaton::validate() const {
    if (sigma0.size() > registers) throw std::invalid_argument("FRA: σ0 has more entries than registers");
    if (initial >= states) throw std::invalid_argument("FRA: initial state out of range");
    std::set<Name> seen;
    for (const auto& a : sigma0)
        if (a && !seen.insert(*a).second) throw std::invalid_argument("FRA: σ0 is not injective");
    for (const Transition& t : delta) {
        if (t.from >= states || t.to >= states) throw std::invalid_argument("FRA: transition state out of range");
        if (t.label.kind != Label::Kind::constant && t.label.reg >= registers)
            throw std::invalid_argument("FRA: transition register out of range");
    }
    for (State q : final)
        if (q >= states) throw std::invalid_argument("FRA: final state out of range");
}

Configuration initial_configuration(const Automaton& a) {
    a.validate();
    return {a.initial, a.initial_registers(), {}};
}

namespace {

bool in_image(const Registers& s, Name a) {
    return std::any_of(s.begin(), s.end(), [a](const auto& x) { return x && *x == a; });
}

}  // namespace

std::vector<Configuration> step(const Automaton& a, const Configuration& c, const Letter& x) {
    std::vector<Configuration> out;
    const Registers s0 = a.initial_registers();
    for (const Transition& t : a.delta) {
        if (t.from != c.q) continue;
        if (const auto* k = std::get_if<Constant>(&x)) {
            if (t.label.kind == Label::Kind::constant && t.label.constant == *k) out.push_back({t.to, c.sigma, c.history});
            continue;
        }
        const Name n = std::get<Name>(x);
        switch (t.label.kind) {
            case Label::Kind::constant: break;
            case Label::Kind::known:
                if (c.sigma[t.label.reg] && *c.sigma[t.label.reg] == n) {
                    Configuration d{t.to, c.sigma, c.history};
                    d.history.insert(n);
                    out.push_back(std::move(d));
                }
                break;
            case Label::Kind::local_fresh:
                if (!in_image(c.sigma, n)) {
                    Configuration d{t.to, c.sigma, c.history};
                    d.sigma[t.label.reg] = n;
                    d.history.insert(n);
                    out.push_back(std::move(d));
                }
                break;
            case Label::Kind::global_fresh:
                if (!c.history.contains(n) && !in_image(s0, n)) {
                    Configuration d{t.to, c.sigma, c.history};
                    d.sigma[t.label.reg] = n;
                    d.history.insert(n);
                    out.push_back(std::move(d));
                }
                break;
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

bool accepts(const Automaton& a, const Word& w) {
    std::vector<Configuration> cur{initial_configuration(a)};
    for (const Letter& x : w) {
        std::set<Configuration> next;
        for (const Configuration& c : cur)
            for (Configuration& d : step(a, c, x)) next.insert(std::move(d));
        cur.assign(next.begin(), next.end());
        if (cur.empty()) return false;
    }
    return std::any_of(cur.begin(), cur.end(), [&](const Configuration& c) { return a.final.contains(c.q); });
}

SymbolicGraph symbolic_graph(const Automaton& a) {
    a.validate();
    SymbolicGraph g;
    std::map<SymbolicConfiguration, std::size_t> id;
    SymbolicConfiguration start{a.initial, std::vector<bool>(a.registers, false)};
    const Registers s0 = a.initial_registers();
    for (std::size_t i = 0; i < a.registers; ++i) start.filled[i] = s0[i].has_value();
    id.emplace(start, 0);
    g.nodes.push_back(start);
    for (std::size_t k = 0; k < g.nodes.size(); ++k) {
        const SymbolicConfiguration c = g.nodes[k];
        for (const Transition& t : a.delta) {
            if (t.from != c.q) continue;
            SymbolicConfiguration d{t.to, c.filled};
            if (t.label.kind == Label::Kind::known && !c.filled[t.label.reg]) continue;
            if (t.label.kind == Label::Kind::local_fresh || t.label.kind == Label::Kind::global_fresh)
                d.filled[t.label.reg] = true;
            auto [pos, fresh] = id.emplace(d, g.nodes.size());
            if (fresh) g.nodes.push_back(d);
            g.edges.emplace_back(k, t.label, pos->second);
        }
    }
    return g;
}

bool empty(const Automaton& a) { return !witness(a).has_value(); }

Name least_fresh(const std::set<Name>& used) {
    Name n = 0;
    for (Name u : used) {  // ordered
        if (u != n) break;
        ++n;
    }
    while (used.contains(n)) ++n;
    return n;
}

std::optional<Word> witness(const Automaton& a) {
    // Breadth-first over concrete configurations, but with names chosen up to
    // permutation: a fresh input is always the least name not in img σ0 ∪ H.
    // The configurations visited are then finitely many per length, and the
    // first final one gives a shortest word.  Termination: we stop exploring a
    // configuration whose symbolic image was already seen (same q, same dom σ
    // and same equalities with σ0), which preserves reachability of F.
    const SymbolicGraph g = symbolic_graph(a);
    bool reachable_final = false;
    for (const auto& n : g.nodes)
        if (a.final.contains(n.q)) reachable_final = true;
    if (!reachable_final) return std::nullopt;

    struct Item { Configuration c; Word w; };
    std::deque<Item> todo{{initial_configuration(a), {}}};
    std::set<std::pair<SymbolicConfiguration, Registers>> seen;
    const Registers s0 = a.initial_registers();
    auto key = [&](const Configuration& c) {
        SymbolicConfiguration s{c.q, std::vector<bool>(a.registers)};
        Registers which(a.registers);  // which registers still hold their σ0 name
        for (std::size_t i = 0; i < a.registers; ++i) {
            s.filled[i] = c.sigma[i].has_value();
            if (c.sigma[i] && in_image(s0, *c.sigma[i])) which[i] = c.sigma[i];
        }
        return std::make_pair(s, which);
    };
    while (!todo.empty()) {
        Item it = std::move(todo.front());
        todo.pop_front();
        if (a.final.contains(it.c.q)) return it.w;
        if (!seen.insert(key(it.c)).second) continue;
        std::set<Name> used = it.c.history;
        for (const auto& x : s0) if (x) used.insert(*x);
        for (const auto& x : it.c.sigma) if (x) used.insert(*x);
        std::set<Letter> letters;
        for (const Transition& t : a.delta) {
            if (t.from != it.c.q) continue;
            if (t.label.kind == Label::Kind::constant) letters.insert(t.label.constant);
            else if (t.label.kind == Label::Kind::known) { if (it.c.sigma[t.label.reg]) letters.insert(*it.c.sigma[t.label.reg]); }
            else letters.insert(least_fresh(used));
            if (t.label.kind == Label::Kind::local_fresh)  // a name of the history, not in σ, is also locally fresh
                for (Name h : it.c.history) if (!in_image(it.c.sigma, h)) letters.insert(h);
        }
        for (const Letter& x : letters)
            for (Configuration& d : step(a, it.c, x)) {
                Word w = it.w;
                w.push_back(x);
                todo.push_back({std::move(d), std::move(w)});
            }
    }
    return std::nullopt;
}

std::set<Word> accepted_words(const Automaton& a, std::size_t max_length) {
    std::set<Word> out;
    const Registers s0 = a.initial_registers();
    struct Item { std::vector<Configuration> cs; Word w; std::set<Name> used; };
    std::set<Name> used0;
    for (const auto& x : s0) if (x) used0.insert(*x);
    std::set<Constant> constants;
    for (const Transition& t : a.delta) if (t.label.kind == Label::Kind::constant) constants.insert(t.label.constant);
    std::vector<Item> layer{{{initial_configuration(a)}, {}, used0}};
    for (std::size_t len = 0;; ++len) {
        for (const Item& it : layer)
            if (std::any_of(it.cs.begin(), it.cs.end(), [&](const Configuration& c) { return a.final.contains(c.q); }))
                out.insert(it.w);
        if (len == max_length) break;
        std::vector<Item> next;
        for (const Item& it : layer) {
            std::vector<Letter> letters(constants.begin(), constants.end());
            for (Name u : it.used) letters.push_back(u);
            letters.push_back(least_fresh(it.used));
            for (const Letter& x : letters) {
                std::set<Configuration> cs;
                for (const Configuration& c : it.cs)
                    for (Configuration& d : step(a, c, x)) cs.insert(std::move(d));
                if (cs.empty()) continue;
                Item n{{cs.begin(), cs.end()}, it.w, it.used};
                n.w.push_back(x);
                if (const auto* nm = std::get_if<Name>(&x)) n.used.insert(*nm);
                next.push_back(std::move(n));
            }
        }
        layer = std::move(next);
    }
    return out;
}

}  // namespace fra
