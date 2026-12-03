// formallogic -- reduction semantics of finite-control mobile ambients with Multi-CCS.
// GNU GPL v3 or later (see COPYING).
#include "ambient/calculus.hpp"
#include "ambient/data.hpp"

#include <algorithm>
#include <deque>
#include <map>
#include <set>

namespace amb {

// --------------------------------------------------------------------------- sequences

bool visible(const Seq& s) {
    return std::any_of(s.begin(), s.end(), [](const Item& i) { return i.kind == Item::Kind::send || i.kind == Item::Kind::recv; });
}

namespace {

std::string item_string(const Item& i, const Naming& names) {
    switch (i.kind) {
        case Item::Kind::send: return show(send(i.chan, i.args), names);
        case Item::Kind::recv: return show(recv(i.chan, i.params), names);
        case Item::Kind::effect: return "{" + show(*i.eff, names) + "}";
        case Item::Kind::synced: return "⟨" + i.chan + "⟩";
    }
    return "?";
}

Item item_of(const Action& a) {
    Item i;
    switch (a.kind) {
        case Action::Kind::send: i.kind = Item::Kind::send; i.chan = a.name; i.args = a.args; break;
        case Action::Kind::recv: i.kind = Item::Kind::recv; i.chan = a.name; i.params = a.params; break;
        case Action::Kind::effect: i.kind = Item::Kind::effect; i.eff = a.effect; break;
        default: break;
    }
    return i;
}

bool complementary(const Item& a, const Item& b) {
    auto act = [](const Item& i) { return i.kind == Item::Kind::send || i.kind == Item::Kind::recv; };
    if (!act(a) || !act(b) || a.chan != b.chan) return false;
    if (a.kind == Item::Kind::send && b.kind == Item::Kind::recv) return a.args.size() == b.params.size();
    if (a.kind == Item::Kind::recv && b.kind == Item::Kind::send) return a.params.size() == b.args.size();
    return false;
}

/// x⃗ := e⃗, the effects of a synchronisation.
void transfer(const Item& a, const Item& b, Seq& out) {
    const Item& s = a.kind == Item::Kind::send ? a : b;
    const Item& r = a.kind == Item::Kind::send ? b : a;
    Item mark;
    mark.kind = Item::Kind::synced;
    mark.chan = s.chan;
    out.push_back(std::move(mark));
    for (std::size_t k = 0; k < s.args.size(); ++k) {
        Item e;
        e.kind = Item::Kind::effect;
        e.eff = Effect::assign(r.params[k], s.args[k]);
        out.push_back(std::move(e));
    }
}

void merge(const Seq& a, std::size_t i, const Seq& b, std::size_t j, bool synced, Seq& cur,
           std::map<std::string, Seq>& out) {
    if (i == a.size() && j == b.size()) {
        if (synced) out.emplace(show(cur), cur);
        return;
    }
    if (i < a.size()) {
        cur.push_back(a[i]);
        merge(a, i + 1, b, j, synced, cur, out);
        cur.pop_back();
    }
    if (j < b.size()) {
        cur.push_back(b[j]);
        merge(a, i, b, j + 1, synced, cur, out);
        cur.pop_back();
    }
    if (i < a.size() && j < b.size() && complementary(a[i], b[j])) {
        const std::size_t n = cur.size();
        transfer(a[i], b[j], cur);
        merge(a, i + 1, b, j + 1, true, cur, out);
        cur.resize(n);
    }
}

std::vector<P> body_elements(const P& amb) {
    const P& b = amb->body();
    if (b->kind() == Proc::Kind::nil) return {};
    if (b->kind() == Proc::Kind::par) return b->kids();
    return {b};
}

bool mentions(const Seq& s, const std::set<std::string>& chans) {
    return std::any_of(s.begin(), s.end(), [&](const Item& i) {
        return (i.kind == Item::Kind::send || i.kind == Item::Kind::recv) && chans.contains(i.chan);
    });
}

}  // namespace

std::string show(const Seq& s, const Naming& names) {
    if (s.empty()) return "τ";
    std::string out;
    if (!visible(s)) out = "τ";
    for (const Item& i : s) {
        if (!out.empty() && !(out == "τ" && i.kind == Item::Kind::effect)) out += ' ';
        out += item_string(i, names);
    }
    return out;
}

std::vector<Seq> sync(const Seq& a, const Seq& b) {
    std::map<std::string, Seq> out;
    Seq cur;
    merge(a, 0, b, 0, false, cur, out);
    std::vector<Seq> v;
    for (auto& [k, s] : out) v.push_back(std::move(s));
    return v;
}

// --------------------------------------------------------------------------- Multi-CCS moves

std::vector<std::pair<Seq, P>> element_moves(const P& e, const Defs& defs) {
    std::vector<std::pair<Seq, P>> out;
    if (e->kind() == Proc::Kind::sum) {
        for (const P& b : e->kids())
            for (auto& m : element_moves(b, defs)) out.push_back(std::move(m));
        return out;
    }
    if (e->kind() != Proc::Kind::prefix) return out;
    const Action& a = e->action();
    if (a.capability()) return out;
    Seq head;
    if (a.kind != Action::Kind::tau) head.push_back(item_of(a));
    if (!e->strong()) {
        out.emplace_back(std::move(head), e->body());
        return out;
    }
    // strong prefix: the continuation must move, and the step is ⌊α⌋σ (S-Pref1..3)
    std::vector<std::string> nus;
    std::set<std::string> taken = free_names(e->body(), defs);
    const std::vector<P> level = active_elements(e->body(), defs, nus, taken);
    const std::set<std::string> restricted(nus.begin(), nus.end());
    for (LevelMove& m : level_moves(level, defs)) {
        if (mentions(m.seq, restricted)) continue;  // S-Res
        Seq s = head;
        s.insert(s.end(), m.seq.begin(), m.seq.end());
        P cont = par(m.result);
        for (auto it = nus.rbegin(); it != nus.rend(); ++it) cont = res(*it, cont);
        out.emplace_back(std::move(s), std::move(cont));
    }
    return out;
}

std::vector<LevelMove> level_moves(const std::vector<P>& level, const Defs& defs) {
    std::vector<std::vector<std::pair<Seq, P>>> single(level.size());
    for (std::size_t i = 0; i < level.size(); ++i) single[i] = element_moves(level[i], defs);

    struct Partial {
        Seq seq;
        std::map<std::size_t, P> repl;
    };
    auto key = [](const Partial& p) {
        std::string k = show(p.seq);
        for (const auto& [i, q] : p.repl) k += "|" + std::to_string(i) + "=" + q->key();
        return k;
    };
    std::set<std::string> seen;
    std::deque<Partial> todo;
    std::vector<Partial> all;
    for (std::size_t i = 0; i < level.size(); ++i)
        for (const auto& [s, c] : single[i]) {
            Partial p{s, {{i, c}}};
            if (seen.insert(key(p)).second) todo.push_back(std::move(p));
        }
    while (!todo.empty()) {
        Partial p = std::move(todo.front());
        todo.pop_front();
        if (visible(p.seq))
            for (std::size_t j = 0; j < level.size(); ++j) {
                if (p.repl.contains(j)) continue;
                for (const auto& [s, c] : single[j]) {
                    if (!visible(s)) continue;
                    for (Seq& r : sync(p.seq, s)) {
                        Partial q{std::move(r), p.repl};
                        q.repl[j] = c;
                        if (seen.insert(key(q)).second) todo.push_back(std::move(q));
                    }
                }
            }
        all.push_back(std::move(p));
    }
    std::vector<LevelMove> out;
    for (Partial& p : all) {
        LevelMove m;
        m.seq = std::move(p.seq);
        for (std::size_t i = 0; i < level.size(); ++i) {
            auto it = p.repl.find(i);
            if (it == p.repl.end()) m.result.push_back(level[i]);
            else {
                m.participants.push_back(i);
                m.result.push_back(it->second);
            }
        }
        out.push_back(std::move(m));
    }
    return out;
}

// --------------------------------------------------------------------------- reductions

namespace {

/// Capabilities offered by an element (a prefix, or the branches of a choice).
std::vector<std::pair<Action, P>> offers(const P& e) {
    std::vector<std::pair<Action, P>> out;
    if (e->kind() == Proc::Kind::prefix && e->action().capability()) out.emplace_back(e->action(), e->body());
    if (e->kind() == Proc::Kind::sum)
        for (const P& b : e->kids())
            for (auto& o : offers(b)) out.push_back(std::move(o));
    return out;
}

std::vector<P> without(const std::vector<P>& v, std::initializer_list<std::size_t> idx) {
    std::vector<P> out;
    for (std::size_t i = 0; i < v.size(); ++i)
        if (std::find(idx.begin(), idx.end(), i) == idx.end()) out.push_back(v[i]);
    return out;
}

std::string join(const std::string& path, const std::string& n) { return path.empty() ? n : path + "/" + n; }

void finish(Step& s) {
    s.key = s.rule + "@" + s.where + ":" + s.text;
    for (const Effect& e : s.effects) s.key += ";" + show(e);
}

using Raw = std::vector<std::pair<Step, std::vector<P>>>;

/// local: every alternative of e (strong prefixes followed) is τ or an effect on private registers only
bool local_element(const P& e, const Options& opt, bool tests) {
    auto priv = [&](nat x) { return x < opt.private_registers.size() && opt.private_registers[x]; };
    switch (e->kind()) {
        case Proc::Kind::sum:
            for (const P& k : e->kids())
                if (!local_element(k, opt, tests)) return false;
            return !e->kids().empty();
        case Proc::Kind::prefix: {
            const Action& a = e->action();
            bool ok = false;
            if (a.kind == Action::Kind::tau) ok = tests;
            else if (a.kind == Action::Kind::effect && a.effect) {
                const Effect& f = *a.effect;
                switch (f.kind) {
                    case Effect::Kind::assign:
                        ok = priv(f.reg);
                        if (ok && f.value)
                            for (nat x : reads(*f.value)) ok = ok && priv(x);
                        break;
                    case Effect::Kind::input: ok = tests && priv(f.reg); break;
                    case Effect::Kind::guard:
                        ok = tests && f.cond.has_value();
                        if (ok)
                            for (nat x : reads(*f.cond)) ok = ok && priv(x);
                        break;
                    case Effect::Kind::event:
                        ok = f.event.rfind("abort", 0) != 0 && opt.observed.find(f.event) == std::string::npos;
                        break;
                }
            }
            // a transaction goes on: its continuation must be local too
            if (ok && e->strong()) ok = local_element(e->body(), opt, tests);
            return ok;
        }
        default: return false;
    }
}

Raw reduce(const std::vector<P>& level, const std::string& path, const Defs& defs, bool visible_ok,
           const std::set<std::string>& restricted, const Options* opt = nullptr) {
    Raw out;
    // Com (and Vis at the top level of an open system)
    for (LevelMove& m : level_moves(level, defs)) {
        Step s;
        const bool vis = visible(m.seq);
        if (vis && (!visible_ok || mentions(m.seq, restricted))) continue;
        s.rule = vis ? "Vis" : "Com";
        s.where = path;
        std::string synced;
        for (const Item& i : m.seq) {
            if (i.kind == Item::Kind::effect) s.effects.push_back(*i.eff);
            if (i.kind == Item::Kind::synced) synced += (synced.empty() ? "" : ",") + i.chan;
        }
        if (vis) {
            for (const Item& i : m.seq)
                if (i.kind == Item::Kind::send || i.kind == Item::Kind::recv) s.seq.push_back(i);
            s.text = show(s.seq);
        } else {
            s.text = "τ";
        }
        if (!synced.empty()) s.text += "⟨" + synced + "⟩";
        s.alone = !vis && synced.empty() && m.participants.size() == 1 && level[m.participants[0]]->kind() == Proc::Kind::prefix;
        if (!vis && m.participants.size() == 1) {
            // (the process: the element of its ambient's level, by position -- a component, a lock, a client)
            s.who = path + "#" + std::to_string(m.participants[0]);
            if (opt && !opt->private_registers.empty() && synced.empty())
                s.local = local_element(level[m.participants[0]], *opt, opt->reduce_local_choices);
        }
        finish(s);
        out.emplace_back(std::move(s), std::move(m.result));
    }
    for (std::size_t i = 0; i < level.size(); ++i) {
        const P& e = level[i];
        // inside an ambient
        if (e->kind() == Proc::Kind::amb) {
            for (auto& [s, sub] : reduce(body_elements(e), join(path, e->name()), defs, false, restricted, opt)) {
                std::vector<P> nl = level;
                nl[i] = ambient(e->name(), par(std::move(sub)));
                out.emplace_back(std::move(s), std::move(nl));
            }
        }
        // Open: open n.P | n[Q] → P | Q
        for (const auto& [a, cont] : offers(e)) {
            if (a.kind != Action::Kind::open) continue;
            for (std::size_t j = 0; j < level.size(); ++j) {
                if (j == i || level[j]->kind() != Proc::Kind::amb || level[j]->name() != a.name) continue;
                std::vector<P> nl = without(level, {i, j});
                nl.push_back(cont);
                for (const P& q : body_elements(level[j])) nl.push_back(q);
                Step s{"Open", path, "open " + a.name, {}, {}, {}};
                finish(s);
                out.emplace_back(std::move(s), std::move(nl));
            }
        }
        if (e->kind() != Proc::Kind::amb) continue;
        const std::vector<P> inner = body_elements(e);
        // In: n[in m.P | Q] | m[R] → m[n[P | Q] | R]
        for (std::size_t k = 0; k < inner.size(); ++k)
            for (const auto& [a, cont] : offers(inner[k])) {
                if (a.kind != Action::Kind::in) continue;
                for (std::size_t l = 0; l < level.size(); ++l) {
                    if (l == i || level[l]->kind() != Proc::Kind::amb || level[l]->name() != a.name) continue;
                    std::vector<P> moved = without(inner, {k});
                    moved.push_back(cont);
                    std::vector<P> host = body_elements(level[l]);
                    host.push_back(ambient(e->name(), par(std::move(moved))));
                    std::vector<P> nl = without(level, {i, l});
                    nl.push_back(ambient(a.name, par(std::move(host))));
                    Step s{"In", path, e->name() + " in " + a.name, {}, {}, {}};
                    finish(s);
                    out.emplace_back(std::move(s), std::move(nl));
                }
            }
        // Out: m[n[out m.P | Q] | R] → n[P | Q] | m[R]
        for (std::size_t l = 0; l < inner.size(); ++l) {
            if (inner[l]->kind() != Proc::Kind::amb) continue;
            const std::vector<P> nested = body_elements(inner[l]);
            for (std::size_t k = 0; k < nested.size(); ++k)
                for (const auto& [a, cont] : offers(nested[k])) {
                    if (a.kind != Action::Kind::out || a.name != e->name()) continue;
                    std::vector<P> moved = without(nested, {k});
                    moved.push_back(cont);
                    std::vector<P> nl = without(level, {i});
                    nl.push_back(ambient(e->name(), par(without(inner, {l}))));
                    nl.push_back(ambient(inner[l]->name(), par(std::move(moved))));
                    Step s{"Out", path, inner[l]->name() + " out " + e->name(), {}, {}, {}};
                    finish(s);
                    out.emplace_back(std::move(s), std::move(nl));
                }
        }
    }
    return out;
}

}  // namespace

namespace {

/// The ambient that moves, or is opened, in a mobility step.
std::string mover(const Step& s) {
    if (s.rule == "Open") return s.text.substr(5);  // "open n"
    if (s.rule == "In" || s.rule == "Out") return s.text.substr(0, s.text.find(' '));
    return {};
}

}  // namespace

namespace {
/// the locks held in a level (and in its ambients): their registers, private to their holders here
void held_locks(const std::vector<P>& level, Options& opt) {
    for (const P& e : level) {
        if (e->kind() == Proc::Kind::amb) {
            held_locks(body_elements(e), opt);
        } else if (e->kind() == Proc::Kind::prefix && e->action().kind == Action::Kind::recv) {
            auto it = opt.lock_of.find(e->action().name);
            if (it != opt.lock_of.end() && it->second < opt.private_registers.size()) opt.private_registers[it->second] = true;
        }
    }
}
}  // namespace

std::vector<std::pair<Step, Term>> reductions(const Term& t, const Defs& defs, Options opt) {
    std::vector<std::pair<Step, Term>> out;
    if (!opt.lock_of.empty() && !opt.private_registers.empty()) held_locks(t.level, opt);
    const std::set<std::string> restricted(t.nus.begin(), t.nus.end());
    auto raw = reduce(t.level, "", defs, !opt.closed, restricted, &opt);
    if (!opt.confluent_prefixes.empty())
        for (auto& [s, level] : raw) {
            const std::string m = mover(s);
            if (m.empty()) continue;
            for (const auto& p : opt.confluent_prefixes)
                if (m.rfind(p, 0) == 0) {
                    out.emplace_back(s, normalize(t.nus, level, defs));
                    return out;  // a confluent, invisible move: the only step taken
                }
        }
    // (the local steps are only marked: the data semantics choose the ample set among the enabled ones)
    // a private handshake (go#k) with private effects: the only step taken
    if (!opt.private_registers.empty())
        for (auto& [s, level] : raw) {
            if (s.rule != "Com" || s.text.find("⟨") == std::string::npos) continue;
            const std::string chans = s.text.substr(s.text.find("⟨"));
            bool fixed = false;
            for (const auto& p : opt.confluent_channels) fixed = fixed || chans.find("⟨" + p) == 0;
            if (!fixed || chans.find(',') != std::string::npos) continue;
            bool own = true;
            for (const Effect& e : s.effects) {
                own = own && e.kind == Effect::Kind::assign && e.reg < opt.private_registers.size() && opt.private_registers[e.reg];
                if (own && e.value)
                    for (nat x : reads(*e.value)) own = own && x < opt.private_registers.size() && opt.private_registers[x];
            }
            if (!own) continue;
            out.emplace_back(s, normalize(t.nus, level, defs));
            return out;
        }
    for (auto& [s, level] : raw) out.emplace_back(std::move(s), normalize(t.nus, level, defs));
    return out;
}

std::string step_action(const Step& s, const Naming& names) {
    std::string out = s.where.empty() ? "" : s.where + ": ";
    if (s.rule == "Vis") out += show(s.seq, names);
    else out += s.text;
    for (const Effect& e : s.effects) {
        if (e.kind == Effect::Kind::event) out += " @" + e.event;
        else out += " {" + show(e, names) + "}";
    }
    return out;
}

AmbientSemantics::AmbientSemantics(Defs defs, Options opt) : defs_(std::move(defs)), opt_(opt) {
    using Rec = language_semantics<Term, Step, Term>;
    const Defs d = defs_;  // captured by value: the rule stays valid if the object is copied
    const Options o = opt_;
    // One rule: every reduction of the normal form (the leaf rule of each
    // derivation -- Com, In, Out, Open -- is recorded in the label).
    add_rule([](const std::shared_ptr<Term>&) { return true; },
             [d, o](Rec*, const std::shared_ptr<Term>& t) {
                 std::vector<std::pair<Step, std::shared_ptr<Term>>> out;
                 for (auto& [s, n] : reductions(*t, d, o)) out.emplace_back(std::move(s), std::make_shared<Term>(std::move(n)));
                 return out;
             });
}

GraphLTS<Term> process_lts(const P& p, const Defs& defs, std::size_t max_states, Options opt, const Naming& names) {
    AmbientSemantics sem(defs, opt);
    auto start = std::make_shared<Term>(normalize(p, defs));
    return small_step_to_lts(
        sem, start, [&](const Step& s) { return step_action(s, names); },
        [&](const Term& t) { return t.key; }, max_states);
}

}  // namespace amb
