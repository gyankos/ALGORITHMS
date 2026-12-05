// formallogic -- concrete and symbolic (FRA-style) interpretation of registers.
// GNU GPL v3 or later (see COPYING).
#include "ambient/data.hpp"

#include <algorithm>
#include <stdexcept>

namespace amb {

template <class S>
void ample(std::vector<std::pair<DataStep, S>>& out);

/// The steps the external functions (verified private functions) of e run on this store: they are
/// one step of the LTS, their own cost is added to it (the label's {cost +N}).
std::size_t extern_cost(const mdf::Expr& e, const mdf::Store& store, const mdf::MathConfig& math) {
    std::size_t n = 0;
    if (const auto* a = std::get_if<mdf::Expr::App>(&e.node())) {
        for (const auto& x : a->args) n += extern_cost(x, store, math);
        if (a->ext && a->ext->cost) {
            std::vector<mdf::Number> values;
            for (const auto& x : a->args) values.push_back(mdf::eval(x, store, math).value);
            n += a->ext->cost(values);
        }
    } else if (const auto* v = std::get_if<mdf::Expr::Val>(&e.node())) {
        n += extern_cost(v->lhs, store, math) + extern_cost(v->rhs, store, math);
    }
    return n;
}

// --------------------------------------------------------------------------- registers

nat RegisterTable::add(Register r) {
    if (by_name_.contains(r.name)) throw std::invalid_argument("register " + r.name + " already declared");
    const nat id = static_cast<nat>(regs_.size());
    by_name_.emplace(r.name, id);
    regs_.push_back(std::move(r));
    return id;
}

void RegisterTable::machine(nat x, mdf::Machine m) {
    Register& r = regs_.at(x);
    r.machine = m;
    if (r.init) r.init = mdf::to_machine(*r.init, m).value;
}

std::optional<nat> RegisterTable::find(const std::string& name) const {
    auto it = by_name_.find(name);
    if (it == by_name_.end()) return std::nullopt;
    return it->second;
}

Naming RegisterTable::naming() const {
    std::vector<std::string> names;
    for (const Register& r : regs_) names.push_back(r.name);
    return [names](nat x) { return x < names.size() ? names[x] : "x" + std::to_string(x); };
}

mdf::Store RegisterTable::initial_store() const {
    mdf::Store s;
    for (nat x = 0; x < regs_.size(); ++x)
        if (regs_[x].init) s[x] = *regs_[x].init;
    return s;
}

namespace {

void reads_rec(const Expr& e, std::set<nat>& out) {
    const auto& n = e.node();
    if (auto v = std::get_if<Expr::Var>(&n)) out.insert(v->id);
    else if (auto v = std::get_if<Expr::Val>(&n)) { reads_rec(v->lhs, out); reads_rec(v->rhs, out); }
    else if (auto a = std::get_if<Expr::App>(&n)) for (const Expr& x : a->args) reads_rec(x, out);
}

void reads_rec(const BExpr& b, std::set<nat>& out) {
    const auto& n = b.node();
    if (auto v = std::get_if<BExpr::Not>(&n)) reads_rec(v->arg, out);
    else if (auto v = std::get_if<BExpr::BVal>(&n)) { reads_rec(v->lhs, out); reads_rec(v->rhs, out); }
    else if (auto v = std::get_if<BExpr::AVal>(&n)) { reads_rec(v->lhs, out); reads_rec(v->rhs, out); }
}

}  // namespace

std::set<nat> reads(const Expr& e) {
    std::set<nat> out;
    reads_rec(e, out);
    return out;
}
std::set<nat> reads(const BExpr& b) {
    std::set<nat> out;
    reads_rec(b, out);
    return out;
}

// --------------------------------------------------------------------------- aborts

Term aborted_term(const std::string& reason) {
    Term t;
    t.key = "⊥ aborted: " + reason;
    return t;
}

bool is_aborted(const Term& t) { return t.key.rfind("⊥ aborted", 0) == 0; }

namespace {

std::optional<std::string> abort_reason(const Step& s) {
    for (const Effect& e : s.effects)
        if (e.kind == Effect::Kind::event && e.event.rfind("abort:", 0) == 0) return e.event.substr(6);
    return std::nullopt;
}

}  // namespace

// --------------------------------------------------------------------------- concrete

namespace {

std::string store_text(const mdf::Store& s, const RegisterTable* regs) {
    std::string out = "{";
    bool first = true;
    for (const auto& [x, v] : s) {
        out += first ? "" : ", ";
        out += (regs && x < regs->size() ? (*regs)[x].name : "x" + std::to_string(x)) + "=" + v.to_string();
        first = false;
    }
    return out + "}";
}

void key_concrete(Concrete& c) {
    c.key = c.term.key + " " + store_text(c.store, nullptr) + " H{";
    for (const auto& v : c.history) c.key += v.to_string() + ",";
    c.key += "} k=" + std::to_string(c.next_input);
    for (const auto& [a, k] : c.cursors) c.key += " " + a + "=" + std::to_string(k);
}

}  // namespace

std::string show(const Concrete& c, const RegisterTable& regs) {
    return "⟨" + show(c.term, regs.naming()) + ", " + store_text(c.store, &regs) + "⟩";
}

Concrete initial_concrete(const P& p, const Defs& defs, const RegisterTable& regs) {
    Concrete c{normalize(p, defs), regs.initial_store(), {}, 0, {}, {}};
    key_concrete(c);
    return c;
}

std::vector<std::pair<DataStep, Concrete>> concrete_steps(const Concrete& c, const Defs& defs, const RegisterTable& regs,
                                                          const Inputs& inputs, const mdf::MathConfig& math, const Options& opt) {
    std::vector<std::pair<DataStep, Concrete>> out;
    const Naming names = regs.naming();
    std::set<mdf::Number> initial_values;
    for (const auto& [x, v] : regs.initial_store()) initial_values.insert(v);
    for (auto& [step, term] : reductions(c.term, defs, opt)) {
        Concrete d{std::move(term), c.store, c.history, c.next_input, c.cursors, {}};
        DataStep ds{step, step_action(Step{step.rule, step.where, step.text, {}, step.seq, {}}, names), 1, {}};
        bool enabled = true;
        for (const Effect& e : step.effects) {
            switch (e.kind) {
                case Effect::Kind::guard: {
                    const mdf::SafeBool b = mdf::eval(*e.cond, d.store, math);
                    if (!b.admissible && ds.admissible) { ds.admissible = 0; ds.reason = b.reason; }
                    if (!b.value) enabled = false;
                    ds.action += " [" + show(*e.cond, names) + "]";
                    break;
                }
                case Effect::Kind::assign: {
                    const std::size_t extra = extern_cost(*e.value, d.store, math);
                    mdf::Safe v = mdf::eval(*e.value, d.store, math);
                    if (!v.admissible && ds.admissible) { ds.admissible = 0; ds.reason = v.reason; }
                    // stored as the register's kind holds it: a machine integer, a binary64
                    if (regs[e.reg].machine != mdf::Machine::exact) {
                        const mdf::Safe m = mdf::to_machine(v.value, regs[e.reg].machine);
                        if (!m.admissible && ds.admissible) { ds.admissible = 0; ds.reason = names(e.reg) + ": " + m.reason; }
                        v.value = m.value;
                    }
                    d.store[e.reg] = v.value;
                    ds.action += " {" + names(e.reg) + ":=" + v.value.to_string() + "}";
                    if (extra) ds.action += " {cost +" + std::to_string(extra) + "}";
                    break;
                }
                case Effect::Kind::input: {
                    const std::string& owner = regs[e.reg].owner;
                    const bool own = inputs.by_ambient.contains(owner);
                    const auto& word = inputs.word(owner);
                    std::size_t& cursor = own ? d.cursors[owner] : d.next_input;
                    if (cursor >= word.size()) { enabled = false; break; }
                    const mdf::Safe in = mdf::to_machine(word[cursor], regs[e.reg].machine);
                    if (!in.admissible && ds.admissible) { ds.admissible = 0; ds.reason = names(e.reg) + ": " + in.reason; }
                    const mdf::Number& v = in.value;
                    bool ok = true;
                    if (e.mode == InputMode::local_fresh)
                        for (const auto& [x, w] : d.store) ok = ok && !(w == v);
                    if (e.mode == InputMode::global_fresh) ok = !d.history.contains(v) && !initial_values.contains(v);
                    if (!ok) { enabled = false; break; }
                    d.store[e.reg] = v;
                    d.history.insert(v);
                    ++cursor;
                    ds.action += " {read " + names(e.reg) + "=" + v.to_string() + "}";
                    break;
                }
                case Effect::Kind::event: ds.action += " @" + e.event; break;
            }
            if (!enabled) break;
        }
        if (!enabled) continue;
        if (auto why = abort_reason(step)) d.term = aborted_term(*why);
        // an inadmissible operation (atan2(0, 0), an overflow, an infinite float read back, …) aborts
        // the run at verification: the argument is outside the operation's domain (at run time the
        // generated code takes the safe value and reports it, so it never crashes)
        if (!ds.admissible) {
            d.term = aborted_term("inadmissible: " + ds.reason);
            ds.action += " ⚠ inadmissible: " + ds.reason;
        }
        key_concrete(d);
        out.emplace_back(std::move(ds), std::move(d));
    }
    ample(out);
    return out;
}

ConcreteSemantics::ConcreteSemantics(Defs defs, RegisterTable regs, Inputs inputs, mdf::MathConfig math, Options opt) {
    using Rec = language_semantics<Concrete, DataStep, Concrete>;
    add_rule([](const std::shared_ptr<Concrete>&) { return true; },
             [defs, regs, inputs, math, opt](Rec*, const std::shared_ptr<Concrete>& c) {
                 std::vector<std::pair<DataStep, std::shared_ptr<Concrete>>> out;
                 for (auto& [s, d] : concrete_steps(*c, defs, regs, inputs, math, opt))
                     out.emplace_back(std::move(s), std::make_shared<Concrete>(std::move(d)));
                 return out;
             });
}

GraphLTS<Concrete> concrete_lts(const P& p, const Defs& defs, const RegisterTable& regs, Inputs inputs,
                                std::size_t max_states, mdf::MathConfig math, Options opt) {
    ConcreteSemantics sem(defs, regs, std::move(inputs), math, std::move(opt));
    auto start = std::make_shared<Concrete>(initial_concrete(p, defs, regs));
    // states are named with the registers' names (unique, so the naming is injective)
    return small_step_to_lts(sem, start, [](const DataStep& s) { return s.action; },
                             [&regs](const Concrete& c) {
                                 std::string h;
                                 for (const auto& v : c.history) h += (h.empty() ? "" : ",") + v.to_string();
                                 std::string k = " k=" + std::to_string(c.next_input);
                                 for (const auto& [a, n] : c.cursors) k += " " + a + "=" + std::to_string(n);
                                 return show(c, regs) + " H{" + h + "}" + k;
                             },
                             max_states);
}

// --------------------------------------------------------------------------- symbolic

namespace {

void canonical(std::vector<long>& cls) {
    // relabel each class by its least member
    std::map<long, long> least;
    for (std::size_t x = 0; x < cls.size(); ++x)
        if (cls[x] >= 0 && !least.contains(cls[x])) least[cls[x]] = static_cast<long>(x);
    for (auto& c : cls)
        if (c >= 0) c = least[c];
}

void key_symbolic(Symbolic& s) {
    s.key = s.term.key + " ≡{";
    for (std::size_t x = 0; x < s.cls.size(); ++x)
        if (s.cls[x] >= 0) s.key += std::to_string(x) + ":" + std::to_string(s.cls[x]) + ",";
    s.key += "}";
}

/// x leaves its class and becomes defined, in a class of its own.
void alone(std::vector<long>& cls, nat x) {
    cls[x] = -1;
    canonical(cls);           // the others of x's former class keep their least member
    cls[x] = static_cast<long>(x);  // no other class is labelled x: labels are members
}

/// x leaves its class and joins the class of y (y defined, y != x).
void join_to(std::vector<long>& cls, nat x, nat y) {
    cls[x] = -1;
    canonical(cls);
    cls[x] = cls[y];
    canonical(cls);
}

std::optional<bool> decide_rec(const BExpr& b, const std::vector<long>& cls) {
    const auto& n = b.node();
    if (std::holds_alternative<BExpr::TT>(n)) return true;
    if (std::holds_alternative<BExpr::FF>(n)) return false;
    if (auto v = std::get_if<BExpr::Not>(&n)) {
        auto r = decide_rec(v->arg, cls);
        if (r) return !*r;
        return std::nullopt;
    }
    if (auto v = std::get_if<BExpr::BVal>(&n)) {
        auto l = decide_rec(v->lhs, cls), r = decide_rec(v->rhs, cls);
        if (v->op == mdf::Bop::aand) {
            if ((l && !*l) || (r && !*r)) return false;
            if (l && r) return true;
        } else {
            if ((l && *l) || (r && *r)) return true;
            if (l && r) return false;
        }
        return std::nullopt;
    }
    const auto& a = std::get<BExpr::AVal>(n);
    const auto* x = std::get_if<Expr::Var>(&a.lhs.node());
    const auto* y = std::get_if<Expr::Var>(&a.rhs.node());
    if (x && y && x->id < cls.size() && y->id < cls.size() && cls[x->id] >= 0 && cls[x->id] == cls[y->id]) {
        switch (a.op) {
            case mdf::Rop::Eq: case mdf::Rop::Le: case mdf::Rop::Ge: return true;
            case mdf::Rop::Ne: case mdf::Rop::Lt: case mdf::Rop::Gt: return false;
        }
    }
    if (reads(b).empty()) return mdf::eval(b, {}).value;  // closed test
    return std::nullopt;
}

}  // namespace

std::optional<bool> decide(const BExpr& b, const std::vector<long>& cls) { return decide_rec(b, cls); }

std::string show(const Symbolic& s, const RegisterTable& regs) {
    std::map<long, std::vector<std::string>> classes;
    for (std::size_t x = 0; x < s.cls.size(); ++x)
        if (s.cls[x] >= 0) classes[s.cls[x]].push_back(regs[static_cast<nat>(x)].name);
    std::string out = "⟨" + show(s.term, regs.naming()) + ", ";
    bool first = true;
    for (const auto& [c, xs] : classes) {
        out += first ? "" : " ";
        out += "{";
        for (std::size_t i = 0; i < xs.size(); ++i) out += (i ? "=" : "") + xs[i];
        out += "}";
        first = false;
    }
    return out + "⟩";
}

Symbolic initial_symbolic(const P& p, const Defs& defs, const RegisterTable& regs) {
    Symbolic s{normalize(p, defs), std::vector<long>(regs.size(), -1), {}};
    // registers with structurally equal initial values are known equal
    std::vector<std::pair<mdf::Number, nat>> inits;
    for (nat x = 0; x < regs.size(); ++x)
        if (regs[x].init) {
            long c = static_cast<long>(x);
            for (const auto& [v, y] : inits)
                if (v == *regs[x].init) { c = s.cls[y]; break; }
            s.cls[x] = c;
            inits.emplace_back(*regs[x].init, x);
        }
    canonical(s.cls);
    key_symbolic(s);
    return s;
}

std::vector<std::pair<DataStep, Symbolic>> symbolic_steps(const Symbolic& s, const Defs& defs, const RegisterTable& regs, const Options& opt) {
    std::vector<std::pair<DataStep, Symbolic>> out;
    const Naming names = regs.naming();
    for (auto& [step, term] : reductions(s.term, defs, opt)) {
        struct Branch { std::vector<long> cls; std::string action; };
        std::vector<Branch> branches{{s.cls, step_action(Step{step.rule, step.where, step.text, {}, step.seq, {}}, names)}};
        for (const Effect& e : step.effects) {
            std::vector<Branch> next;
            for (Branch& b : branches) {
                switch (e.kind) {
                    case Effect::Kind::guard: {
                        const auto d = decide(*e.cond, b.cls);
                        if (d && !*d) break;  // infeasible
                        b.action += " [" + show(*e.cond, names) + "]";
                        next.push_back(std::move(b));
                        break;
                    }
                    case Effect::Kind::assign: {
                        const auto* y = std::get_if<Expr::Var>(&e.value->node());
                        if (y && y->id < b.cls.size() && b.cls[y->id] >= 0) {
                            if (y->id != e.reg) join_to(b.cls, e.reg, y->id);
                        } else {
                            alone(b.cls, e.reg);
                        }
                        b.action += " {" + names(e.reg) + ":=" + show(*e.value, names) + "}";
                        next.push_back(std::move(b));
                        break;
                    }
                    case Effect::Kind::input: {
                        if (e.mode == InputMode::any) {
                            std::set<long> classes;
                            for (long c : b.cls) if (c >= 0) classes.insert(c);
                            for (long c : classes) {
                                Branch k = b;
                                // the value of class c; if c is x's own class (x its least
                                // member), x reads its own value again: nothing changes
                                const nat rep = static_cast<nat>(c);
                                if (rep != e.reg) join_to(k.cls, e.reg, rep);
                                k.action += " {read " + names(e.reg) + "=" + names(rep) + "}";
                                next.push_back(std::move(k));
                            }
                        }
                        Branch k = b;
                        alone(k.cls, e.reg);
                        k.action += std::string(" {read ") + names(e.reg) + (e.mode == InputMode::global_fresh ? "⊛}" : "•}");
                        next.push_back(std::move(k));
                        break;
                    }
                    case Effect::Kind::event:
                        b.action += " @" + e.event;
                        next.push_back(std::move(b));
                        break;
                }
            }
            branches = std::move(next);
        }
        const auto why = abort_reason(step);
        for (Branch& b : branches) {
            Symbolic d{why ? aborted_term(*why) : term, std::move(b.cls), {}};
            key_symbolic(d);
            out.emplace_back(DataStep{step, std::move(b.action), 1, {}}, std::move(d));
        }
    }
    ample(out);
    return out;
}

SymbolicSemantics::SymbolicSemantics(Defs defs, RegisterTable regs, Options opt) {
    using Rec = language_semantics<Symbolic, DataStep, Symbolic>;
    add_rule([](const std::shared_ptr<Symbolic>&) { return true; },
             [defs, regs, opt](Rec*, const std::shared_ptr<Symbolic>& c) {
                 std::vector<std::pair<DataStep, std::shared_ptr<Symbolic>>> out;
                 for (auto& [st, d] : symbolic_steps(*c, defs, regs, opt))
                     out.emplace_back(std::move(st), std::make_shared<Symbolic>(std::move(d)));
                 return out;
             });
}

GraphLTS<Symbolic> symbolic_lts(const P& p, const Defs& defs, const RegisterTable& regs, std::size_t max_states, Options opt) {
    SymbolicSemantics sem(defs, regs, std::move(opt));
    auto start = std::make_shared<Symbolic>(initial_symbolic(p, defs, regs));
    return small_step_to_lts(sem, start, [](const DataStep& s) { return s.action; },
                             [&regs](const Symbolic& c) { return show(c, regs); }, max_states);
}

bool abstracts(const Symbolic& s, const Concrete& c) {
    if (s.term.key != c.term.key) return false;
    for (std::size_t x = 0; x < s.cls.size(); ++x) {
        const bool defined = c.store.contains(static_cast<nat>(x));
        if (defined != (s.cls[x] >= 0)) return false;
        if (!defined) continue;
        const nat rep = static_cast<nat>(s.cls[x]);
        if (!(c.store.at(static_cast<nat>(x)) == c.store.at(rep))) return false;
    }
    return true;
}

}  // namespace amb

namespace amb {

/// The ample set (Options::private_registers): if some enabled step is a process's local one, the
/// enabled steps of that process alone -- they commute with every other step and are invisible
template <class S>
void ample(std::vector<std::pair<DataStep, S>>& out) {
    for (const auto& [d, s] : out)
        if (d.step.rule == "Com" && d.step.local) {
            const std::string who = d.step.who;
            std::vector<std::pair<DataStep, S>> keep;
            for (auto& x : out)
                if (x.first.step.rule == "Com" && x.first.step.local && x.first.step.who == who) keep.push_back(std::move(x));
            out = std::move(keep);
            return;
        }
}
template void ample<Concrete>(std::vector<std::pair<DataStep, Concrete>>&);
template void ample<Symbolic>(std::vector<std::pair<DataStep, Symbolic>>&);

}  // namespace amb
