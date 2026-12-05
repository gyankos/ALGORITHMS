// formallogic -- components of While functions compiled to finite-control mobile ambients.
// GNU GPL v3 or later (see COPYING).
#include "ambient/architecture.hpp"

#include <algorithm>
#include <functional>
#include <limits>
#include <sstream>
#include <unordered_map>
#include <stdexcept>

#include "mdf/program.hpp"

namespace amb::arch {

// =========================================================================== statements

Stm skip() { return {}; }
Stm assign(nat x, Expr e) {
    Stm s;
    s.kind = Stm::Kind::assign;
    s.var = x;
    s.value = std::move(e);
    return s;
}
Stm seq(std::vector<Stm> ss) {
    Stm s;
    s.kind = Stm::Kind::seq;
    s.kids = std::move(ss);
    return s;
}
Stm ite(BExpr b, Stm t, Stm f) {
    Stm s;
    s.kind = Stm::Kind::ite;
    s.cond = std::move(b);
    s.kids = {std::move(t), std::move(f)};
    return s;
}
Stm loop(BExpr b, Stm body) {
    Stm s;
    s.kind = Stm::Kind::loop;
    s.cond = std::move(b);
    s.kids = {std::move(body)};
    return s;
}
Stm call(nat x, std::string component, std::string function, std::vector<Expr> args) {
    Stm s = call(std::move(component), std::move(function), std::move(args));
    s.result = x;
    return s;
}
Stm call(std::string component, std::string function, std::vector<Expr> args) {
    Stm s;
    s.kind = Stm::Kind::call;
    s.component = std::move(component);
    s.function = std::move(function);
    s.args = std::move(args);
    return s;
}
Stm atomic(Stm body) {
    Stm s;
    s.kind = Stm::Kind::atomic;
    s.kids = {std::move(body)};
    return s;
}

Stm from_while(const mdf::Stm& w) {
    const auto& n = w.node();
    if (auto a = std::get_if<mdf::Stm::Assign>(&n)) return arch::assign(a->var, a->value);
    if (std::holds_alternative<mdf::Stm::Skip>(n)) return skip();
    if (auto c = std::get_if<mdf::Stm::Concat>(&n)) return seq({from_while(c->first), from_while(c->second)});
    if (auto i = std::get_if<mdf::Stm::Ifte>(&n)) return ite(i->cond, from_while(i->then_branch), from_while(i->else_branch));
    const auto& l = std::get<mdf::Stm::While>(n);
    return loop(l.cond, from_while(l.body));
}

std::string show(const Stm& s, const Naming& names, int indent) {
    const std::string pad(static_cast<std::size_t>(indent) * 2, ' ');
    auto reg = [&](nat x) { return names ? names(x) : "x" + std::to_string(x); };
    switch (s.kind) {
        case Stm::Kind::skip: return pad + "skip";
        case Stm::Kind::assign: return pad + reg(s.var) + " := " + amb::show(*s.value, names);
        case Stm::Kind::seq: {
            std::string out;
            for (std::size_t i = 0; i < s.kids.size(); ++i) out += (i ? ";\n" : "") + show(s.kids[i], names, indent);
            return out.empty() ? pad + "skip" : out;
        }
        case Stm::Kind::ite:
            return pad + "if " + amb::show(*s.cond, names) + " then\n" + show(s.kids[0], names, indent + 1) + "\n" + pad +
                   "else\n" + show(s.kids[1], names, indent + 1) + "\n" + pad + "fi";
        case Stm::Kind::loop:
            return pad + "while " + amb::show(*s.cond, names) + " do\n" + show(s.kids[0], names, indent + 1) + "\n" + pad + "od";
        case Stm::Kind::call: {
            std::string out = pad + (s.result ? reg(*s.result) + " := " : "") + s.component + "." + s.function + "(";
            for (std::size_t i = 0; i < s.args.size(); ++i) out += (i ? ", " : "") + amb::show(s.args[i], names);
            return out + ")";
        }
        case Stm::Kind::atomic: {
            std::string l;
            for (nat x : s.locks) l += (l.empty() ? "" : ", ") + reg(x);
            return pad + "atomic" + (l.empty() ? "" : " [" + l + "]") + " {\n" + show(s.kids[0], names, indent + 1) + "\n" +
                   pad + "}";
        }
    }
    return pad + "?";
}

// =========================================================================== helpers

std::string client_ambient(const std::string& name) { return "client_" + name; }

namespace {

Expr num(const mdf::Rational& q) { return mdf::Num(mdf::Number(q)); }

BExpr conj(BExpr a, BExpr b) { return mdf::BVal(std::move(a), mdf::Bop::aand, std::move(b)); }

/// Variables a statement reads / writes, by itself (calls: the arguments and the result).
void accesses(const Stm& s, std::set<nat>& r, std::set<nat>& w) {
    switch (s.kind) {
        case Stm::Kind::skip: break;
        case Stm::Kind::assign: {
            auto x = reads(*s.value);
            r.insert(x.begin(), x.end());
            w.insert(s.var);
            break;
        }
        case Stm::Kind::ite:
        case Stm::Kind::loop: {
            auto x = reads(*s.cond);
            r.insert(x.begin(), x.end());
            for (const Stm& k : s.kids) accesses(k, r, w);
            break;
        }
        case Stm::Kind::seq:
        case Stm::Kind::atomic:
            for (const Stm& k : s.kids) accesses(k, r, w);
            break;
        case Stm::Kind::call:
            for (const Expr& e : s.args) {
                auto x = reads(e);
                r.insert(x.begin(), x.end());
            }
            if (s.result) w.insert(*s.result);
            break;
    }
}

bool contains_call(const Stm& s) {
    if (s.kind == Stm::Kind::call) return true;
    return std::any_of(s.kids.begin(), s.kids.end(), contains_call);
}
bool contains_atomic(const Stm& s) {
    if (s.kind == Stm::Kind::atomic) return true;
    return std::any_of(s.kids.begin(), s.kids.end(), contains_atomic);
}

void for_each_call(const Stm& s, const std::function<void(const Stm&)>& f) {
    if (s.kind == Stm::Kind::call) f(s);
    for (const Stm& k : s.kids) for_each_call(k, f);
}

/// Pre-order numbering of the call sites of a statement.
void number_sites(const Stm& s, std::map<const Stm*, int>& out, int& n) {
    if (s.kind == Stm::Kind::call) out[&s] = n++;
    for (const Stm& k : s.kids) number_sites(k, out, n);
}

std::set<nat> intersect(const std::set<nat>& a, const std::set<nat>& b) {
    std::set<nat> out;
    std::set_intersection(a.begin(), a.end(), b.begin(), b.end(), std::inserter(out, out.end()));
    return out;
}

/// Atomic regions around each maximal call-free run of statements touching a racy variable.
Stm protect(const Stm& s, const std::set<nat>& racy, const std::string& where, const RegisterTable& regs,
        std::vector<std::string>* notes) {
    auto touches = [&](const Stm& x) {
        std::set<nat> r, w;
        accesses(x, r, w);
        r.insert(w.begin(), w.end());
        return intersect(r, racy);
    };
    if (s.kind == Stm::Kind::atomic) return s;
    if (!contains_call(s)) {
        auto t = touches(s);
        if (t.empty() || contains_atomic(s)) return s;
        Stm a = atomic(s);
        a.locks = t;
        return a;
    }
    switch (s.kind) {
        case Stm::Kind::seq: {
            std::vector<Stm> kids, run;
            auto flush = [&]() {
                if (run.empty()) return;
                Stm r = run.size() == 1 ? run[0] : seq(run);
                kids.push_back(protect(r, racy, where, regs, notes));
                run.clear();
            };
            for (const Stm& k : s.kids) {
                if (contains_call(k) || k.kind == Stm::Kind::atomic) {
                    flush();
                    kids.push_back(protect(k, racy, where, regs, notes));
                } else {
                    run.push_back(k);
                }
            }
            flush();
            return seq(std::move(kids));
        }
        case Stm::Kind::ite:
        case Stm::Kind::loop: {
            if (!intersect(reads(*s.cond), racy).empty())
                if (notes) notes->push_back(where + ": the test " + amb::show(*s.cond, regs.naming()) +
                                    " reads a racy variable outside an atomic region (it contains a call)");
            Stm t = s;
            for (Stm& k : t.kids) k = protect(k, racy, where, regs, notes);
            return t;
        }
        case Stm::Kind::call: {
            if (!touches(s).empty())
                if (notes) notes->push_back(where + ": the call to " + s.component + "." + s.function +
                                    " passes or receives a racy variable outside an atomic region");
            return s;
        }
        default: return s;
    }
}


}  // namespace

BExpr in_interval(const Expr& e, const Interval& range) {
    if (range.is_empty()) return mdf::ff();
    std::optional<BExpr> out;
    auto add = [&](BExpr b) { out = out ? conj(*out, std::move(b)) : std::move(b); };
    const auto& lo = range.lo();
    const auto& hi = range.hi();
    if (lo.finite()) add(mdf::AVal(e, lo.open ? mdf::Rop::Gt : mdf::Rop::Ge, num(lo.value)));
    if (hi.finite()) add(mdf::AVal(e, hi.open ? mdf::Rop::Lt : mdf::Rop::Le, num(hi.value)));
    return out ? *out : mdf::tt();
}

// =========================================================================== declarations

void Architecture::location(const std::string& name) {
    if (std::find(locations_.begin(), locations_.end(), name) != locations_.end())
        throw std::invalid_argument("location " + name + " already declared");
    locations_.push_back(name);
}

nat Architecture::variable(const std::string& location, const std::string& name, std::optional<mdf::Number> init,
                           std::optional<Interval> invariant, bool exact) {
    if (std::find(locations_.begin(), locations_.end(), location) == locations_.end())
        throw std::invalid_argument("unknown location " + location);
    const nat x = regs_.add(Register{location + "." + name, location, "", std::move(init), false});
    if (invariant) invariants_[x] = *invariant;
    if (exact) exact_.insert(x);
    return x;
}

void Architecture::component(const std::string& name, const std::string& location) {
    if (std::find(locations_.begin(), locations_.end(), location) == locations_.end())
        throw std::invalid_argument("unknown location " + location);
    for (const Component& c : components_)
        if (c.name == name) throw std::invalid_argument("component " + name + " already declared");
    components_.push_back(Component{name, location, {}});
}

const Component& Architecture::component(const std::string& name) const {
    for (const Component& c : components_)
        if (c.name == name) return c;
    throw std::invalid_argument("unknown component " + name);
}

nat Architecture::local(const std::string& comp, const std::string& name) {
    const Component& c = component(comp);
    return regs_.add(Register{comp + "." + name, c.location, comp, std::nullopt, false});
}

void Architecture::define(const std::string& comp, Function f) {
    component(comp);
    for (Component& c : components_)
        if (c.name == comp) {
            for (const Function& g : c.functions)
                if (g.name == f.name) throw std::invalid_argument("function " + comp + "." + f.name + " already defined");
            c.functions.push_back(std::move(f));
        }
}

const Function& Architecture::function(const std::string& comp, const std::string& name) const {
    for (const Function& f : component(comp).functions)
        if (f.name == name) return f;
    throw std::invalid_argument("unknown function " + comp + "." + name);
}

std::optional<Interval> Architecture::invariant(nat x) const {
    auto it = invariants_.find(x);
    if (it == invariants_.end()) return std::nullopt;
    return it->second;
}

const Client& Architecture::client(const std::string& name, const std::string& comp, const std::string& fn,
                                   std::vector<InputMode> modes, bool repeat) {
    const Function& f = function(comp, fn);
    for (const Client& c : clients_)
        if (c.name == name) throw std::invalid_argument("client " + name + " already declared");
    if (modes.empty()) modes.assign(f.params.size(), InputMode::any);
    if (modes.size() != f.params.size()) throw std::invalid_argument("client " + name + ": one input mode per argument");
    Client c{name, comp, fn, std::move(modes), repeat, {}, std::nullopt};
    const std::string a = client_ambient(name);
    for (std::size_t i = 0; i < f.params.size(); ++i)
        c.args.push_back(regs_.add(Register{a + ".arg" + std::to_string(i + 1), a, name, std::nullopt, false}));
    if (f.result) c.result = regs_.add(Register{a + ".result", a, name, std::nullopt, false});
    clients_.push_back(std::move(c));
    return clients_.back();
}

// =========================================================================== validation

void Architecture::validate() const {
    auto fail = [](const std::string& m) { throw std::invalid_argument(m); };
    for (const Component& c : components_)
        for (const Function& f : c.functions) {
            const std::string where = c.name + "." + f.name;
            auto check_var = [&](nat x) {
                if (x >= regs_.size()) fail(where + ": unknown register x" + std::to_string(x));
                const Register& r = regs_[x];
                if (r.owner != c.location)
                    fail(where + ": " + r.name + " belongs to " + r.owner + ", not to " + c.location +
                         " (values cross ambients only as arguments and results)");
                if (!r.private_to.empty() && r.private_to != c.name)
                    fail(where + ": " + r.name + " is private to " + r.private_to);
            };
            for (nat p : f.params) {
                check_var(p);
                if (regs_[p].private_to != c.name) fail(where + ": parameter " + regs_[p].name + " must be local to " + c.name);
            }
            std::set<nat> r, w;
            accesses(f.body, r, w);
            if (f.result) {
                auto x = reads(*f.result);
                r.insert(x.begin(), x.end());
            }
            for (nat x : r) check_var(x);
            for (nat x : w) check_var(x);
            for (const auto& [p, spec] : f.api.inputs)
                if (std::find(f.params.begin(), f.params.end(), p) == f.params.end())
                    fail(where + ": input contract on " + (p < regs_.size() ? regs_[p].name : "?") + ", not a parameter");
            for (const auto& [x, b] : f.api.internal) check_var(x);
            if (f.api.output && !f.result) fail(where + ": output contract on a function without result");
            for_each_call(f.body, [&](const Stm& s) {
                const Function& g = function(s.component, s.function);  // throws if unknown
                if (g.params.size() != s.args.size()) fail(where + ": wrong number of arguments to " + s.component + "." + s.function);
                if (s.result && !g.result) fail(where + ": " + s.component + "." + s.function + " returns nothing");
            });
            std::function<void(const Stm&, bool)> atomics = [&](const Stm& s, bool inside) {
                if (s.kind == Stm::Kind::atomic) {
                    if (inside) fail(where + ": nested atomic blocks");
                    if (contains_call(s)) fail(where + ": a call inside an atomic block");
                    inside = true;
                }
                for (const Stm& k : s.kids) atomics(k, inside);
            };
            atomics(f.body, false);
        }
    // no recursion: the call graph is acyclic
    std::map<std::string, int> state;  // 0 new, 1 on stack, 2 done
    std::function<void(const std::string&, const std::string&, std::vector<std::string>&)> dfs =
        [&](const std::string& c, const std::string& fn, std::vector<std::string>& path) {
            const std::string k = c + "." + fn;
            if (state[k] == 2) return;
            path.push_back(k);
            if (state[k] == 1) {
                std::string cycle;
                for (const auto& p : path) cycle += (cycle.empty() ? "" : " -> ") + p;
                fail("recursive calls are not admitted: " + cycle);
            }
            state[k] = 1;
            for_each_call(function(c, fn).body, [&](const Stm& s) { dfs(s.component, s.function, path); });
            state[k] = 2;
            path.pop_back();
        };
    for (const Component& c : components_)
        for (const Function& f : c.functions) {
            std::vector<std::string> path;
            dfs(c.name, f.name, path);
        }
}

// =========================================================================== races

namespace {

struct Access {
    std::set<nat> r, w;
};

}  // namespace

static void inlined_accesses(const Architecture& a, const std::string& comp, const Stm& s, Access& acc) {
    std::set<nat> r, w;
    accesses(s, r, w);
    acc.r.insert(r.begin(), r.end());
    acc.w.insert(w.begin(), w.end());
    for_each_call(s, [&](const Stm& c) {
        if (c.component == comp) {
            const Function& g = a.function(comp, c.function);
            inlined_accesses(a, comp, g.body, acc);
            if (g.result) {
                auto x = reads(*g.result);
                acc.r.insert(x.begin(), x.end());
            }
            for (nat p : g.params) acc.w.insert(p);
        }
    });
}

std::set<nat> Architecture::reads_of(const std::string& comp, const std::string& fn) const {
    Access acc;
    const Function& f = function(comp, fn);
    inlined_accesses(*this, comp, f.body, acc);
    if (f.result) {
        auto x = reads(*f.result);
        acc.r.insert(x.begin(), x.end());
    }
    std::set<nat> out;
    for (nat x : acc.r)
        if (regs_[x].private_to.empty() && regs_[x].owner == component(comp).location) out.insert(x);
    return out;
}

std::set<nat> Architecture::writes_of(const std::string& comp, const std::string& fn) const {
    Access acc;
    inlined_accesses(*this, comp, function(comp, fn).body, acc);
    std::set<nat> out;
    for (nat x : acc.w)
        if (regs_[x].private_to.empty() && regs_[x].owner == component(comp).location) out.insert(x);
    return out;
}

std::vector<Race> Architecture::races() const {
    std::vector<Race> out;
    for (std::size_t i = 0; i < components_.size(); ++i)
        for (std::size_t j = i + 1; j < components_.size(); ++j) {
            const Component& c = components_[i];
            const Component& d = components_[j];
            if (c.location != d.location) continue;  // no shared memory across ambients
            for (const Function& f : c.functions)
                for (const Function& g : d.functions) {
                    const auto rf = reads_of(c.name, f.name), wf = writes_of(c.name, f.name);
                    const auto rg = reads_of(d.name, g.name), wg = writes_of(d.name, g.name);
                    std::set<nat> vars(wf.begin(), wf.end());
                    vars.insert(wg.begin(), wg.end());
                    for (nat v : vars) {
                        const bool ww = wf.contains(v) && wg.contains(v);
                        const bool rw = (wf.contains(v) && rg.contains(v)) || (rf.contains(v) && wg.contains(v));
                        if (ww || rw)
                            out.push_back(Race{c.location, v, c.name + "." + f.name, d.name + "." + g.name, ww});
                    }
                }
        }
    return out;
}

std::set<nat> Architecture::racy(const std::string& location) const {
    std::set<nat> out;
    for (const Race& r : races())
        if (r.location == location) out.insert(r.var);
    return out;
}

// =========================================================================== verification

std::string FunctionReport::to_string() const {
    std::ostringstream os;
    os << function << ": " << (verified ? "verified" : "NOT verified") << "\n";
    for (const Item& i : obligations)
        os << "  " << (i.proven ? "proven  " : "UNPROVEN") << "  " << i.what << ": " << i.computed.to_string()
           << " ⊆ " << i.required.to_string() << "\n";
    for (const auto& w : warnings) os << "  warning: " << w << "\n";
    return os.str();
}

namespace {

/// Locations variables of `loc` written by components other than `comp`.
std::set<nat> interfering(const Architecture& a, const std::string& comp, const std::string& loc) {
    std::set<nat> out;
    for (const Component& d : a.components())
        if (d.location == loc && d.name != comp)
            for (const Function& g : d.functions) {
                auto w = a.writes_of(d.name, g.name);
                out.insert(w.begin(), w.end());
            }
    return out;
}

struct Translator {
    const Architecture& arch;
    const Component& comp;
    const Function& fn;
    std::set<nat> interfered;
    nat next;
    mdf::absint::Contract contract;
    std::map<nat, std::string> what;     ///< synthetic or bounded variable ↦ description
    std::map<nat, std::string> key;      ///< ↦ "arg:<site>:<i>", "result", "bound:<x>"
    std::set<nat> havoc_sources;
    /// the arguments passed to a function without an input contract ("C.f#i"): what they can be,
    /// for the callee (verify: its inputs, when no client calls it)
    std::map<nat, std::string> probes;
    std::map<const Stm*, int> sites;
    /// the results of the functions without an output contract, as their own analysis bounds them
    /// ("C.f" ↦ interval): assumed at their calls (sound: computed under their input contracts,
    /// which every call is checked to meet)
    const std::map<std::string, Interval>* inferred = nullptr;

    nat fresh() { return next++; }

    mdf::Stm havoc() {
        mdf::Stm out = mdf::dskip();
        bool first = true;
        for (nat v : interfered) {
            const nat h = fresh();
            havoc_sources.insert(h);
            contract.input(h, arch.invariant(v).value_or(Interval::top()));
            mdf::Stm a = mdf::assign(v, mdf::Var(h));
            out = first ? a : mdf::concat(out, a);
            first = false;
        }
        return out;
    }

    mdf::Stm with_havoc(mdf::Stm s, bool atomic) {
        if (atomic || interfered.empty()) return s;
        return mdf::concat(havoc(), std::move(s));
    }

    mdf::Stm tr(const Stm& s, bool atomic) {
        switch (s.kind) {
            case Stm::Kind::skip: return mdf::dskip();
            case Stm::Kind::assign: return with_havoc(mdf::assign(s.var, *s.value), atomic);
            case Stm::Kind::seq: {
                if (s.kids.empty()) return mdf::dskip();
                mdf::Stm out = tr(s.kids[0], atomic);
                for (std::size_t i = 1; i < s.kids.size(); ++i) out = mdf::concat(out, tr(s.kids[i], atomic));
                return out;
            }
            case Stm::Kind::ite:
                return with_havoc(mdf::ifte(*s.cond, tr(s.kids[0], atomic), tr(s.kids[1], atomic)), atomic);
            case Stm::Kind::loop: {
                mdf::Stm body = tr(s.kids[0], atomic);
                if (!atomic && !interfered.empty()) body = mdf::concat(body, havoc());
                return with_havoc(mdf::while_(*s.cond, body), atomic);
            }
            case Stm::Kind::atomic: return tr(s.kids[0], true);
            case Stm::Kind::call: {
                const Function& g = arch.function(s.component, s.function);
                const int site = sites.at(&s);
                std::optional<mdf::Stm> out;
                auto add = [&](mdf::Stm x) { out = out ? mdf::concat(*out, std::move(x)) : std::move(x); };
                for (std::size_t i = 0; i < s.args.size(); ++i) {
                    auto it = g.api.inputs.find(g.params[i]);
                    if (it == g.api.inputs.end()) {
                        const nat a = fresh();
                        contract.bound(a, Interval::top());  // (no obligation: its interval, for the callee)
                        probes[a] = s.component + "." + s.function + "#" + std::to_string(i);
                        add(mdf::assign(a, s.args[i]));
                        continue;
                    }
                    const nat a = fresh();
                    contract.bound(a, it->second.range);
                    what[a] = "argument " + std::to_string(i + 1) + " of " + s.component + "." + s.function + " (call " +
                              std::to_string(site) + ")";
                    key[a] = "arg:" + std::to_string(site) + ":" + std::to_string(i);
                    add(mdf::assign(a, s.args[i]));
                }
                if (s.result) {
                    const nat r = fresh();
                    Interval assumed = g.api.output.value_or(Interval::top());
                    if (!g.api.output && inferred)
                        if (auto it = inferred->find(s.component + "." + s.function); it != inferred->end()) assumed = it->second;
                    contract.input(r, assumed);
                    add(mdf::assign(*s.result, mdf::Var(r)));
                }
                if (!out) out = mdf::dskip();
                return with_havoc(*out, atomic);
            }
        }
        return mdf::dskip();
    }
};

}  // namespace

/// The values a register of that kind can hold (none: unbounded)
std::optional<Interval> machine_range(mdf::Machine m) {
    using mdf::BigInt;
    if (m == mdf::Machine::int64)
        return Interval::closed(mdf::Rational(BigInt(std::numeric_limits<long long>::min())), mdf::Rational(BigInt(std::numeric_limits<long long>::max())));
    if (m == mdf::Machine::binary64) {
        const auto big = mdf::Rational::from_double(std::numeric_limits<double>::max());
        return Interval::closed(-*big, *big);
    }
    return std::nullopt;
}

std::vector<FunctionReport> Architecture::verify(const mdf::MathConfig& math, SyncPolicy sync, const ObligationDecider& decider_) const {
    validate();
    // a function without an output contract: its result as its own analysis bounds it, assumed at
    // its calls; each pass assumes what the previous one proved (sound at every pass), so a chain of
    // calls k deep is bounded after k + 1 passes (here at most 4; cycles keep what they reach)
    std::map<std::string, Interval> inferred;
    std::vector<FunctionReport> out;
    for (int pass = 0; pass < 4; ++pass) {
        std::map<std::string, Interval> next;
        out = verify_pass(math, sync, inferred, next);
        if (next == inferred) break;
        inferred = std::move(next);
    }
    // the obligations the intervals left open, asked to the decision procedure (bit-precise)
    if (decider_)
        for (auto& fr : out) {
            for (const auto& o : fr.open) {
                ObligationQuery q{&fr, &o, [this](nat x) { return x < regs_.size() ? regs_[x].name : "x" + std::to_string(x); }};
                const ObligationAnswer a = decider_(q);
                auto& it = fr.obligations[o.item];
                if (a.proven) it.proven = true;
                if (!a.note.empty()) it.what += " -- " + a.note;
            }
            // what is still unproven
            std::set<std::string> still;
            for (const auto& o : fr.open)
                if (!fr.obligations[o.item].proven) still.insert(o.key);
            for (const auto& o : fr.open)
                if (!still.contains(o.key)) fr.unproven.erase(o.key);
            fr.verified = std::all_of(fr.obligations.begin(), fr.obligations.end(), [](const FunctionReport::Item& i) { return i.proven; });
        }
    return out;
}

/// an expression's source with its registers' names (x3 ↦ S.f.n)
std::string Architecture::named(const std::string& src) const {
    std::string out;
    for (std::size_t i = 0; i < src.size();) {
        if (src[i] == 'x' && (i == 0 || !std::isalnum(static_cast<unsigned char>(src[i - 1]))) && i + 1 < src.size() &&
            std::isdigit(static_cast<unsigned char>(src[i + 1]))) {
            std::size_t j = i + 1;
            while (j < src.size() && std::isdigit(static_cast<unsigned char>(src[j]))) ++j;
            if (j == src.size() || !std::isalnum(static_cast<unsigned char>(src[j]))) {
                const nat x = std::stoull(src.substr(i + 1, j - i - 1));
                out += x < regs_.size() ? regs_[x].name : src.substr(i, j - i);
                i = j;
                continue;
            }
        }
        out += src[i++];
    }
    return out;
}

std::vector<FunctionReport> Architecture::verify_pass(const mdf::MathConfig& math, SyncPolicy sync, const std::map<std::string, Interval>& inferred,
                                                      std::map<std::string, Interval>& results) const {
    std::vector<FunctionReport> out;
    for (const Component& c : components_)
        for (const Function& f : c.functions) {
            Translator t{*this, c, f, interfering(*this, c.name, c.location), static_cast<nat>(regs_.size() + 16), {}, {}, {}, {}, {}};
            t.inferred = &inferred;
            std::optional<nat> result_reg;
            const std::set<nat> racy_vars = sync == SyncPolicy::automatic ? racy(c.location) : std::set<nat>{};
            const Stm fbody = racy_vars.empty() ? f.body : protect(f.body, racy_vars, c.name + "." + f.name, regs_, nullptr);
            int n = 0;
            number_sites(fbody, t.sites, n);
            // inputs: the parameters, and the variables of the location (within their invariants)
            // a function no client calls, without an input contract: its arguments are what its
            // callers pass (each pass assumes what the previous one computed: sound at every pass)
            const bool internal = std::none_of(clients_.begin(), clients_.end(),
                                               [&](const Client& k) { return k.component == c.name && k.function == f.name; });
            for (std::size_t i = 0; i < f.params.size(); ++i) {
                const nat p = f.params[i];
                auto it = f.api.inputs.find(p);
                if (it != f.api.inputs.end()) t.contract.inputs[p] = it->second;
                else if (auto jt = inferred.find(c.name + "." + f.name + "#" + std::to_string(i)); internal && jt != inferred.end())
                    t.contract.input(p, jt->second);
                else t.contract.input(p, Interval::top());
            }
            for (nat x = 0; x < regs_.size(); ++x)
                if (regs_[x].owner == c.location && regs_[x].private_to.empty()) {
                    Interval in = invariant(x).value_or(Interval::top());
                    if (auto m = machine_range(regs_[x].machine)) in = in.meet(*m);  // stored values are machine values
                    t.contract.input(x, in, exact_.contains(x));
                }
            for (nat p : f.params)
                if (auto m = machine_range(regs_[p].machine)) t.contract.inputs[p].range = t.contract.inputs[p].range.meet(*m);
            // bounds: internal constraints, the invariants of written location variables, and the
            // machine's range of every written INTEGER or DOUBLE: a store beyond it overflows (C++'s
            // undefined behaviour, an inadmissible step here), so the analysis must prove it never does
            std::set<nat> r, w;
            accesses(fbody, r, w);
            for (nat x : w) {
                std::optional<Interval> b = invariant(x);
                if (auto it = f.api.internal.find(x); it != f.api.internal.end()) b = b ? b->meet(it->second) : it->second;
                const auto m = x < regs_.size() ? machine_range(regs_[x].machine) : std::nullopt;
                if (m) b = b ? b->meet(*m) : *m;
                if (!b) continue;
                t.contract.bound(x, *b);
                t.what[x] = (invariant(x) ? "invariant of " : f.api.internal.contains(x) ? "bound of " : "no overflow of ") + regs_[x].name;
                t.key[x] = "bound:" + std::to_string(x);
            }
            for (const auto& [x, b] : f.api.internal)
                if (!t.contract.bounds.contains(x)) {
                    t.contract.bound(x, b);
                    t.what[x] = "bound of " + regs_[x].name;
                    t.key[x] = "bound:" + std::to_string(x);
                }
            mdf::Stm body = t.tr(fbody, false);
            if (f.result) {
                const nat ret = t.fresh();
                body = mdf::concat(body, mdf::assign(ret, *f.result));
                if (f.api.output) {
                    t.contract.bound(ret, *f.api.output);
                    t.what[ret] = "result";
                    t.key[ret] = "result";
                } else {
                    t.contract.bound(ret, Interval::top());  // (no obligation: its interval, for the callers)
                    result_reg = ret;
                }
            }
            const mdf::Program prog(body);
            const auto rep = mdf::absint::verify(prog, t.contract, math);
            // the re-reads of interfered variables are not the function's assignments
            std::set<nat> havoc_labels;
            for (const mdf::Block& b : prog.blocks())
                if (const auto* a = std::get_if<mdf::AAssign>(&b))
                    if (const auto* v = std::get_if<Expr::Var>(&a->value.node()); v && t.havoc_sources.contains(v->id))
                        havoc_labels.insert(a->label);
            FunctionReport fr;
            fr.function = c.name + "." + f.name;
            for (const auto& o : rep.obligations) {
                if (auto pr = t.probes.find(o.var); pr != t.probes.end()) {
                    auto [it, fresh] = results.emplace(pr->second, o.computed);
                    if (!fresh) it->second = it->second.join(o.computed);
                    continue;
                }
                if (result_reg && o.var == *result_reg) {
                    results[c.name + "." + f.name] = o.computed;
                    continue;
                }
                if (havoc_labels.contains(o.label)) continue;
                FunctionReport::Item it{t.what.count(o.var) ? t.what[o.var] : regs_[o.var].name, o.label, o.required,
                                        o.computed, o.proven};
                if (!o.proven) {
                    fr.verified = false;
                    if (t.key.count(o.var)) fr.unproven.insert(t.key[o.var]);
                    fr.open.push_back({fr.obligations.size(), t.key.count(o.var) ? t.key[o.var] : "", o.label, o.var, std::nullopt, o.required});
                }
                fr.obligations.push_back(std::move(it));
            }
            for (const auto& [o, src] : rep.operations) {
                // an operation of the machine (spec/machine_ops.hpp): its result within the range
                FunctionReport::Item it{"no overflow of " + named(src), o.label, o.required, o.computed, o.proven};
                if (!o.proven) {
                    fr.verified = false;
                    fr.unproven.insert("op:" + std::to_string(o.label) + ":" + src);
                    // the operation itself: the int64(…) of the block whose argument is `src`
                    std::optional<Expr> op;
                    std::function<void(const Expr&)> find = [&](const Expr& e) {
                        if (op) return;
                        if (const auto* a = std::get_if<Expr::App>(&e.node())) {
                            if (!a->ext && (a->fn == mdf::Fn::int64 || a->fn == mdf::Fn::binary64) && a->args.size() == 1 && mdf::to_source(a->args[0]) == src)
                                op = e;
                            for (const auto& k : a->args) find(k);
                        } else if (const auto* v = std::get_if<Expr::Val>(&e.node())) {
                            find(v->lhs);
                            find(v->rhs);
                        }
                    };
                    std::function<void(const mdf::BExpr&)> findb = [&](const mdf::BExpr& b) {
                        const auto& n = b.node();
                        if (const auto* x = std::get_if<mdf::BExpr::Not>(&n)) findb(x->arg);
                        else if (const auto* x = std::get_if<mdf::BExpr::BVal>(&n)) {
                            findb(x->lhs);
                            findb(x->rhs);
                        } else if (const auto* x = std::get_if<mdf::BExpr::AVal>(&n)) {
                            find(x->lhs);
                            find(x->rhs);
                        }
                    };
                    const mdf::Block& blk = prog.get_lth(o.label);
                    if (const auto* a = std::get_if<mdf::AAssign>(&blk)) find(a->value);
                    else if (const auto* b = std::get_if<mdf::ABVal>(&blk)) findb(b->cond);
                    if (op) fr.open.push_back({fr.obligations.size(), "op:" + std::to_string(o.label) + ":" + src, o.label, std::nullopt, op, o.required});
                }
                fr.obligations.push_back(std::move(it));
            }
            for (const auto& d : rep.domains) {
                // a partial function's arguments within its domain
                FunctionReport::Item it{named(d.source) + " within its domain" + (d.proven ? "" : " (" + d.why + ")"), d.label, {}, {}, d.proven};
                if (!d.proven) {
                    fr.verified = false;
                    fr.unproven.insert("domain:" + std::to_string(d.label) + ":" + d.source);
                }
                fr.obligations.push_back(std::move(it));
            }
            for (const auto& [label, msg] : rep.warnings)
                if (!havoc_labels.contains(label)) fr.warnings.push_back("block " + std::to_string(label) + ": " + msg);
            if (!fr.open.empty()) {
                fr.program = std::make_shared<const mdf::Program>(prog);
                fr.contract = t.contract;
                fr.havoc = t.havoc_sources;
                for (nat x : prog.FV())
                    if (x >= regs_.size() || regs_[x].machine == mdf::Machine::int64) fr.words.insert(x);
            }
            out.push_back(std::move(fr));
        }
    return out;
}

// =========================================================================== compilation

namespace {

struct Compiler {
    const Architecture& arch;
    const CompileOptions& opt;
    Compiled& out;
    std::map<std::string, const FunctionReport*> reports;
    std::map<std::string, std::vector<P>> openers;   ///< location ↦ branches of its opener
    std::map<std::string, std::set<nat>> locks;      ///< location ↦ locked variables
    std::map<std::string, Stm> bodies;               ///< "C.f" ↦ body after the synchronisation policy
    std::map<std::string, std::optional<Expr>> results;  ///< "C.f" ↦ its result after the policy
    std::map<std::string, std::map<const Stm*, int>> sites;
    int counter = 0;

    struct Ctx {
        std::string comp;        ///< "" for a client
        const Function* fn;      ///< the function whose text is compiled (nullptr for a client)
        std::string location;    ///< where the code runs
    };

    std::string fresh(const std::string& base) { return base + "#" + std::to_string(++counter); }

    static bool calls_or_loops(const Stm& s) {
        if (s.kind == Stm::Kind::call || s.kind == Stm::Kind::loop) return true;
        for (const auto& k : s.kids)
            if (calls_or_loops(k)) return true;
        return false;
    }
    /// p is the release (or names it)
    bool ends(const P& p, const P& release) const {
        if (p.get() == release.get()) return true;
        if (p->kind() != Proc::Kind::constant) return false;
        auto it = out.defs.find(p->name());
        return it != out.defs.end() && it->second.get() == release.get();
    }
    /// the code from p to the release, as one transaction: every prefix strong but the last of each
    /// branch (the joins after a test, constants of this body, inlined)
    P transaction(const P& p, const P& release) {
        if (ends(p, release)) return p;
        switch (p->kind()) {
            case Proc::Kind::constant: {
                auto it = out.defs.find(p->name());
                return it == out.defs.end() ? p : transaction(it->second, release);
            }
            case Proc::Kind::prefix: {
                P b = transaction(p->body(), release);
                return ends(b, release) || b->kind() == Proc::Kind::nil ? pre(p->action(), b) : strong(p->action(), b);
            }
            case Proc::Kind::sum: {
                std::vector<P> ks;
                for (const auto& k : p->kids()) ks.push_back(transaction(k, release));
                return sum(std::move(ks));
            }
            default: return p;
        }
    }

    P name(P cont, const std::string& base) {
        if (cont->kind() == Proc::Kind::nil || cont->kind() == Proc::Kind::constant) return cont;
        const std::string k = fresh(base);
        out.defs[k] = cont;
        return constant(k);
    }

    P abort(const std::string& why) { return pre(event("abort:" + why), nil()); }

    bool monitored(const Ctx& c, const std::string& key) const {
        if (opt.monitoring == Monitoring::never) return false;
        if (opt.monitoring == Monitoring::always || !c.fn) return true;
        auto it = reports.find(c.comp + "." + c.fn->name);
        return it == reports.end() || it->second->unproven.contains(key);
    }

    /// cont, guarded by e ∈ range (else abort), if monitored.
    P check(const Ctx& c, const std::string& key, const Expr& e, const std::optional<Interval>& range, P cont,
            const std::string& why) {
        if (!range || !monitored(c, key)) return cont;
        const BExpr b = in_interval(e, *range);
        return sum({pre(guard(b), cont), pre(guard(mdf::Not(b)), abort(why))});
    }

    std::optional<Interval> bound_of(const Ctx& c, nat x) const {
        std::optional<Interval> b = arch.invariant(x);
        if (c.fn)
            if (auto it = c.fn->api.internal.find(x); it != c.fn->api.internal.end()) b = b ? b->meet(it->second) : it->second;
        return b;
    }

    std::string where(const Ctx& c) const { return c.fn ? c.comp + "." + c.fn->name : c.location; }

    P compile(const Stm& s, P cont, const Ctx& c) {
        // the actions compiled from s remember where they come from (the IDE's LaTeX view)
        const OriginScope at(s.line, c.fn ? c.comp + "." + c.fn->name : c.comp);
        switch (s.kind) {
            case Stm::Kind::skip: return cont;
            case Stm::Kind::assign: {
                P next = check(c, "bound:" + std::to_string(s.var), mdf::Var(s.var), bound_of(c, s.var), cont,
                               where(c) + ": " + out.regs[s.var].name + " out of bounds");
                return pre(amb::assign(s.var, *s.value), next);
            }
            case Stm::Kind::seq: {
                for (auto it = s.kids.rbegin(); it != s.kids.rend(); ++it) cont = compile(*it, cont, c);
                return cont;
            }
            case Stm::Kind::ite: {
                const P k = name(cont, where(c) + "/fi");
                return sum({pre(guard(*s.cond), compile(s.kids[0], k, c)),
                            pre(guard(mdf::Not(*s.cond)), compile(s.kids[1], k, c))});
            }
            case Stm::Kind::loop: {
                const P k = name(cont, where(c) + "/od");
                const std::string w = fresh(where(c) + "/while");
                out.defs[w] = sum({pre(guard(*s.cond), compile(s.kids[0], constant(w), c)),
                                   pre(guard(mdf::Not(*s.cond)), k)});
                return constant(w);
            }
            case Stm::Kind::atomic: {
                std::set<nat> vars = s.locks;
                if (vars.empty()) {
                    std::set<nat> r, w;
                    accesses(s.kids[0], r, w);
                    r.insert(w.begin(), w.end());
                    for (nat x : r)
                        if (out.regs[x].private_to.empty() && out.regs[x].owner == c.location) vars.insert(x);
                }
                if (vars.empty()) return compile(s.kids[0], cont, c);
                P release = cont;
                for (auto it = vars.rbegin(); it != vars.rend(); ++it) release = pre(send("unlock:" + out.regs[*it].name), release);
                P body = compile(s.kids[0], release, c);
                // a body with no call and no loop: one transaction with the locks -- its intermediate
                // states are nobody's (no other process could see them anyway, holding no lock; the
                // properties do not either): ⌊lock_v1!⌋ . … . ⌊lock_vn!⌋ . ⌊α1⌋ . … . αk . unlocks
                const bool local = !calls_or_loops(s.kids[0]);
                if (local) body = transaction(body, release);
                // ⌊lock_v1!⌋ . … . ⌊lock_vn-1!⌋ . lock_vn! . body: one transaction
                auto it = vars.rbegin();
                P acquire = local && !ends(body, release) ? strong(send("lock:" + out.regs[*it].name), body)
                                                          : pre(send("lock:" + out.regs[*it].name), body);
                for (++it; it != vars.rend(); ++it) acquire = strong(send("lock:" + out.regs[*it].name), acquire);
                locks[c.location].insert(vars.begin(), vars.end());
                return acquire;
            }
            case Stm::Kind::call: return compile_call(s, cont, c);
        }
        return cont;
    }

    /// The event observed with a call across components, in the same transition
    /// (a strong prefix): "link:<caller>-><callee>", the caller "C.f" (or the
    /// client's name), the callee "D.g".  Pathways are HML formulas on it.
    static std::string link(const Ctx& c, const std::string& callee) {
        std::string from = c.fn ? c.comp + "." + c.fn->name : c.location;
        if (!c.fn && from.rfind("client_", 0) == 0) from = from.substr(7);
        return "link:" + from + "->" + callee;
    }

    P compile_call(const Stm& s, P cont, const Ctx& c) {
        const Component& d = arch.component(s.component);
        const Function& g = arch.function(s.component, s.function);
        const std::string callee = s.component + "." + s.function;
        const int site = c.fn ? sites[c.comp + "." + c.fn->name].at(&s) : 0;
        P core;
        if (c.fn && d.name == c.comp) {
            // same component: inlined (the component is busy serving the caller)
            const Ctx inner{c.comp, &g, c.location};
            P after = cont;
            const std::optional<Expr>& gr = results.at(callee);
            if (s.result) after = pre(amb::assign(*s.result, *gr), after);
            if (gr) after = check(inner, "result", *gr, g.api.output, after, callee + ": result out of contract");
            P body = compile(bodies.at(callee), after, inner);
            for (std::size_t i = s.args.size(); i-- > 0;) body = pre(amb::assign(g.params[i], s.args[i]), body);
            core = body;
        } else if (d.location == c.location) {
            // same location: a local handshake
            std::vector<nat> into;
            P after = cont;
            if (g.result) {
                const nat tmp = out.regs.add(Register{fresh(where(c) + ".ret"), c.location, c.comp, std::nullopt, false});
                into.push_back(tmp);
                if (s.result) after = pre(amb::assign(*s.result, mdf::Var(tmp)), after);
            }
            core = strong(event(link(c, callee)), pre(send("call:" + callee, s.args), pre(recv("ret:" + callee, into), after)));
        } else {
            // another location: RPC by a messenger ambient
            const std::string k = std::to_string(++counter);
            const std::string rq = "rq#" + k, rt = "rt#" + k, go = "go#" + k;
            std::vector<Expr> payload;
            std::vector<Action> fill;
            for (std::size_t i = 0; i < s.args.size(); ++i) {
                const nat m = out.regs.add(Register{rq + ".arg" + std::to_string(i + 1), rq, "", std::nullopt, true});
                payload.push_back(mdf::Var(m));
                fill.push_back(amb::assign(m, s.args[i]));
            }
            std::vector<nat> into;
            P back = cont;
            if (g.result) {
                const nat r = out.regs.add(Register{rq + ".result", rq, "", std::nullopt, true});
                into.push_back(r);
                if (s.result) back = pre(amb::assign(*s.result, mdf::Var(r)), back);
            }
            const P reply = ambient(rt, amb::seq({amb::out(d.location), amb::in(c.location), recv(go)}, back));
            const P request = ambient(rq, amb::seq({amb::out(c.location), amb::in(d.location)},
                                                   strong(event(link(c, callee)),
                                                          pre(send("call:" + callee, payload), pre(recv("ret:" + callee, into), reply)))));
            core = amb::seq(fill, request);
            openers[d.location].push_back(pre(amb::open(rq), constant("Open:" + d.location)));
            openers[c.location].push_back(pre(amb::open(rt), pre(send(go), constant("Open:" + c.location))));
        }
        // the caller refuses to invoke g outside its input contract
        if (opt.monitoring == Monitoring::never || g.api.inputs.empty()) return core;
        std::optional<BExpr> pre_cond;
        bool any = false;
        for (std::size_t i = 0; i < s.args.size(); ++i) {
            auto it = g.api.inputs.find(g.params[i]);
            if (it == g.api.inputs.end()) continue;
            if (!monitored(c, "arg:" + std::to_string(site) + ":" + std::to_string(i))) continue;
            any = true;
            const BExpr b = in_interval(s.args[i], it->second.range);
            pre_cond = pre_cond ? conj(*pre_cond, b) : b;
        }
        if (!any) return core;
        if (opt.monitoring != Monitoring::never && c.fn == nullptr)
            out.notes.push_back(where(c) + ": inputs checked against the contract of " + callee + " before the call");
        else
            out.notes.push_back(where(c) + ": call " + std::to_string(site) + " to " + callee +
                                " monitored (arguments not proven within the input contract)");
        return sum({pre(guard(*pre_cond), core), pre(guard(mdf::Not(*pre_cond)), abort(where(c) + ": call to " + callee +
                                                                                        " outside its input contract"))});
    }

    // ------------------------------------------------------------------ costs (cost labels)

    using Env = std::map<nat, cost::Cost>;
    struct Sym {
        Env known;               ///< registers with a known symbolic value
        std::set<nat> clobbered; ///< registers changed in a way not tracked
    };
    /// What the labels count: the steps of the compiled system, or the messages between locations
    /// (a call to another location: its request and its reply, two messengers that change location).
    enum class Metric { steps, messages };
    Metric metric = Metric::steps;
    std::map<std::string, cost::Cost> fn_costs, fn_messages;
    std::map<std::string, std::vector<std::string>> cost_notes;
    bool counting_messages() const { return metric == Metric::messages; }

    std::string var_name(nat x) const { return out.regs[x].name; }

    std::optional<cost::Cost> sym(const Expr& e, const Sym& st) const {
        const auto& n = e.node();
        if (const auto* v = std::get_if<Expr::Var>(&n)) {
            if (auto it = st.known.find(v->id); it != st.known.end()) return it->second;
            if (st.clobbered.contains(v->id)) return std::nullopt;
            return cost::var(var_name(v->id));
        }
        if (const auto* v = std::get_if<Expr::Val>(&n)) {
            auto a = sym(v->lhs, st), b = sym(v->rhs, st);
            if (!a || !b) return std::nullopt;
            switch (v->op) {
                case mdf::Aop::sum: return cost::add(*a, *b);
                case mdf::Aop::dif: return cost::sub(*a, *b);
                case mdf::Aop::tim: return cost::mul(*a, *b);
            }
        }
        if (std::holds_alternative<Expr::Nat>(n) || std::holds_alternative<Expr::Num>(n)) {
            const mdf::Safe v = mdf::eval(e, {});
            return cost::num(v.value.to_double());
        }
        return std::nullopt;
    }

    void clobber(Sym& st, nat x) const {
        st.known.erase(x);
        st.clobbered.insert(x);
    }
    void clobber_writes(Sym& st, const Stm& s) const {
        std::set<nat> r, w;
        accesses(s, r, w);
        for (nat x : w) clobber(st, x);
    }

    /// The number of times a loop runs, if it is a counter loop.
    std::optional<cost::Cost> iterations(const Stm& loop, const Sym& st) const {
        const auto* a = std::get_if<BExpr::AVal>(&loop.cond->node());
        if (!a) return std::nullopt;
        const Stm& body = loop.kids[0];
        std::set<nat> rb, wb;
        accesses(body, rb, wb);
        for (int side = 0; side < 2; ++side) {
            const Expr& ce = side == 0 ? a->lhs : a->rhs;
            const Expr& be = side == 0 ? a->rhs : a->lhs;
            const mdf::Rop op = side == 0 ? a->op : mdf::rop_swap(a->op);
            const auto* xv = std::get_if<Expr::Var>(&ce.node());
            if (!xv) continue;
            const nat x = xv->id;
            // the variables of the bound are not written by the body
            bool stable = true;
            for (nat y : reads(be)) stable = stable && !wb.contains(y);
            if (!stable) continue;
            // exactly one assignment to x, at the top level, x := x ± c
            std::vector<const Stm*> top;
            if (body.kind == Stm::Kind::seq) for (const Stm& k : body.kids) top.push_back(&k);
            else top.push_back(&body);
            int count = 0;
            std::function<void(const Stm&)> count_x = [&](const Stm& t) {
                if (t.kind == Stm::Kind::assign && t.var == x) ++count;
                if (t.kind == Stm::Kind::call && t.result == x) count += 2;
                for (const Stm& k : t.kids) count_x(k);
            };
            count_x(body);
            if (count != 1) continue;
            std::optional<double> step;
            for (const Stm* t : top) {
                if (t->kind != Stm::Kind::assign || t->var != x) continue;
                const auto* v = std::get_if<Expr::Val>(&t->value->node());
                if (!v) break;
                auto is_x = [&](const Expr& e) {
                    const auto* q = std::get_if<Expr::Var>(&e.node());
                    return q && q->id == x;
                };
                auto constant = [&](const Expr& e) -> std::optional<double> {
                    if (std::holds_alternative<Expr::Nat>(e.node()) || std::holds_alternative<Expr::Num>(e.node()))
                        return mdf::eval(e, {}).value.to_double();
                    return std::nullopt;
                };
                if (v->op == mdf::Aop::sum && is_x(v->lhs)) step = constant(v->rhs);
                else if (v->op == mdf::Aop::sum && is_x(v->rhs)) step = constant(v->lhs);
                else if (v->op == mdf::Aop::dif && is_x(v->lhs)) {
                    auto c = constant(v->rhs);
                    if (c) step = -*c;
                }
            }
            if (!step || *step == 0) continue;
            const auto x0 = sym(ce, st), e = sym(be, st);
            if (!x0 || !e) continue;
            const double c = std::abs(*step);
            if (*step > 0 && op == mdf::Rop::Lt) return cost::pos(cost::ceil_div(cost::sub(*e, *x0), c));
            if (*step > 0 && op == mdf::Rop::Le) return cost::pos(cost::add(cost::floor_div(cost::sub(*e, *x0), c), cost::num(1)));
            if (*step < 0 && op == mdf::Rop::Gt) return cost::pos(cost::ceil_div(cost::sub(*x0, *e), c));
            if (*step < 0 && op == mdf::Rop::Ge) return cost::pos(cost::add(cost::floor_div(cost::sub(*x0, *e), c), cost::num(1)));
        }
        return std::nullopt;
    }

    std::size_t lock_count(const Stm& s, const Ctx& c) const {
        std::set<nat> vars = s.locks;
        if (vars.empty()) {
            std::set<nat> r, w;
            accesses(s.kids[0], r, w);
            r.insert(w.begin(), w.end());
            for (nat x : r)
                if (out.regs[x].private_to.empty() && out.regs[x].owner == c.location) vars.insert(x);
        }
        return vars.size();
    }

    cost::Cost cost_of(const Stm& s, const Ctx& c, Sym& st) {
        switch (s.kind) {
            case Stm::Kind::skip: return cost::num(0);
            case Stm::Kind::assign: {
                const bool checked = bound_of(c, s.var) && monitored(c, "bound:" + std::to_string(s.var));
                // a verified private function called (one step): its certified cost, in its arguments
                cost::Cost extra = cost::num(0);
                if (s.bound) {
                    std::map<std::string, cost::Cost> by;
                    bool known = true;
                    // (only the arguments the bound depends on: a constant bound needs none of them)
                    const std::set<std::string> used = cost::vars(*s.bound);
                    for (std::size_t i = 0; i < s.bound_args.size() && known; ++i) {
                        if (!used.contains("@" + std::to_string(i))) continue;
                        if (auto v = sym(s.bound_args[i], st)) by["@" + std::to_string(i)] = *v;
                        else known = false;
                    }
                    if (known) extra = cost::subst(*s.bound, by);
                    else {
                        if (!counting_messages())
                            cost_notes[where(c)].push_back("the arguments of " + amb::show(*s.value, out.regs.naming()) + " are not known symbolically");
                        extra = cost::infinite();
                    }
                }
                if (auto v = sym(*s.value, st)) {
                    st.known[s.var] = *v;
                    st.clobbered.erase(s.var);
                } else {
                    clobber(st, s.var);
                }
                // (a private function runs inside its service: no message)
                if (counting_messages()) return cost::num(0);
                return cost::add(cost::num(checked ? 2 : 1), extra);
            }
            case Stm::Kind::seq: {
                cost::Cost total = cost::num(0);
                for (const Stm& k : s.kids) total = cost::add(total, cost_of(k, c, st));
                return total;
            }
            case Stm::Kind::ite: {
                Sym a = st, b = st;
                const cost::Cost t = cost_of(s.kids[0], c, a), f = cost_of(s.kids[1], c, b);
                clobber_writes(st, s);
                if (counting_messages()) return cost::max(t, f);
                return cost::add(cost::num(1), cost::max(t, f));
            }
            case Stm::Kind::loop: {
                auto it = iterations(s, st);
                if (!it && s.bound) {
                    // a bound certified elsewhere, in the values of bound_args at the loop's entry
                    std::map<std::string, cost::Cost> by;
                    bool known = true;
                    for (std::size_t i = 0; i < s.bound_args.size() && known; ++i) {
                        if (auto v = sym(s.bound_args[i], st)) by["@" + std::to_string(i)] = *v;
                        else known = false;
                    }
                    if (known) it = cost::subst(*s.bound, by);
                }
                Sym inside = st;
                clobber_writes(inside, s.kids[0]);
                const cost::Cost body = cost_of(s.kids[0], c, inside);
                clobber_writes(st, s);
                if (counting_messages()) {
                    // a loop that sends nothing sends nothing, bounded or not
                    if (body->kind == cost::Node::Kind::num && body->value == 0) return cost::num(0);
                    return it ? cost::mul(*it, body) : cost::infinite();
                }
                if (!it) {
                    cost_notes[where(c)].push_back("no certified bound for the loop while " + amb::show(*s.cond, out.regs.naming()));
                    return cost::infinite();
                }
                return cost::add(cost::mul(*it, cost::add(cost::num(1), body)), cost::num(1));
            }
            case Stm::Kind::atomic: {
                const std::size_t n = lock_count(s, c);
                const cost::Cost body = cost_of(s.kids[0], c, st);
                if (counting_messages()) return body;  // (the locks are local)
                // with no call and no loop, the locks and the body are one transaction: one step
                if (n > 0 && !calls_or_loops(s.kids[0])) return cost::add(cost::num(1), cost::num(static_cast<double>(n)));
                return n == 0 ? body : cost::add(cost::add(cost::num(1), body), cost::num(static_cast<double>(n)));
            }
            case Stm::Kind::call: return call_cost(s, c, st);
        }
        return cost::num(0);
    }

    /// The cost of a function's body, from the call received to the result sent.
    cost::Cost function_cost(const std::string& comp, const Function& g) {
        const std::string k = comp + "." + g.name;
        auto& memo = counting_messages() ? fn_messages : fn_costs;
        if (auto it = memo.find(k); it != memo.end()) return it->second;
        const Ctx ctx{comp, &g, arch.component(comp).location};
        Sym st;
        cost::Cost body = cost_of(bodies.at(k), ctx, st);
        const std::optional<Expr>& r = results.at(k);
        if (!counting_messages() && r && g.api.output && monitored(ctx, "result")) body = cost::add(body, cost::num(1));
        memo[k] = body;
        return body;
    }

    cost::Cost call_cost(const Stm& s, const Ctx& c, Sym& st) {
        const Component& d = arch.component(s.component);
        const Function& g = arch.function(s.component, s.function);
        std::map<std::string, cost::Cost> by;
        for (std::size_t i = 0; i < s.args.size() && i < g.params.size(); ++i)
            if (auto a = sym(s.args[i], st)) by[var_name(g.params[i])] = *a;
        const cost::Cost callee = cost::subst(function_cost(d.name, g), by);
        const double n = static_cast<double>(s.args.size());
        const double x = (s.result && g.result) ? 1 : 0;
        cost::Cost total;
        if (counting_messages()) {
            // another location: the request and the reply; the same location: a local handshake
            total = d.location == c.location ? callee : cost::add(cost::num(2), callee);
            if (s.result) clobber(st, *s.result);
            for (nat y = 0; y < out.regs.size(); ++y)
                if (out.regs[y].owner == c.location && out.regs[y].private_to.empty()) clobber(st, y);
            if (c.fn && d.name == c.comp) clobber_writes(st, bodies.at(s.component + "." + s.function));
            return total;
        }
        if (c.fn && d.name == c.comp) total = cost::add(cost::add(cost::num(n), callee), cost::num(s.result ? 1 : 0));
        else if (d.location == c.location) total = cost::add(cost::add(cost::num(2), callee), cost::num(x));
        else total = cost::add(cost::add(cost::num(n + 9), callee), cost::num(x));
        // the precondition check of the caller
        if (opt.monitoring != Monitoring::never && !g.api.inputs.empty()) {
            const int site = c.fn ? sites[c.comp + "." + c.fn->name].at(&s) : 0;
            bool any = false;
            for (std::size_t i = 0; i < s.args.size(); ++i)
                if (g.api.inputs.contains(g.params[i]) && monitored(c, "arg:" + std::to_string(site) + ":" + std::to_string(i))) any = true;
            if (any) total = cost::add(total, cost::num(1));
        }
        if (s.result) clobber(st, *s.result);
        for (nat y = 0; y < out.regs.size(); ++y)  // a call may change the variables of the location
            if (out.regs[y].owner == c.location && out.regs[y].private_to.empty()) clobber(st, y);
        if (c.fn && d.name == c.comp) clobber_writes(st, bodies.at(s.component + "." + s.function));
        return total;
    }

    std::map<std::string, cost::Range> input_ranges() const {
        std::map<std::string, cost::Range> r;
        auto range = [](const Interval& i) {
            const double inf = std::numeric_limits<double>::infinity();
            return cost::Range{i.lo().finite() ? i.lo().value.to_double() : -inf, i.hi().finite() ? i.hi().value.to_double() : inf};
        };
        for (const Component& c : arch.components())
            for (const Function& f : c.functions)
                for (const auto& [p, spec] : f.api.inputs) r[var_name(p)] = range(spec.range);
        for (nat x = 0; x < out.regs.size(); ++x)
            if (auto inv = arch.invariant(x)) r[var_name(x)] = range(*inv);
        for (const Client& cl : arch.clients()) {
            const Function& g = arch.function(cl.component, cl.function);
            for (std::size_t i = 0; i < cl.args.size(); ++i)
                if (auto it = g.api.inputs.find(g.params[i]); it != g.api.inputs.end()) r[var_name(cl.args[i])] = range(it->second.range);
        }
        return r;
    }

    FunctionCost finish_cost(cost::Cost f, const std::string& who, const std::map<std::string, cost::Range>& all) {
        FunctionCost fc;
        fc.formula = f;
        for (const auto& v : cost::vars(f))
            if (auto it = all.find(v); it != all.end()) fc.ranges[v] = it->second;
        fc.worst = cost::finite(f) ? cost::bound(f, fc.ranges).hi : std::numeric_limits<double>::infinity();
        fc.big_o = cost::big_o(f);
        fc.notes = cost_notes[who];
        return fc;
    }

    void with_messages(FunctionCost& fc, cost::Cost m, const std::map<std::string, cost::Range>& all) {
        fc.messages = m;
        for (const auto& v : cost::vars(m))
            if (auto it = all.find(v); it != all.end()) fc.ranges[v] = it->second;
        fc.messages_worst = cost::finite(m) ? cost::bound(m, fc.ranges).hi : std::numeric_limits<double>::infinity();
        fc.messages_big_o = cost::big_o(m);
    }

    void costs() {
        const auto ranges = input_ranges();
        for (const Component& c : arch.components())
            for (const Function& f : c.functions) {
                const cost::Cost fc = function_cost(c.name, f);
                out.costs[c.name + "." + f.name] = finish_cost(fc, c.name + "." + f.name, ranges);
            }
        // the same labels, counting the messages between locations (CerCo's lifting, another cost per label)
        metric = Metric::messages;
        for (const Component& c : arch.components())
            for (const Function& f : c.functions)
                with_messages(out.costs[c.name + "." + f.name], function_cost(c.name, f), ranges);
        metric = Metric::steps;
        for (const Client& cl : arch.clients()) {
            const std::string amb = client_ambient(cl.name);
            const Ctx ctx{"", nullptr, amb};
            std::vector<Expr> args;
            for (nat a : cl.args) args.push_back(mdf::Var(a));
            const Stm s = cl.result ? call(*cl.result, cl.component, cl.function, args) : call(cl.component, cl.function, args);
            Sym st;
            // its inputs (one step each), the call, the answer (@done)
            const cost::Cost total =
                cost::add(cost::add(cost::num(static_cast<double>(cl.args.size())), call_cost(s, ctx, st)), cost::num(1));
            out.client_costs[cl.name] = finish_cost(total, amb, ranges);
            metric = Metric::messages;
            Sym sm;
            with_messages(out.client_costs[cl.name], call_cost(s, ctx, sm), ranges);
            metric = Metric::steps;
        }
    }

    void run() {
        for (const FunctionReport& r : out.reports) reports[r.function] = &r;
        for (const Component& c : arch.components()) {
            const std::set<nat> racy = arch.racy(c.location);
            for (const Function& f : c.functions) {
                const std::string k = c.name + "." + f.name;
                Stm body = f.body;
                std::optional<Expr> result = f.result;
                if (opt.sync == SyncPolicy::automatic && !racy.empty()) {
                    // a result reading a racy variable is computed inside the last protected region
                    if (result && !intersect(reads(*result), racy).empty()) {
                        const nat tmp = out.regs.add(Register{k + ".result", c.location, c.name, std::nullopt, false});
                        body = seq({body, arch::assign(tmp, *result)});
                        result = mdf::Var(tmp);
                    }
                    body = protect(body, racy, k, out.regs, &out.notes);
                }
                bodies[k] = body;
                results[k] = result;
                int n = 0;
                number_sites(bodies[k], sites[k], n);
            }
        }
        if (opt.sync == SyncPolicy::none)
            for (const Race& r : arch.races())
                out.notes.push_back("race on " + out.regs[r.var].name + " between " + r.first + " and " + r.second +
                                    (r.write_write ? " (write/write)" : " (read/write)") + ": not protected");
        // servers
        for (const Component& c : arch.components()) {
            std::vector<P> ports;
            const std::string srv = "Srv:" + c.name;
            for (const Function& f : c.functions) {
                const Ctx ctx{c.name, &f, c.location};
                const std::string k = c.name + "." + f.name;
                const std::optional<Expr>& fr = results.at(k);
                std::vector<Expr> result;
                if (fr) result.push_back(*fr);
                P ret = pre(send("ret:" + k, result), constant(srv));
                if (fr) ret = check(ctx, "result", *fr, f.api.output, ret, k + ": result out of contract");
                ports.push_back(pre(recv("call:" + k, f.params), compile(bodies.at(k), ret, ctx)));
            }
            out.defs[srv] = sum(std::move(ports));
        }
        // clients
        std::vector<P> clients;
        for (const Client& cl : arch.clients()) {
            const std::string amb = client_ambient(cl.name);
            const Ctx ctx{"", nullptr, amb};
            const std::string k = "Client:" + cl.name;
            std::vector<Expr> args;
            for (nat a : cl.args) args.push_back(mdf::Var(a));
            Stm s = cl.result ? call(*cl.result, cl.component, cl.function, args) : call(cl.component, cl.function, args);
            P done = pre(event(cl.name + ".done"), cl.repeat ? constant(k) : nil());
            P body = compile_call(s, done, ctx);
            std::vector<Action> reads;
            for (std::size_t i = 0; i < cl.args.size(); ++i) reads.push_back(input(cl.args[i], cl.modes[i]));
            out.defs[k] = amb::seq(reads, body);
            std::vector<P> inside{constant(k)};
            if (openers.contains(amb)) inside.push_back(constant("Open:" + amb));
            clients.push_back(ambient(amb, par(inside)));
        }
        // locations
        std::vector<P> top;
        for (const std::string& l : arch.locations()) {
            std::vector<P> inside;
            for (const Component& c : arch.components())
                if (c.location == l) inside.push_back(constant("Srv:" + c.name));
            for (nat v : locks[l]) {
                const std::string lk = "Lock:" + out.regs[v].name;
                out.defs[lk] = pre(recv("lock:" + out.regs[v].name), pre(recv("unlock:" + out.regs[v].name), constant(lk)));
                inside.push_back(constant(lk));
            }
            if (openers.contains(l)) inside.push_back(constant("Open:" + l));
            top.push_back(ambient(l, par(inside)));
        }
        for (auto& [l, branches] : openers) out.defs["Open:" + l] = sum(branches);
        top.insert(top.end(), clients.begin(), clients.end());
        out.system = par(top);
        out.control = finite_control(out.system, out.defs);
        costs();
        for (const auto& [l, vs] : locks)
            for (nat v : vs) out.notes.push_back("lock on " + out.regs[v].name + " in " + l);
    }
};

}  // namespace

Compiled Architecture::compile(const CompileOptions& opt) const {
    validate();
    Compiled out;
    out.regs = regs_;
    for (const Client& cl : clients_) out.clients.push_back(cl.name);
    out.reports = verify(opt.math, opt.sync, opt.decider);
    Compiler c{*this, opt, out, {}, {}, {}, {}, {}, {}, 0};
    c.run();
    if (opt.deadlock_check) {
        const StaticDeadlocks sd = static_deadlocks(*this);
        if (!sd.definite.empty()) throw std::runtime_error("deployment refused: deadlock detected: " + sd.definite.front());
        if (sd.cycles.empty()) {
            out.deadlock.by_construction = true;
            out.notes.push_back("deadlock-free by construction: no circular wait between components");
        } else {
            out.deadlock = check_deadlocks(out, opt.deadlock_bound);
            out.deadlock.cycles = sd.cycles;
            if (!out.deadlock.deadlocks.empty()) throw std::runtime_error("deployment refused: " + out.deadlock.to_string());
            if (!out.deadlock.complete)
                out.notes.push_back("possible circular wait (" + sd.cycles.front() + "): deadlock check incomplete after " +
                                    std::to_string(out.deadlock.states) + " states");
        }
    }
    return out;
}

StaticDeadlocks static_deadlocks(const Architecture& a) {
    StaticDeadlocks out;
    // calls to other components, per function (calls within a component are inlined)
    std::function<void(const std::string&, const Stm&, std::vector<std::pair<std::string, std::string>>&)> calls_of =
        [&](const std::string& comp, const Stm& s, std::vector<std::pair<std::string, std::string>>& acc) {
            if (s.kind == Stm::Kind::call) {
                if (s.component == comp) calls_of(comp, a.function(comp, s.function).body, acc);
                else acc.emplace_back(s.component, s.function);
            }
            for (const Stm& k : s.kids) calls_of(comp, k, acc);
        };
    // edges (C, D) per client, and re-entries along a client's stacks
    std::map<std::pair<std::string, std::string>, std::set<std::string>> edges;
    for (const Client& cl : a.clients()) {
        std::vector<std::string> stack;
        std::function<void(const std::string&, const std::string&)> visit = [&](const std::string& comp, const std::string& fn) {
            if (std::find(stack.begin(), stack.end(), comp) != stack.end()) {
                std::string chain;
                for (const auto& c : stack) chain += c + " -> ";
                out.definite.push_back("client " + cl.name + " re-enters the busy component " + comp + ": " + chain + comp);
                return;
            }
            stack.push_back(comp);
            std::vector<std::pair<std::string, std::string>> cs;
            calls_of(comp, a.function(comp, fn).body, cs);
            for (const auto& [d, g] : cs) {
                edges[{comp, d}].insert(cl.name);
                visit(d, g);
            }
            stack.pop_back();
        };
        visit(cl.component, cl.function);
    }
    // simple cycles among components, with calls from at least two clients
    std::map<std::string, std::set<std::string>> succ;
    for (const auto& [e, cls] : edges) succ[e.first].insert(e.second);
    std::set<std::string> seen;
    std::vector<std::string> path;
    std::function<void(const std::string&, const std::string&)> dfs = [&](const std::string& start, const std::string& v) {
        path.push_back(v);
        for (const auto& w : succ[v]) {
            if (w == start) {
                std::set<std::string> who;
                for (std::size_t i = 0; i < path.size(); ++i)
                    for (const auto& c : edges[{path[i], i + 1 < path.size() ? path[i + 1] : start}]) who.insert(c);
                if (who.size() >= 2) {
                    std::string cyc;
                    for (const auto& p : path) cyc += p + " -> ";
                    cyc += start + " (clients:";
                    for (const auto& c : who) cyc += " " + c;
                    out.cycles.push_back(cyc + ")");
                }
            } else if (w > start && std::find(path.begin(), path.end(), w) == path.end()) {
                dfs(start, w);  // each cycle once, from its least component
            }
        }
        path.pop_back();
    };
    for (const auto& [v, ws] : succ) dfs(v, v);
    return out;
}

// =========================================================================== deadlocks

std::string DeadlockReport::to_string() const {
    std::ostringstream os;
    if (deadlocks.empty()) {
        os << "no deadlock (" << states << " states" << (complete ? "" : ", incomplete") << ", " << aborted
           << " ending in an abort)";
        return os.str();
    }
    const Deadlock& d = deadlocks.front();
    os << "deadlock detected (" << deadlocks.size() << " deadlocked configuration" << (deadlocks.size() > 1 ? "s" : "")
       << "); waiting:";
    for (const auto& w : d.waiting) os << " " << w;
    os << "\n  trace:";
    for (const auto& a : d.trace) os << "\n    " << a;
    os << "\n  state: " << d.state;
    return os.str();
}

namespace {

std::vector<std::string> waiting_clients(const Compiled& c, const std::string& key) {
    std::vector<std::string> out;
    for (const auto& n : c.clients)
        if (key.find("@" + n + ".done") != std::string::npos) out.push_back(n);
    return out;
}

template <class Config, class Steps, class Ok>
DeadlockReport explore(const Compiled& c, Config start, Steps steps, Ok exhausted_ok, std::size_t max_states,
                       const std::function<std::string(const Config&)>& show_state) {
    DeadlockReport r;
    std::unordered_map<std::string, std::size_t> id;
    std::vector<Config> states{start};
    std::vector<std::pair<std::size_t, std::string>> parent{{0, {}}};
    id.emplace(start.key, 0);
    for (std::size_t k = 0; k < states.size(); ++k) {
        if (states.size() > max_states) {
            r.complete = false;
            break;
        }
        const Config cur = states[k];
        if (is_aborted(cur.term)) {
            ++r.aborted;
            continue;
        }
        auto next = steps(cur);
        if (next.empty()) {
            auto waiting = waiting_clients(c, cur.term.key);
            if (!waiting.empty() && !exhausted_ok(cur)) {
                Deadlock d{waiting, {}, show_state(cur)};
                for (std::size_t q = k; q != 0; q = parent[q].first) d.trace.push_back(parent[q].second);
                std::reverse(d.trace.begin(), d.trace.end());
                r.deadlocks.push_back(std::move(d));
            }
            continue;
        }
        for (auto& [st, n] : next) {
            auto [it, fresh] = id.emplace(n.key, states.size());
            if (fresh) {
                states.push_back(n);
                parent.emplace_back(k, st.action);
            }
        }
    }
    r.states = states.size();
    return r;
}

}  // namespace

DeadlockReport check_deadlocks(const Compiled& c, std::size_t max_states) {
    return explore<Symbolic>(
        c, initial_symbolic(c.system, c.defs, c.regs),
        [&](const Symbolic& s) { return symbolic_steps(s, c.defs, c.regs); }, [](const Symbolic&) { return false; },
        max_states, [&](const Symbolic& s) { return show(s, c.regs); });
}

DeadlockReport check_deadlocks(const Compiled& c, const Inputs& inputs, std::size_t max_states) {
    return explore<Concrete>(
        c, initial_concrete(c.system, c.defs, c.regs),
        [&](const Concrete& s) { return concrete_steps(s, c.defs, c.regs, inputs); },
        [&](const Concrete& s) {
            // a client still to read its inputs, with its input word exhausted: no more requests
            const std::string named = show(s.term, c.regs.naming());
            for (const auto& n : c.clients) {
                const std::string a = client_ambient(n);
                if (named.find("read " + a + ".arg") == std::string::npos) continue;
                const bool own = inputs.by_ambient.contains(a);
                const std::size_t cur = own ? (s.cursors.contains(a) ? s.cursors.at(a) : 0) : s.next_input;
                if (cur >= inputs.word(a).size()) return true;
            }
            return false;
        },
        max_states, [&](const Concrete& s) { return show(s, c.regs); });
}

}  // namespace amb::arch
