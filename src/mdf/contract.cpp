// formallogic -- interval contracts: verification and guarded execution.
// GNU GPL v3 or later (see COPYING).
#include "mdf/contract.hpp"

#include <limits>

#include <sstream>

#include "mdf/fixed.hpp"
#include "mdf/print.hpp"

namespace mdf::absint {

namespace {
const VarState UNSET{Interval::empty(), true, true};
const Interval ZERO = Interval::point(Rational());
}  // namespace

// =========================================================================== AbsStore

VarState AbsStore::get(nat x) const {
    auto it = vars_.find(x);
    return it == vars_.end() ? UNSET : it->second;
}

bool AbsStore::leq(const AbsStore& o) const {
    if (!reachable_) return true;
    if (!o.reachable_) return false;
    std::set<nat> keys;
    for (const auto& [x, v] : vars_) keys.insert(x);
    for (const auto& [x, v] : o.vars_) keys.insert(x);
    for (nat x : keys) {
        const VarState a = get(x), b = o.get(x);
        if (!a.range.leq(b.range) || (b.exact && !a.exact) || (a.maybe_unset && !b.maybe_unset)) return false;
    }
    return true;
}

template <class F>
AbsStore AbsStore::combine(const AbsStore& o, F f) const {
    AbsStore r = start();
    std::set<nat> keys;
    for (const auto& [x, v] : vars_) keys.insert(x);
    for (const auto& [x, v] : o.vars_) keys.insert(x);
    for (nat x : keys) {
        VarState v = f(get(x), o.get(x));
        if (!(v == UNSET)) r.vars_[x] = v;
    }
    return r;
}

AbsStore AbsStore::join(const AbsStore& o) const {
    if (!reachable_) return o;
    if (!o.reachable_) return *this;
    return combine(o, [](const VarState& a, const VarState& b) {
        return VarState{a.range.join(b.range), a.exact && b.exact, a.maybe_unset || b.maybe_unset};
    });
}

AbsStore AbsStore::meet(const AbsStore& o) const {
    if (!reachable_ || !o.reachable_) return unreachable();
    return combine(o, [](const VarState& a, const VarState& b) {
        return VarState{a.range.meet(b.range), a.exact || b.exact, a.maybe_unset && b.maybe_unset};
    });
}

AbsStore AbsStore::widen(const AbsStore& next) const {
    if (!reachable_) return next;
    if (!next.reachable_) return *this;
    return combine(next, [](const VarState& a, const VarState& b) {
        return VarState{a.range.widen(b.range), a.exact && b.exact, a.maybe_unset || b.maybe_unset};
    });
}

AbsStore AbsStore::narrow(const AbsStore& next) const {
    if (!reachable_ || !next.reachable_) return next;
    return combine(next, [](const VarState& a, const VarState& b) {
        return VarState{a.range.narrow(b.range), b.exact, b.maybe_unset};
    });
}

std::string AbsStore::to_string() const {
    if (!reachable_) return "⊥";
    std::string s = "{";
    bool first = true;
    for (const auto& [x, v] : vars_) {
        s += (first ? "x" : ", x") + std::to_string(x) + " ∈ " + v.range.to_string();
        if (v.maybe_unset) s += " (maybe unset)";
        first = false;
    }
    return s + "}";
}

AbsStore AbsStoreLattice::top() const {
    AbsStore s = AbsStore::start();
    for (nat x : variables) s.set(x, VarState{Interval::top(), false, true});
    return s;
}

// =========================================================================== abstract semantics

namespace {

/// a function defined on part of the reals (or of the integers): its applications are obligations
bool partial(Fn f) {
    switch (f) {
        case Fn::div:
        case Fn::idiv:
        case Fn::mod:
        case Fn::pow:
        case Fn::sqrt:
        case Fn::root:
        case Fn::log:
        case Fn::log2:
        case Fn::log10:
        case Fn::logb:
        case Fn::tan:
        case Fn::cot:
        case Fn::sec:
        case Fn::csc:
        case Fn::asin:
        case Fn::acos:
        case Fn::atan2:
        case Fn::acosh:
        case Fn::atanh:
        case Fn::gamma:
        case Fn::fact:
        case Fn::quot: return true;
        default: return false;
    }
}

struct Analyzer {
    Analyzer(const Contract& c, const MathConfig& m) : contract(c), cfg(m) {}
    const Contract& contract;
    MathConfig cfg;
    bool recording = true;
    std::map<nat, AbsStore> before;
    std::map<std::pair<nat, nat>, Obligation> obligations;
    std::map<std::pair<nat, std::string>, Obligation> operations;  ///< (label, the operation's source)
    std::set<std::pair<nat, std::string>> warnings;
    std::map<std::pair<nat, std::string>, VerificationReport::Domain> domains;  ///< (label, the application)
    std::set<nat> variables;
    nat label = 0;

    void warn(const std::string& w) {
        if (recording) warnings.emplace(label, w);
    }

    AbsVal read(nat x, const AbsStore& s) {
        const VarState v = s.get(x);
        if (v.maybe_unset) warn("x" + std::to_string(x) + " may be read before being assigned");
        return {v.maybe_unset ? v.range.join(ZERO) : v.range, v.exact};
    }

    AbsVal eval(const Expr& e, const AbsStore& s) {
        const auto& n = e.node();
        if (auto p = std::get_if<Expr::Var>(&n)) return read(p->id, s);
        if (auto p = std::get_if<Expr::Nat>(&n)) return {Interval::point(Rational(BigInt::parse(std::to_string(p->value)))), true};
        if (auto p = std::get_if<Expr::Num>(&n)) return abstract_number(p->value);
        if (auto p = std::get_if<Expr::Const>(&n)) return abstract_number(p->c == Constant::pi ? pi_value() : e_value());
        std::vector<AbsVal> args;
        Fn f;
        if (auto p = std::get_if<Expr::App>(&n)) {
            if (p->ext && (p->ext->builtin == Extern::Builtin::checked || p->ext->builtin == Extern::Builtin::defined) && p->args.size() == 1) {
                // x, ok := f(…): no obligation inside (ok reports what is outside f's domain); its value
                // is f's, the safe values included; ok is 0 or 1
                const bool was = recording;
                recording = false;
                const AbsVal v = eval(p->args[0], s);
                recording = was;
                if (p->ext->builtin == Extern::Builtin::defined) return {Interval::closed(Rational(0), Rational(1)), true};
                return v;
            }
            for (const Expr& a : p->args) args.push_back(eval(a, s));
            if (p->ext) {
                if (p->ext->range) return {Interval::closed(p->ext->range->first, p->ext->range->second), true};
                return {p->ext->natural ? Interval::at_least(Rational(0)) : Interval::top(), true};
            }
            f = p->fn;
        } else {
            const auto& v = std::get<Expr::Val>(n);
            args = {eval(v.lhs, s), eval(v.rhs, s)};
            f = v.op == Aop::sum ? Fn::add : (v.op == Aop::dif ? Fn::sub : Fn::mul);
        }
        if ((f == Fn::int64 || f == Fn::binary64) && recording) {
            // the operation's result must be a machine number: an obligation
            const Interval range = f == Fn::int64 ? Interval::closed(Rational(BigInt(std::numeric_limits<long long>::min())),
                                                                     Rational(BigInt(std::numeric_limits<long long>::max())))
                                                  : Interval::closed(-*Rational::from_double(std::numeric_limits<double>::max()),
                                                                     *Rational::from_double(std::numeric_limits<double>::max()));
            const auto& arg = std::get<Expr::App>(n).args[0];
            auto [it, fresh] = operations.emplace(std::pair{label, to_source(arg)}, Obligation{label, 0, range, args[0].range, false});
            if (!fresh) it->second.computed = it->second.computed.join(args[0].range);
            it->second.proven = it->second.computed.leq(range);
        }
        std::vector<std::string> w;
        AbsVal r = abstract_apply(f, args, cfg, &w);
        for (const std::string& m : w) warn(to_source(e) + ": " + m.substr(m.find(": ") + 2));
        if (recording && partial(f)) {
            // the arguments' intervals within the function's real domain: an obligation
            const std::string src = to_source(e);
            auto [it, fresh] = domains.emplace(std::pair{label, src}, VerificationReport::Domain{label, src, "", true});
            for (const std::string& m : w) {
                it->second.proven = false;
                if (it->second.why.empty()) it->second.why = m.substr(m.find(": ") + 2);
            }
            (void)fresh;
        }
        return r;
    }

    /// Narrow x after the test `x op other` (or its negation) held.
    void refine_var(AbsStore& s, nat x, Rop op, const AbsVal& other) {
        VarState v = s.get(x);
        const Interval range = refine(AbsVal{v.range, v.exact}, op, other, cfg);
        const bool unset_ok = v.maybe_unset && !refine(AbsVal{ZERO, true}, op, other, cfg).is_empty();
        if (range.is_empty() && !unset_ok) {
            s = AbsStore::unreachable();
            return;
        }
        s.set(x, VarState{range, v.exact, unset_ok});
    }

    /// The stores in which `b` evaluates to `truth`.
    AbsStore filter(const BExpr& b, bool truth, AbsStore s) {
        if (!s.reachable()) return s;
        const auto& n = b.node();
        if (std::holds_alternative<BExpr::TT>(n)) return truth ? s : AbsStore::unreachable();
        if (std::holds_alternative<BExpr::FF>(n)) return truth ? AbsStore::unreachable() : s;
        if (auto p = std::get_if<BExpr::Not>(&n)) return filter(p->arg, !truth, s);
        if (auto p = std::get_if<BExpr::BVal>(&n)) {
            // both sides are always evaluated (and can warn)
            const bool conj = (p->op == Bop::aand) == truth;  // a ∧ b true, or a ∨ b false: both hold
            if (conj) return filter(p->rhs, truth, filter(p->lhs, truth, s));
            return filter(p->lhs, truth, s).join(filter(p->rhs, truth, s));
        }
        const auto& a = std::get<BExpr::AVal>(n);
        const Rop op = truth ? a.op : rop_negate(a.op);
        const AbsVal L = eval(a.lhs, s), R = eval(a.rhs, s);
        if (refine(L, op, R, cfg).is_empty()) return AbsStore::unreachable();
        if (auto x = std::get_if<Expr::Var>(&a.lhs.node())) refine_var(s, x->id, op, R);
        if (!s.reachable()) return s;
        if (auto y = std::get_if<Expr::Var>(&a.rhs.node())) refine_var(s, y->id, rop_swap(op), L);
        return s;
    }

    void record_before(nat l, const AbsStore& s) {
        if (!recording) return;
        auto [it, fresh] = before.emplace(l, s);
        if (!fresh) it->second = it->second.join(s);
    }

    AbsStore post(const IdxStm& stm, AbsStore pre) {
        const auto& n = stm.node();
        if (auto p = std::get_if<IdxStm::Assign>(&n)) {
            if (!pre.reachable()) return pre;
            label = p->label;
            record_before(p->label, pre);
            const AbsVal v = eval(p->value, pre);
            if (recording)
                if (auto b = contract.bounds.find(p->var); b != contract.bounds.end()) {
                    auto [it, fresh] = obligations.emplace(std::pair{p->label, p->var},
                                                           Obligation{p->label, p->var, b->second, v.range, false});
                    if (!fresh) it->second.computed = it->second.computed.join(v.range);
                    it->second.proven = it->second.computed.leq(b->second);
                }
            pre.set(p->var, VarState{v.range, v.exact, false});
            return pre;
        }
        if (auto p = std::get_if<IdxStm::Skip>(&n)) {
            if (pre.reachable()) record_before(p->label, pre);
            return pre;
        }
        if (auto p = std::get_if<IdxStm::Concat>(&n)) return post(p->second, post(p->first, pre));
        if (auto p = std::get_if<IdxStm::Ifte>(&n)) {
            if (!pre.reachable()) return pre;
            label = p->label;
            record_before(p->label, pre);
            AbsStore t = filter(p->cond, true, pre);
            label = p->label;
            AbsStore f = filter(p->cond, false, pre);
            AbsStore a = post(p->then_branch, t);
            return a.join(post(p->else_branch, f));
        }
        const auto& w = std::get<IdxStm::While>(n);
        if (!pre.reachable()) return pre;
        // loop head: least fixpoint of X ↦ pre ⊔ post(body, X ∧ b), by widening and narrowing
        const bool was = recording;
        recording = false;
        AbsStoreLattice L{variables};
        auto F = [&](const AbsStore& x) {
            label = w.label;
            return pre.join(post(w.body, filter(w.cond, true, x)));
        };
        const auto fp = lattice::lfp_widening(
            L, F, [](const AbsStore& a, const AbsStore& b) { return a.widen(b); },
            [](const AbsStore& a, const AbsStore& b) { return a.narrow(b); }, 3, 2);
        const AbsStore head = fp.converged ? fp.value : L.top();
        recording = was;
        // one more pass over the loop with the invariant, recording
        label = w.label;
        record_before(w.label, head);
        const AbsStore in = filter(w.cond, true, head);
        post(w.body, in);
        label = w.label;
        return filter(w.cond, false, head);
    }
};

void collect_variables(const IdxStm& s, std::set<nat>& out) {
    const auto& n = s.node();
    if (auto p = std::get_if<IdxStm::Assign>(&n)) out.insert(p->var);
    else if (auto p = std::get_if<IdxStm::Concat>(&n)) {
        collect_variables(p->first, out);
        collect_variables(p->second, out);
    } else if (auto p = std::get_if<IdxStm::Ifte>(&n)) {
        collect_variables(p->then_branch, out);
        collect_variables(p->else_branch, out);
    } else if (auto p = std::get_if<IdxStm::While>(&n)) {
        collect_variables(p->body, out);
    }
}

}  // namespace

AbsVal abstract_eval(const Expr& e, const AbsStore& s, const MathConfig& cfg, std::vector<std::string>* warnings) {
    Contract none;
    Analyzer a{none, cfg};
    const AbsVal v = a.eval(e, s);
    if (warnings)
        for (const auto& [l, w] : a.warnings) warnings->push_back(w);
    return v;
}

AbsStore assume(const BExpr& b, bool truth, const AbsStore& s, const MathConfig& cfg) {
    Contract none;
    Analyzer a{none, cfg};
    return a.filter(b, truth, s);
}

VerificationReport verify(const Program& p, const Contract& c, const MathConfig& cfg) {
    Analyzer a{c, cfg};
    collect_variables(p.labelled(), a.variables);
    for (nat x : mdf::fixed::fv(p)) a.variables.insert(x);
    AbsStore init = AbsStore::start();
    for (const auto& [x, in] : c.inputs) init.set(x, VarState{in.range, in.exact_only, false});
    VerificationReport r;
    r.final_store = a.post(p.labelled(), init);
    r.before = std::move(a.before);
    for (auto& [k, o] : a.obligations) {
        r.verified = r.verified && o.proven;
        r.obligations.push_back(o);
    }
    for (const auto& w : a.warnings) r.warnings.push_back(w);
    for (auto& [k, o] : a.operations) {
        r.verified = r.verified && o.proven;
        r.operations.emplace_back(o, k.second);
    }
    for (auto& [k, d] : a.domains) {
        r.verified = r.verified && d.proven;
        r.domains.push_back(d);
    }
    return r;
}

std::string VerificationReport::to_string() const {
    std::ostringstream os;
    os << (verified ? "verified: every bound holds" : "NOT verified: some bound may be violated") << '\n';
    for (const Obligation& o : obligations)
        os << "  label " << o.label << ": x" << o.var << " ∈ " << o.computed.to_string()
           << (o.proven ? "  ⊆ " : "  ⊈ ") << o.required.to_string() << (o.proven ? "  proven" : "  NOT PROVEN") << '\n';
    for (const auto& [o, src] : operations)
        os << "  label " << o.label << ": " << src << " ∈ " << o.computed.to_string() << (o.proven ? "  ⊆ " : "  ⊈ ")
           << o.required.to_string() << (o.proven ? "  proven" : "  NOT PROVEN") << '\n';
    for (const auto& d : domains)
        os << "  label " << d.label << ": " << d.source << " within its domain" << (d.proven ? "  proven" : "  NOT PROVEN (" + d.why + ")") << '\n';
    for (const auto& [l, w] : warnings) os << "  warning, label " << l << ": " << w << '\n';
    return os.str();
}

// =========================================================================== guarded execution

const char* status_name(GuardedRun::Status s) noexcept {
    switch (s) {
        case GuardedRun::Status::completed: return "completed";
        case GuardedRun::Status::precondition_violated: return "aborted: precondition violated";
        case GuardedRun::Status::refused: return "refused: contract not verified";
        case GuardedRun::Status::bound_violated: return "aborted: bound violated";
        case GuardedRun::Status::out_of_fuel: return "stopped: out of fuel";
    }
    return "?";
}

std::vector<std::string> precondition_violations(const Contract& c, const Store& s) {
    std::vector<std::string> out;
    for (const auto& [x, in] : c.inputs) {
        auto it = s.find(x);
        const std::string name = "x" + std::to_string(x);
        if (it == s.end()) {
            out.push_back(name + " is missing (required in " + in.range.to_string() + ")");
            continue;
        }
        if (!in.range.contains(it->second))
            out.push_back(name + " = " + it->second.to_string() + " ∉ " + in.range.to_string());
        else if (in.exact_only && !it->second.is_exact())
            out.push_back(name + " = " + it->second.to_string() + " is not an exact number");
    }
    for (const auto& [x, v] : s)
        if (!c.inputs.count(x)) out.push_back("x" + std::to_string(x) + " is not an input of the contract");
    return out;
}

GuardedRun guarded_run(const Program& p, const Contract& c, const Store& inputs, OnUnproven policy, RunOptions opt) {
    GuardedRun g;
    g.report = verify(p, c, opt.math);
    if (auto v = precondition_violations(c, inputs); !v.empty()) {
        g.status = GuardedRun::Status::precondition_violated;
        for (const std::string& m : v) g.message += (g.message.empty() ? "" : "; ") + m;
        return g;
    }
    if (!g.report.verified) {
        if (policy == OnUnproven::refuse) {
            g.status = GuardedRun::Status::refused;
            g.message = "some bounds are not proven; run refused";
            return g;
        }
        g.runtime_checks = true;
        const auto bounds = c.bounds;
        auto previous = opt.on_assign;
        opt.on_assign = [bounds, previous](nat label, nat var, const Number& v) -> std::optional<std::string> {
            if (auto b = bounds.find(var); b != bounds.end() && !b->second.contains(v))
                return "label " + std::to_string(label) + ": x" + std::to_string(var) + " = " + v.to_string() +
                       " ∉ " + b->second.to_string();
            if (previous) return previous(label, var, v);
            return std::nullopt;
        };
    }
    g.execution = run(p, inputs, opt);
    if (g.execution.aborted) {
        g.status = GuardedRun::Status::bound_violated;
        g.message = g.execution.abort_reason;
    } else if (!g.execution.terminated) {
        g.status = GuardedRun::Status::out_of_fuel;
        g.message = "the step budget ran out";
    }
    return g;
}

}  // namespace mdf::absint
