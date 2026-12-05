// formallogic -- an interpreter for the (extended) While language.
// GNU GPL v3 or later (see COPYING).
#include "mdf/eval.hpp"

#include <limits>

#include "mdf/print.hpp"

namespace mdf {

namespace {

struct Ctx {
    const Store& store;
    const MathConfig& cfg;
    std::vector<Diagnostic>* diags;
    nat label;
    nat step;
};

void note(Ctx& c, const std::string& msg) {
    if (c.diags) c.diags->push_back(Diagnostic{c.label, c.step, msg});
}

Number nat_number(nat v) {
    if (v <= static_cast<nat>(std::numeric_limits<long long>::max())) return Number(static_cast<long long>(v));
    return Number(BigInt::parse(std::to_string(v)));
}

Safe eval_expr(const Expr& e, Ctx& c);

/// Apply f to already evaluated arguments; report the operation if it is inadmissible.
Safe apply_and_note(const Expr& e, Fn f, std::vector<Safe>& args, Ctx& c) {
    std::vector<Number> values;
    int adm = 1;
    std::string reason;
    for (Safe& a : args) {
        values.push_back(a.value);
        if (!a.admissible) {
            adm = 0;
            if (reason.empty()) reason = a.reason;
        }
    }
    Safe r = apply(f, values, c.cfg);
    if (!r.admissible) {
        std::string msg = to_source(e) + " with ";
        for (std::size_t k = 0; k < values.size(); ++k) msg += (k ? ", " : "") + values[k].to_string();
        note(c, msg + ": " + r.reason);
        if (reason.empty()) reason = r.reason;
        adm = 0;
    }
    return {r.value, adm, reason};
}

Safe eval_expr(const Expr& e, Ctx& c) {
    const auto& n = e.node();
    if (auto p = std::get_if<Expr::Var>(&n)) {
        auto it = c.store.find(p->id);
        if (it != c.store.end()) return {it->second, 1, {}};
        const std::string why = "x" + std::to_string(p->id) + " is read before being assigned";
        note(c, why);
        return {Number(0), 0, why};
    }
    if (auto p = std::get_if<Expr::Nat>(&n)) return {nat_number(p->value), 1, {}};
    if (auto p = std::get_if<Expr::Num>(&n)) return {p->value, 1, {}};
    if (auto p = std::get_if<Expr::Const>(&n)) return {p->c == Constant::pi ? pi_value() : e_value(), 1, {}};
    if (auto p = std::get_if<Expr::App>(&n)) {
        if (p->ext && (p->ext->builtin == Extern::Builtin::checked || p->ext->builtin == Extern::Builtin::defined) && p->args.size() == 1) {
            // x, ok := f(…): f's value (its safe value outside its domain) and whether it was defined;
            // the step stays admissible -- the program tests ok
            Ctx quiet{c.store, c.cfg, nullptr, c.label, c.step};
            const Safe s = eval_expr(p->args[0], quiet);
            if (p->ext->builtin == Extern::Builtin::checked) return {s.value, 1, {}};
            return {Number(s.admissible ? 1 : 0), 1, {}};
        }
        std::vector<Safe> args;
        for (const Expr& a : p->args) args.push_back(eval_expr(a, c));
        if (p->ext) {
            // an external function (a verified private function): one step
            std::vector<Number> values;
            std::string reason;
            for (const Safe& a : args) {
                values.push_back(a.value);
                if (!a.admissible && reason.empty()) reason = a.reason;
            }
            Safe r = p->ext->apply(values);
            if (!r.admissible) {
                note(c, to_source(e) + ": " + r.reason);
                return r;
            }
            if (!reason.empty()) return Safe{r.value, 0, reason};
            return r;
        }
        return apply_and_note(e, p->fn, args, c);
    }
    const auto& v = std::get<Expr::Val>(n);
    std::vector<Safe> args{eval_expr(v.lhs, c), eval_expr(v.rhs, c)};
    const Fn f = v.op == Aop::sum ? Fn::add : (v.op == Aop::dif ? Fn::sub : Fn::mul);
    return apply_and_note(e, f, args, c);
}

SafeBool eval_bexpr(const BExpr& b, Ctx& c) {
    const auto& n = b.node();
    if (std::holds_alternative<BExpr::TT>(n)) return {true, 1, {}};
    if (std::holds_alternative<BExpr::FF>(n)) return {false, 1, {}};
    if (auto p = std::get_if<BExpr::Not>(&n)) {
        SafeBool r = eval_bexpr(p->arg, c);
        r.value = !r.value;
        return r;
    }
    auto merge = [](SafeBool& r, int adm, const std::string& why) {
        if (!adm) {
            r.admissible = 0;
            if (r.reason.empty()) r.reason = why;
        }
    };
    if (auto p = std::get_if<BExpr::BVal>(&n)) {
        SafeBool l = eval_bexpr(p->lhs, c), r = eval_bexpr(p->rhs, c);  // both sides are evaluated
        SafeBool out{p->op == Bop::aand ? (l.value && r.value) : (l.value || r.value), 1, {}};
        merge(out, l.admissible, l.reason);
        merge(out, r.admissible, r.reason);
        return out;
    }
    const auto& a = std::get<BExpr::AVal>(n);
    const Safe l = eval_expr(a.lhs, c), r = eval_expr(a.rhs, c);
    SafeBool out{rop_holds(a.op, compare_tolerant(l.value, r.value, c.cfg)), 1, {}};
    merge(out, l.admissible, l.reason);
    merge(out, r.admissible, r.reason);
    return out;
}

struct Runner {
    const RunOptions& opt;
    Execution ex;
    std::vector<Diagnostic> scratch;

    bool out_of_fuel() const { return ex.steps >= opt.fuel; }

    /// Account for one block execution; false if the budget is exhausted.
    bool begin_block() {
        if (out_of_fuel()) {
            ex.terminated = false;
            return false;
        }
        ++ex.steps;
        scratch.clear();
        return true;
    }

    void end_block(int admissible) {
        if (admissible) return;
        ex.admissible = 0;
        ++ex.inadmissible_steps;
        for (Diagnostic& d : scratch)
            if (ex.diagnostics.size() < opt.max_diagnostics) ex.diagnostics.push_back(std::move(d));
    }

    /// false when the run must stop (fuel).
    bool exec(const IdxStm& s) {
        const auto& n = s.node();
        if (auto p = std::get_if<IdxStm::Assign>(&n)) {
            if (!begin_block()) return false;
            Ctx c{ex.store, opt.math, &scratch, p->label, ex.steps};
            Safe v = eval_expr(p->value, c);
            ex.store[p->var] = v.value;
            end_block(v.admissible);
            if (opt.on_assign)
                if (auto why = opt.on_assign(p->label, p->var, v.value)) {
                    ex.aborted = true;
                    ex.terminated = false;
                    ex.abort_reason = *why;
                    return false;
                }
            return true;
        }
        if (std::holds_alternative<IdxStm::Skip>(n)) return begin_block();
        if (auto p = std::get_if<IdxStm::Concat>(&n)) return exec(p->first) && exec(p->second);
        if (auto p = std::get_if<IdxStm::Ifte>(&n)) {
            if (!begin_block()) return false;
            Ctx c{ex.store, opt.math, &scratch, p->label, ex.steps};
            const SafeBool t = eval_bexpr(p->cond, c);
            end_block(t.admissible);
            return exec(t.value ? p->then_branch : p->else_branch);
        }
        const auto& w = std::get<IdxStm::While>(n);
        for (;;) {
            if (!begin_block()) return false;
            Ctx c{ex.store, opt.math, &scratch, w.label, ex.steps};
            const SafeBool t = eval_bexpr(w.cond, c);
            end_block(t.admissible);
            if (!t.value) return true;
            if (!exec(w.body)) return false;
        }
    }
};

}  // namespace

Safe eval(const Expr& e, const Store& s, const MathConfig& cfg, std::vector<Diagnostic>* diagnostics) {
    Ctx c{s, cfg, diagnostics, 0, 0};
    return eval_expr(e, c);
}

SafeBool eval(const BExpr& b, const Store& s, const MathConfig& cfg, std::vector<Diagnostic>* diagnostics) {
    Ctx c{s, cfg, diagnostics, 0, 0};
    return eval_bexpr(b, c);
}

Execution run(const Program& p, Store initial, const RunOptions& opt) {
    Runner r{opt, Execution{}, {}};
    r.ex.store = std::move(initial);
    r.exec(p.labelled());
    return std::move(r.ex);
}

}  // namespace mdf
