#include "ambient/deadcode.hpp"

#include <algorithm>
#include <deque>
#include <functional>

namespace amb::arch {

namespace {

using mdf::absint::AbsStore;
using mdf::absint::AbsVal;
using mdf::absint::VarState;

struct Analysis {
    const Architecture& a;
    mdf::MathConfig math;
    DeadCode out;
    std::map<std::string, int> grown;  // how many times an entry grew (widening after a few)
    std::deque<std::string> work;
    // per (function, line): the sides of the tests seen reachable, the loop bodies entered
    std::set<std::pair<std::string, int>> then_seen, else_seen, tests, loop_seen, loops;
    std::string fn;  // the function being analysed

    bool location_var(nat x) const {
        const Register& r = a.registers()[x];
        return r.private_to.empty() && !r.travels;
    }
    VarState unknown(nat x) const {
        if (location_var(x))
            if (auto inv = a.invariant(x)) return VarState{*inv, false, false};
        return VarState{Interval::top(), false, false};
    }
    // a location variable: whatever another process made of it -- its invariant, at every read
    AbsStore interfere(AbsStore s) const {
        if (!s.reachable()) return s;
        for (const auto& [x, v] : s.vars())
            if (location_var(x)) s.set(x, unknown(x));
        return s;
    }

    void reach(const std::string& callee, const AbsStore& in) {
        auto it = out.entry.find(callee);
        if (it == out.entry.end()) {
            out.entry.emplace(callee, in);
            out.reachable.insert(callee);
            work.push_back(callee);
            return;
        }
        if (in.leq(it->second)) return;
        AbsStore j = it->second.join(in);
        if (++grown[callee] > 3) j = it->second.widen(j);
        it->second = j;
        work.push_back(callee);
    }

    AbsStore post(const Stm& s, AbsStore pre) {
        if (!pre.reachable()) return pre;
        switch (s.kind) {
            case Stm::Kind::skip: return pre;
            case Stm::Kind::assign: {
                const AbsVal v = mdf::absint::abstract_eval(*s.value, interfere(pre), math);
                pre.set(s.var, location_var(s.var) ? unknown(s.var) : VarState{v.range, v.exact, false});
                return pre;
            }
            case Stm::Kind::seq:
                for (const Stm& k : s.kids) pre = post(k, std::move(pre));
                return pre;
            case Stm::Kind::atomic: return post(s.kids[0], std::move(pre));
            case Stm::Kind::ite: {
                const AbsStore in = interfere(pre);
                const AbsStore t = mdf::absint::assume(*s.cond, true, in, math);
                const AbsStore f = mdf::absint::assume(*s.cond, false, in, math);
                tests.emplace(fn, s.line);
                if (t.reachable()) then_seen.emplace(fn, s.line);
                if (f.reachable()) else_seen.emplace(fn, s.line);
                return post(s.kids[0], t).join(post(s.kids[1], f));
            }
            case Stm::Kind::loop: {
                // the head: pre ⊔ post(body, head ∧ b), widened
                loops.emplace(fn, s.line);
                AbsStore head = pre;
                for (int i = 0; i < 12; ++i) {
                    const AbsStore b = mdf::absint::assume(*s.cond, true, interfere(head), math);
                    if (b.reachable()) loop_seen.emplace(fn, s.line);
                    const AbsStore next = pre.join(post(s.kids[0], b));
                    if (next.leq(head)) break;
                    head = i < 3 ? head.join(next) : head.widen(next);
                }
                return mdf::absint::assume(*s.cond, false, interfere(head), math);
            }
            case Stm::Kind::call: {
                const Function& g = a.function(s.component, s.function);
                AbsStore in = AbsStore::start();
                const AbsStore here = interfere(pre);
                bool admitted = true;
                for (std::size_t i = 0; i < g.params.size() && i < s.args.size(); ++i) {
                    AbsVal v = mdf::absint::abstract_eval(s.args[i], here, math);
                    // the call proceeds with arguments in the callee's contract only
                    if (auto c = g.api.inputs.find(g.params[i]); c != g.api.inputs.end()) v.range = v.range.meet(c->second.range);
                    if (v.range.is_empty()) admitted = false;
                    in.set(g.params[i], VarState{v.range, v.exact, false});
                }
                if (admitted) reach(s.component + "." + s.function, in);
                if (s.result) pre.set(*s.result, VarState{g.api.output.value_or(Interval::top()), false, false});
                return admitted ? pre : AbsStore::unreachable();
            }
        }
        return pre;
    }

    void analyse(const std::string& name) {
        const auto dot = name.find('.');
        const Function& f = a.function(name.substr(0, dot), name.substr(dot + 1));
        fn = name;
        ++out.analyses;
        // the arguments as they come; every other register as unknown (a component's own registers
        // keep their values between calls; the location's, whatever the other processes made of them)
        AbsStore s = out.entry.at(name);
        std::set<nat> r, w;
        std::function<void(const Stm&)> acc = [&](const Stm& st) {
            if (st.kind == Stm::Kind::assign) {
                for (nat x : reads(*st.value)) r.insert(x);
                w.insert(st.var);
            }
            if (st.cond)
                for (nat x : reads(*st.cond)) r.insert(x);
            for (const Expr& e : st.args)
                for (nat x : reads(e)) r.insert(x);
            if (st.result) w.insert(*st.result);
            for (const Stm& k : st.kids) acc(k);
        };
        acc(f.body);
        if (f.result)
            for (nat x : reads(*f.result)) r.insert(x);
        for (nat x : r)
            if (std::find(f.params.begin(), f.params.end(), x) == f.params.end()) s.set(x, unknown(x));
        out.used.insert(r.begin(), r.end());
        out.used.insert(w.begin(), w.end());
        for (nat p : f.params) out.used.insert(p);
        post(f.body, s);
    }
};

}  // namespace

DeadCode dead_code(const Architecture& a, const mdf::MathConfig& math) {
    Analysis an{a, math, {}, {}, {}, {}, {}, {}, {}, {}, {}};
    for (const Client& c : a.clients()) {
        const Function& f = a.function(c.component, c.function);
        AbsStore in = AbsStore::start();
        for (nat p : f.params) {
            auto it = f.api.inputs.find(p);
            in.set(p, VarState{it == f.api.inputs.end() ? Interval::top() : it->second.range, it != f.api.inputs.end() && it->second.exact_only, false});
        }
        an.reach(c.component + "." + c.function, in);
    }
    while (!an.work.empty()) {
        const std::string f = an.work.front();
        an.work.pop_front();
        an.analyse(f);
    }
    // the last analyses saw every entry at its fixpoint: a side never seen reachable is dead
    an.then_seen.clear();
    an.else_seen.clear();
    an.loop_seen.clear();
    an.tests.clear();
    an.loops.clear();
    an.out.used.clear();
    for (const auto& f : an.out.reachable) an.analyse(f);
    for (const auto& t : an.tests) {
        if (t.second <= 0) continue;  // (a test the compiler wrote: no line of the source)
        if (!an.then_seen.contains(t)) an.out.dead_then.insert(t);
        if (!an.else_seen.contains(t)) an.out.dead_else.insert(t);
    }
    for (const auto& l : an.loops)
        if (l.second > 0 && !an.loop_seen.contains(l)) an.out.dead_loop.insert(l);
    return an.out;
}

}  // namespace amb::arch
