// formallogic -- tests of finite-control mobile ambients with Multi-CCS,
// registers (concrete / FRA-style symbolic) and components.
// GNU GPL v3 or later (see COPYING).
#include <algorithm>
#include <deque>
#include <functional>
#include <map>
#include <iostream>
#include <set>

#include <hml/hml.h>

#include "ambient/architecture.hpp"
#include "mdf/program_graph.hpp"

static int failures = 0;
#define CHECK(c)                                                                         \
    do {                                                                                 \
        if (!(c)) {                                                                      \
            ++failures;                                                                  \
            std::cerr << __FILE__ << ":" << __LINE__ << ": CHECK failed: " #c << "\n";   \
        }                                                                                \
    } while (0)

using namespace amb;
using mdf::Number;
using mdf::Var;

static std::size_t stuck_states(const LTS& lts) {
    return mdf::holds(lts, hml_formula::LBOX(Act(true), hml_formula::FALSEHOOD())).size();
}

static bool has_action(const LTS& lts, const std::string& needle) {
    for (const auto& a : lts.A)
        if (a.find(needle) != std::string::npos) return true;
    return false;
}

static StringSet actions_with(const LTS& lts, const std::string& needle) {
    StringSet s;
    for (const auto& a : lts.A)
        if (a.find(needle) != std::string::npos) s.insert(a);
    return s;
}

// ---------------------------------------------------------------------------

static void test_sync() {
    auto it = [](Item::Kind k, const std::string& c) {
        Item i;
        i.kind = k;
        i.chan = c;
        return i;
    };
    const Item as = it(Item::Kind::send, "a"), ar = it(Item::Kind::recv, "a"), bs = it(Item::Kind::send, "b");
    // a synchronisation leaves a marker naming its channel (for the labels): strip it
    auto strip = [](std::vector<Seq> rs) {
        for (auto& r : rs) {
            CHECK(std::any_of(r.begin(), r.end(), [](const Item& i) { return i.kind == Item::Kind::synced; }));
            r.erase(std::remove_if(r.begin(), r.end(), [](const Item& i) { return i.kind == Item::Kind::synced; }), r.end());
        }
        return rs;
    };
    auto r = strip(sync({as}, {ar}));
    CHECK(r.size() == 1 && r[0].empty());  // Sync(ā, a, τ)
    r = strip(sync({as, bs}, {ar}));
    CHECK(r.size() == 1 && r[0].size() == 1 && r[0][0].chan == "b");  // Sync(ā b̄, a, b̄)
    CHECK(sync({bs}, {ar}).empty());  // no complementary pair: no synchronisation
    // values: a!(2) with a?(x) leaves x:=2
    Item s = as, v = ar;
    s.args = {mdf::Int(2)};
    v.params = {7};
    r = strip(sync({s}, {v}));
    CHECK(r.size() == 1 && r[0].size() == 1 && r[0][0].kind == Item::Kind::effect && r[0][0].eff->reg == 7);
    // the label of a closed handshake names its channel
    auto red = reductions(normalize(par({pre(send("call:S.f"), nil()), pre(recv("call:S.f"), nil())}), {}), {});
    CHECK(red.size() == 1 && red[0].first.text == "τ⟨call:S.f⟩");
    v.params = {};
    CHECK(sync({s}, {v}).empty());  // arity mismatch
}

static void test_mobility() {
    // n[in m.out m.0] | m[0]  →In  m[n[out m]]  →Out  n[] | m[]
    P p = par({ambient("n", seq({in("m"), out("m")}, nil())), ambient("m", nil())});
    auto g = process_lts(p, {});
    CHECK(g.complete);
    CHECK(g.states.size() == 3);
    CHECK(has_action(g.lts, "n in m"));
    CHECK(has_action(g.lts, "n out m"));
    // open n.a!.0 | n[a?.0] → a!.0 | a?.0 → 0
    P q = par({pre(open("n"), pre(send("a"), nil())), ambient("n", pre(recv("a"), nil()))});
    auto h = process_lts(q, {});
    CHECK(h.states.size() == 3);
    CHECK(has_action(h.lts, "open n"));
    // communication is local: n[a!] | a? does not reduce, n[a! | a?] does
    CHECK(reductions(normalize(par({ambient("n", pre(send("a"), nil())), pre(recv("a"), nil())}), {}), {}).empty());
    CHECK(reductions(normalize(ambient("n", par({pre(send("a"), nil()), pre(recv("a"), nil())})), {}), {}).size() == 1);
    // the step inside an ambient is labelled with its path
    auto r = reductions(normalize(ambient("m", ambient("n", par({pre(send("a"), nil()), pre(recv("a"), nil())}))), {}), {});
    CHECK(r.size() == 1 && r[0].first.where == "m/n");
}

static void test_restriction() {
    // (νa)a!.0 | a?.0: the two a are different names (the binder is renamed apart)
    P p = par({res("a", pre(send("a"), nil())), pre(recv("a"), nil())});
    CHECK(reductions(normalize(p, {}), {}).empty());
    P q = res("a", par({pre(send("a"), nil()), pre(recv("a"), nil())}));
    CHECK(reductions(normalize(q, {}), {}).size() == 1);
    // S-Res: a restricted channel is not observable
    Options open_sys{false};
    CHECK(reductions(normalize(res("a", pre(send("a"), nil())), {}), {}, open_sys).empty());
    CHECK(reductions(normalize(pre(send("a"), nil()), {}), {}, open_sys).size() == 1);
    // unused restrictions are dropped: (νa)0 ≡ 0
    CHECK(normalize(res("a", nil()), {}).key == "0");
}

static void test_strong_prefix() {
    // ⌊l1!⌋.l2!.@cs  |  l1?  |  l2?   → one τ step acquiring both
    P acq = strong(send("l1"), pre(send("l2"), pre(event("cs"), nil())));
    P both = par({acq, pre(recv("l1"), nil()), pre(recv("l2"), nil())});
    auto r = reductions(normalize(both, {}), {});
    CHECK(r.size() == 1);
    // with only one lock available, the transaction cannot happen (atomicity)
    P one = par({acq, pre(recv("l1"), nil())});
    CHECK(reductions(normalize(one, {}), {}).empty());
    // S-Pref3 needs the continuation to move: ⌊a!⌋.0 is stuck even with a partner
    CHECK(reductions(normalize(par({strong(send("a"), nil()), pre(recv("a"), nil())}), {}), {}).empty());
    // ⌊τ⌋.P moves as P (S-Pref1); effects inside a transaction stay in order
    P t = par({strong(tau(), pre(send("a"), nil())), pre(recv("a"), nil())});
    CHECK(reductions(normalize(t, {}), {}).size() == 1);
}

/// Dining philosophers: with forks taken one at a time the system can
/// deadlock; with Multi-CCS strong prefixes (both forks in one transaction) not.
static void test_philosophers() {
    for (bool atomic_take : {false, true}) {
        Defs d;
        const int n = 3;
        std::vector<P> sys;
        for (int i = 0; i < n; ++i) {
            const std::string f = "f" + std::to_string(i), g = "f" + std::to_string((i + 1) % n);
            const std::string phil = "Phil" + std::to_string(i), fork = "Fork" + std::to_string(i);
            P eat = pre(event("eat" + std::to_string(i)), pre(send("dn_" + f), pre(send("dn_" + g), constant(phil))));
            d[phil] = atomic_take ? strong(send("up_" + f), pre(send("up_" + g), eat))
                                  : pre(send("up_" + f), pre(send("up_" + g), eat));
            d[fork] = pre(recv("up_" + f), pre(recv("dn_" + f), constant(fork)));
            sys.push_back(constant(phil));
            sys.push_back(constant(fork));
        }
        P p = par(sys);
        CHECK(finite_control(p, d).ok);
        AmbientSemantics sem(d);  // the COtt semantics
        auto g = process_lts(p, d);
        CHECK(g.complete);
        const std::size_t stuck = stuck_states(g.lts);
        if (atomic_take) CHECK(stuck == 0);
        else CHECK(stuck == 1);  // everyone holds the left fork
        // HML: from the start, philosopher 0 can always eventually eat (atomic version)
        if (atomic_take) {
            auto eat0 = actions_with(g.lts, "@eat0");
            CHECK(!eat0.empty());
            auto reach = mdf::holds(g.lts, std::vector<System>{pos(0, hml_formula::LDIAM(eat0, hml_formula{}))});
            CHECK(reach.contains(0));
            // and from every reachable state (AG EF eat0)
            auto ag = mdf::holds(g.lts, std::vector<System>{pos(0, hml_formula::LDIAM(eat0, hml_formula{})),
                                                            inv(1, hml_formula::REC(0))});
            CHECK(ag.contains(0));
        }
    }
}

static void test_finite_control() {
    Defs d;
    d["K"] = pre(recv("a"), par({ambient("n", nil()), constant("K")}));
    CHECK(!finite_control(constant("K"), d).ok);  // recursion under |
    d["K"] = pre(recv("a"), ambient("n", constant("K")));
    CHECK(!finite_control(constant("K"), d).ok);  // nesting grows: n is never opened
    d["K"] = pre(recv("a"), ambient("n", pre(recv("go"), constant("K"))));
    d["O"] = pre(open("n"), pre(send("go"), constant("O")));
    auto fc = finite_control(par({constant("K"), constant("O")}), d);
    CHECK(fc.ok);
    CHECK(fc.transient.contains("n"));
    CHECK(fc.ambient_bound == 1);
    d["U"] = constant("U");
    bool threw = false;
    try {
        normalize(constant("U"), d);
    } catch (const std::invalid_argument&) {
        threw = true;
    }
    CHECK(threw);  // unguarded recursion
}

// --------------------------------------------------------------------------- data

/// Every concrete run is simulated by the symbolic LTS (γ-related states).
static bool simulated(const P& p, const Defs& d, const RegisterTable& regs, const std::vector<Number>& inputs) {
    std::deque<std::pair<Concrete, std::vector<Symbolic>>> todo;
    todo.push_back({initial_concrete(p, d, regs), {initial_symbolic(p, d, regs)}});
    CHECK(abstracts(todo.front().second[0], todo.front().first));
    std::set<std::string> seen;
    while (!todo.empty()) {
        auto [c, ss] = todo.front();
        todo.pop_front();
        if (!seen.insert(c.key).second) continue;
        for (auto& [cs, c2] : concrete_steps(c, d, regs, inputs)) {
            std::vector<Symbolic> next;
            for (const Symbolic& s : ss)
                for (auto& [st, s2] : symbolic_steps(s, d, regs))
                    if (abstracts(s2, c2)) next.push_back(s2);
            if (next.empty()) {
                std::cerr << "not simulated: " << show(c, regs) << " --" << cs.action << "--> " << show(c2, regs) << "\n";
                return false;
            }
            todo.push_back({c2, next});
        }
    }
    return true;
}

static void test_data() {
    RegisterTable regs;
    const nat x = regs.add({"x", "top", "", std::nullopt, false});
    const nat y = regs.add({"y", "top", "", std::nullopt, false});
    // read x; read y; if x == y then @eq else @neq
    P p = seq({input(x), input(y)},
              sum({pre(guard(mdf::AVal(Var(x), mdf::Rop::Eq, Var(y))), pre(event("eq"), nil())),
                   pre(guard(mdf::Not(mdf::AVal(Var(x), mdf::Rop::Eq, Var(y)))), pre(event("neq"), nil()))}));
    auto g = symbolic_lts(p, {}, regs);
    CHECK(g.complete);
    // read x (fresh), read y (= x, or fresh); the = branch decides the test
    CHECK(has_action(g.lts, "read y=x"));
    CHECK(has_action(g.lts, "read y•"));
    // the branching of the if is two transitions from one configuration
    std::size_t branching = 0;
    for (std::size_t q = 0; q < g.states.size(); ++q) {
        std::size_t guards = 0;
        for (const Rel& r : g.lts.R)
            if (r.src == q && r.label.find("[") != std::string::npos) ++guards;
        if (guards == 2) ++branching;
    }
    CHECK(branching == 1);  // only after y•: after y=x the test is decided
    // concrete runs
    auto c1 = concrete_lts(p, {}, regs, {Number(1), Number(1)});
    CHECK(has_action(c1.lts, "@eq") && !has_action(c1.lts, "@neq"));
    auto c2 = concrete_lts(p, {}, regs, {Number(1), Number(2)});
    CHECK(has_action(c2.lts, "@neq") && !has_action(c2.lts, "@eq"));
    CHECK(simulated(p, {}, regs, {Number(1), Number(1)}));
    CHECK(simulated(p, {}, regs, {Number(1), Number(2)}));
    // FRA modes: a globally fresh input refuses a value already seen
    P q = seq({input(x, InputMode::global_fresh), input(y, InputMode::global_fresh)}, pre(event("ok"), nil()));
    CHECK(!has_action(concrete_lts(q, {}, regs, {Number(3), Number(3)}).lts, "@ok"));
    CHECK(has_action(concrete_lts(q, {}, regs, {Number(3), Number(4)}).lts, "@ok"));
    P l = seq({input(x), input(y, InputMode::local_fresh)}, pre(event("ok"), nil()));
    CHECK(!has_action(concrete_lts(l, {}, regs, {Number(3), Number(3)}).lts, "@ok"));
    // assignments copy classes: x:=y makes the test x==y decided
    P a = seq({input(y), amb::assign(x, Var(y))},
              sum({pre(guard(mdf::AVal(Var(x), mdf::Rop::Eq, Var(y))), pre(event("eq"), nil())),
                   pre(guard(mdf::AVal(Var(x), mdf::Rop::Ne, Var(y))), pre(event("neq"), nil()))}));
    auto ga = symbolic_lts(a, {}, regs);
    CHECK(has_action(ga.lts, "@eq") && !has_action(ga.lts, "@neq"));
    CHECK(simulated(a, {}, regs, {Number(5)}));
    // a loop over an unbounded counter: infinitely many concrete states, finitely many symbolic ones
    Defs d;
    d["L"] = sum({pre(guard(mdf::AVal(Var(x), mdf::Rop::Lt, Var(y))), pre(amb::assign(x, Var(x) + mdf::Int(1)), constant("L"))),
                  pre(guard(mdf::AVal(Var(x), mdf::Rop::Ge, Var(y))), pre(event("done"), nil()))});
    P loop = seq({input(y), amb::assign(x, mdf::Int(0))}, constant("L"));
    auto gl = symbolic_lts(loop, d, regs);
    CHECK(gl.complete && gl.states.size() < 10);
    CHECK(simulated(loop, d, regs, {Number(4)}));
    auto cl = concrete_lts(loop, d, regs, {Number(4)});
    CHECK(cl.complete && cl.states.size() > gl.states.size());
}

// --------------------------------------------------------------------------- architecture

using namespace amb::arch;
using mdf::absint::Interval;
using mdf::Rational;

static std::set<std::string> final_values(const Compiled& c, nat var, const std::vector<Number>& inputs) {
    auto g = concrete_lts(c.system, c.defs, c.regs, inputs, 200000);
    CHECK(g.complete);
    std::set<std::string> out;
    std::set<size_t> has_succ;
    for (const Rel& r : g.lts.R) has_succ.insert(r.src);
    for (size_t q = 0; q < g.states.size(); ++q)
        if (!has_succ.contains(q)) {
            auto it = g.states[q]->store.find(var);
            out.insert(it == g.states[q]->store.end() ? "unset" : it->second.to_string());
        }
    return out;
}

static void test_races() {
    Architecture a;
    a.location("A");
    const nat counter = a.variable("A", "counter", Number(0), Interval::at_least(Rational(0)));
    for (const std::string c : {"C1", "C2"}) {
        a.component(c, "A");
        const nat t = a.local(c, "t");
        // t := counter; counter := t + 1   (a read-modify-write in two statements)
        a.define(c, Function{"inc", {}, seq({arch::assign(t, Var(counter)), arch::assign(counter, Var(t) + mdf::Int(1))}), std::nullopt, {}});
    }
    a.client("k1", "C1", "inc");
    a.client("k2", "C2", "inc");
    const auto races = a.races();
    CHECK(races.size() == 1);
    CHECK(races[0].var == counter && races[0].write_write);
    // a third component in another location cannot race on A's variables (and cannot use them)
    a.location("B");
    a.component("C3", "B");
    bool threw = false;
    try {
        a.define("C3", Function{"bad", {}, arch::assign(counter, mdf::Int(0)), std::nullopt, {}});
        a.validate();
    } catch (const std::invalid_argument&) {
        threw = true;
    }
    CHECK(threw);
    Architecture ok;  // (rebuild without the bad function)
    ok.location("A");
    const nat cnt = ok.variable("A", "counter", Number(0), Interval::at_least(Rational(0)));
    for (const std::string c : {"C1", "C2"}) {
        ok.component(c, "A");
        const nat t = ok.local(c, "t");
        ok.define(c, Function{"inc", {}, seq({arch::assign(t, Var(cnt)), arch::assign(cnt, Var(t) + mdf::Int(1))}), std::nullopt, {}});
    }
    ok.client("k1", "C1", "inc");
    ok.client("k2", "C2", "inc");

    // verification: the invariant counter ≥ 0 holds under interference
    for (const auto& r : ok.verify()) CHECK(r.verified);

    // no synchronisation: the lost update is reachable
    auto unsync = ok.compile({SyncPolicy::none});
    CHECK(unsync.control.ok);
    CHECK(final_values(unsync, cnt, {}) == (std::set<std::string>{"1", "2"}));
    // automatic mutual exclusion: always 2
    auto sync = ok.compile({SyncPolicy::automatic});
    CHECK(sync.control.ok);
    CHECK(final_values(sync, cnt, {}) == (std::set<std::string>{"2"}));
    CHECK(sync.defs.contains("Lock:A.counter"));
    // the symbolic LTS is finite and has no deadlock other than the final state
    auto g = symbolic_lts(sync.system, sync.defs, sync.regs);
    CHECK(g.complete);
    CHECK(has_action(g.lts, "@k1.done") && has_action(g.lts, "@k2.done"));
    // the clients reach the RPC over ambients: messengers move in and out
    CHECK(has_action(g.lts, " in A"));
    CHECK(has_action(g.lts, " out A"));
    // HML: both clients are eventually served, along every path (AF)
    auto done1 = actions_with(g.lts, "@k1.done");
    auto af = mdf::holds(g.lts, std::vector<System>{even(0, hml_formula::LDIAM(done1, hml_formula{}))});
    CHECK(af.contains(0));

    // a programmer-declared atomic block works with SyncPolicy::none too
    Architecture user;
    user.location("A");
    const nat c2 = user.variable("A", "counter", Number(0));
    for (const std::string c : {"C1", "C2"}) {
        user.component(c, "A");
        const nat t = user.local(c, "t");
        user.define(c, Function{"inc", {}, atomic(seq({arch::assign(t, Var(c2)), arch::assign(c2, Var(t) + mdf::Int(1))})), std::nullopt, {}});
    }
    user.client("k1", "C1", "inc");
    user.client("k2", "C2", "inc");
    CHECK(final_values(user.compile({SyncPolicy::none}), c2, {}) == (std::set<std::string>{"2"}));
}

static void test_rpc_contracts() {
    for (bool front_contract : {false, true}) {
        Architecture a;
        a.location("Front");
        a.location("Back");
        a.component("Geometry", "Back");
        a.component("Api", "Front");
        const nat r = a.local("Geometry", "r");
        Api geo;
        geo.input(r, Interval::at_least(Rational(0))).returns(Interval::at_least(Rational(0)));
        a.define("Geometry", Function{"square", {r}, skip(), Var(r) * Var(r), geo});
        const nat x = a.local("Api", "x");
        const nat s = a.local("Api", "s");
        Api api;
        if (front_contract) api.input(x, Interval::closed(Rational(0), Rational(100)));
        api.returns(Interval::at_least(Rational(0)));
        a.define("Api", Function{"area", {x}, call(s, "Geometry", "square", {Var(x)}), Var(s), api});
        const Client& k = a.client("user", "Api", "area");
        const nat res = *k.result;
        CHECK(a.races().empty());

        auto reports = a.verify();
        CHECK(reports.size() == 2);
        for (const auto& rep : reports) {
            if (rep.function == "Geometry.square") CHECK(rep.verified);
            if (rep.function == "Api.area") CHECK(rep.verified == front_contract);  // the argument of square
        }

        auto c = a.compile();
        CHECK(c.control.ok);
        // a good input: the RPC goes Front → Back → Front
        auto g = concrete_lts(c.system, c.defs, c.regs, {Number(3)});
        CHECK(g.complete);
        CHECK(has_action(g.lts, "@user.done"));
        CHECK(has_action(g.lts, "rq#") && has_action(g.lts, "open rq#") && has_action(g.lts, "open rt#"));
        CHECK(final_values(c, res, {Number(3)}) == (std::set<std::string>{"9"}));
        // a bad input: the computation aborts before leaving the contract
        auto bad = concrete_lts(c.system, c.defs, c.regs, {Number(-2)});
        CHECK(has_action(bad.lts, "@abort:"));
        CHECK(!has_action(bad.lts, "@user.done"));
        if (front_contract) CHECK(has_action(bad.lts, "@abort:client_user"));  // refused at the client
        else CHECK(has_action(bad.lts, "@abort:Api.area"));                    // refused at the call to square
        // the symbolic LTS is finite whatever the input domain
        auto sg = symbolic_lts(c.system, c.defs, c.regs);
        CHECK(sg.complete);
        CHECK(simulated(c.system, c.defs, c.regs, {Number(3)}));
        CHECK(simulated(c.system, c.defs, c.regs, {Number(-2)}));
    }
}

static void test_while_bodies() {
    // a pure While body (mdf::Stm), an intra-component call (inlined), a loop
    Architecture a;
    a.location("L");
    a.component("M", "L");
    const nat n = a.local("M", "n"), i = a.local("M", "i"), acc = a.local("M", "acc");
    const nat v = a.local("M", "v");
    a.define("M", Function{"twice", {v}, skip(), Var(v) + Var(v), {}});
    // acc := 0; i := 0; while i < n do (acc := acc + i; i := i + 1)
    const mdf::Stm w = mdf::assign(acc, mdf::Int(0)) >> mdf::assign(i, mdf::Int(0)) >>
                       mdf::While(mdf::lt(Var(i), Var(n)), mdf::assign(acc, Var(acc) + Var(i)) >> mdf::assign(i, Var(i) + mdf::Int(1)));
    const nat t = a.local("M", "t");
    Api api;
    api.input(n, Interval::closed(Rational(0), Rational(10))).bound(acc, Interval::at_least(Rational(0)));
    a.define("M", Function{"sum", {n}, seq({from_while(w), call(t, "M", "twice", {Var(acc)})}), Var(t), api});
    const Client& k = a.client("c", "M", "sum");
    const nat res = *k.result;
    for (const auto& rep : a.verify())
        if (rep.function == "M.sum") CHECK(rep.verified);
    auto c = a.compile();
    CHECK(c.control.ok);
    CHECK(final_values(c, res, {Number(4)}) == (std::set<std::string>{"12"}));  // 2·(0+1+2+3)
    auto sg = symbolic_lts(c.system, c.defs, c.regs);
    CHECK(sg.complete);
    // recursion is rejected
    Architecture rec;
    rec.location("L");
    rec.component("R", "L");
    rec.define("R", Function{"f", {}, call("R", "g", {}), std::nullopt, {}});
    rec.define("R", Function{"g", {}, call("R", "f", {}), std::nullopt, {}});
    bool threw = false;
    try {
        rec.validate();
    } catch (const std::invalid_argument& e) {
        threw = std::string(e.what()).find("recursive") != std::string::npos;
    }
    CHECK(threw);
}

/// Verification follows the synchronisation policy: inside the atomic regions
/// of SyncPolicy::automatic there is no interference, so more is proven, and
/// what is proven is not monitored at run time.
static void test_verify_with_policy() {
    Architecture a;
    a.location("Bank");
    const nat bal = a.variable("Bank", "balance", Number(100), Interval::at_least(Rational(0)));
    a.component("T", "Bank");
    const nat amt = a.local("T", "amount");
    Api api;
    api.input(amt, Interval::closed(Rational(0), Rational(10)));
    a.define("T", Function{"deposit", {amt}, arch::assign(bal, Var(bal) + Var(amt)), Var(bal), api});
    a.component("F", "Bank");
    const nat b = a.local("F", "b");
    a.define("F", Function{"fee", {},
                           ite(mdf::ge(Var(bal), mdf::Int(11)),
                               seq({arch::assign(b, Var(bal)), arch::assign(bal, Var(b) - mdf::Int(10))}), skip()),
                           std::nullopt, {}});
    a.client("t", "T", "deposit");
    a.client("f", "F", "fee");
    auto fee = [](const std::vector<FunctionReport>& rs) {
        for (const auto& r : rs)
            if (r.function == "F.fee") return r.verified;
        return false;
    };
    CHECK(!fee(a.verify({}, SyncPolicy::none)));        // the test may be invalidated by T.deposit
    CHECK(fee(a.verify({}, SyncPolicy::automatic)));    // not inside the atomic region
    auto monitored = [](const Compiled& c) {
        for (const auto& [k, d] : c.defs)
            if (show(d).find("@abort:F.fee") != std::string::npos) return true;
        return false;
    };
    const Compiled none = a.compile({SyncPolicy::none});
    const Compiled sync = a.compile({SyncPolicy::automatic});
    CHECK(monitored(none));
    CHECK(!monitored(sync));
    CHECK(!monitored(a.compile({SyncPolicy::automatic, Monitoring::never})));
    // the result reads the racy balance: computed inside the region (a private temporary)
    CHECK(sync.regs.find("T.deposit.result").has_value());
    CHECK(final_values(sync, bal, {Number(5)}) == (std::set<std::string>{"95"}));
    CHECK(final_values(none, bal, {Number(5)}) == (std::set<std::string>{"90", "95"}));  // the deposit can be lost
}

/// Components serve one invocation at a time: C1.f calls C2.g while C2.h
/// calls C1.k -- with both invoked at once, each waits for the other.  The
/// deployment is refused with the trace; with one client, there is no deadlock.
static void test_deadlock() {
    for (int clients = 1; clients <= 2; ++clients) {
        Architecture a;
        a.location("L1");
        a.location("L2");
        a.component("C1", "L1");
        a.component("C2", "L2");
        const nat x1 = a.local("C1", "x"), x2 = a.local("C2", "x");
        a.define("C1", Function{"k", {}, skip(), mdf::Int(1), {}});
        a.define("C2", Function{"g", {}, skip(), mdf::Int(2), {}});
        a.define("C1", Function{"f", {}, call(x1, "C2", "g", {}), Var(x1), {}});
        a.define("C2", Function{"h", {}, call(x2, "C1", "k", {}), Var(x2), {}});
        a.client("p", "C1", "f");
        if (clients == 2) a.client("q", "C2", "h");
        bool refused = false;
        std::string what;
        try {
            const auto c = a.compile();
            CHECK(c.deadlock.complete && c.deadlock.deadlocks.empty());
        } catch (const std::runtime_error& e) {
            refused = true;
            what = e.what();
        }
        CHECK(refused == (clients == 2));
        CHECK(static_deadlocks(a).cycles.size() == (clients == 2 ? 1u : 0u));
        if (clients == 2) {
            CHECK(what.find("deadlock detected") != std::string::npos);
            CHECK(what.find("waiting: p q") != std::string::npos);
            // the report, without refusing the deployment
            const auto c = a.compile({SyncPolicy::automatic, Monitoring::unproven, {}, false});
            const auto r = check_deadlocks(c);
            CHECK(!r.deadlocks.empty() && !r.deadlocks.front().trace.empty());
            CHECK(!check_deadlocks(c, std::vector<Number>{}).deadlocks.empty());  // a concrete run finds it too
        }
    }
}

/// A chain of calls re-entering a busy component: refused without exploring.
static void test_reentry() {
    Architecture a;
    a.location("L1");
    a.location("L2");
    a.component("C1", "L1");
    a.component("C2", "L2");
    const nat x1 = a.local("C1", "x"), x2 = a.local("C2", "x");
    a.define("C1", Function{"k", {}, skip(), mdf::Int(1), {}});
    a.define("C2", Function{"g", {}, call(x2, "C1", "k", {}), Var(x2), {}});  // C2.g calls back into C1
    a.define("C1", Function{"f", {}, call(x1, "C2", "g", {}), Var(x1), {}});  // while C1 is busy with f
    a.client("p", "C1", "f");
    CHECK(!static_deadlocks(a).definite.empty());
    bool refused = false;
    try {
        a.compile();
    } catch (const std::runtime_error& e) {
        refused = std::string(e.what()).find("re-enters the busy component C1") != std::string::npos;
    }
    CHECK(refused);
}

/// An abort ends the whole computation: no one is left waiting on its lock.
static void test_abort_ends_computation() {
    Architecture a;
    a.location("A");
    const nat cnt = a.variable("A", "counter", Number(0), Interval::closed(Rational(0), Rational(1)));
    for (const std::string c : {"C1", "C2"}) {
        a.component(c, "A");
        const nat t = a.local(c, "t");
        // the invariant counter ∈ [0, 1] fails on the second increment, inside the atomic region
        a.define(c, Function{"inc", {}, seq({arch::assign(t, Var(cnt)), arch::assign(cnt, Var(t) + mdf::Int(1))}), std::nullopt, {}});
    }
    a.client("k1", "C1", "inc");
    a.client("k2", "C2", "inc");
    const auto c = a.compile();  // no circular wait: deadlock-free by construction
    CHECK(c.deadlock.by_construction);
    const auto r = check_deadlocks(c);  // exploring: the abort ends everything, nobody waits on its lock
    CHECK(r.complete && r.deadlocks.empty() && r.aborted > 0);
    auto g = concrete_lts(c.system, c.defs, c.regs, {});
    CHECK(has_action(g.lts, "@abort:"));
    CHECK(check_deadlocks(c, std::vector<Number>{}).deadlocks.empty());
}

/// Each client brings its own input word: the LTS holds all the interleavings
/// of the clients' runs, each with its own data.
static void test_inputs_per_client() {
    Architecture a;
    a.location("L");
    a.component("Echo", "L");
    const nat v = a.local("Echo", "v");
    a.define("Echo", Function{"echo", {v}, skip(), Var(v) * mdf::Int(10), {}});
    const nat r1 = *a.client("u1", "Echo", "echo").result;
    const nat r2 = *a.client("u2", "Echo", "echo").result;
    const auto c = a.compile();
    auto outcomes = [&](const Inputs& in) {
        auto g = concrete_lts(c.system, c.defs, c.regs, in);
        CHECK(g.complete);
        std::set<std::string> out;
        std::set<size_t> has;
        for (const auto& t : g.lts.R) has.insert(t.src);
        for (size_t q = 0; q < g.states.size(); ++q)
            if (!has.contains(q)) out.insert(g.states[q]->store.at(r1).to_string() + "," + g.states[q]->store.at(r2).to_string());
        return out;
    };
    Inputs own;
    own.by_ambient[client_ambient("u1")] = {Number(1)};
    own.by_ambient[client_ambient("u2")] = {Number(2)};
    CHECK(outcomes(own) == (std::set<std::string>{"10,20"}));          // whatever the interleaving
    CHECK(outcomes({Number(1), Number(2)}) == (std::set<std::string>{"10,20", "20,10"}));  // a shared word: whoever reads first
    CHECK(check_deadlocks(c, own).deadlocks.empty());
}

/// The steps of a single client's run: the length of its paths (all of them,
/// whatever the interleaving of internal steps) to a final configuration.
static std::pair<std::size_t, std::size_t> measured_steps(const Compiled& c, const Inputs& in) {
    auto g = concrete_lts(c.system, c.defs, c.regs, in);
    CHECK(g.complete);
    std::vector<std::vector<std::size_t>> succ(g.states.size());
    for (const auto& r : g.lts.R) succ[r.src].push_back(r.dst);
    // longest and shortest path lengths from 0 to a sink (the LTS of one client is acyclic)
    std::vector<long> lo(g.states.size(), -1), hi(g.states.size(), -1);
    std::function<void(std::size_t)> go = [&](std::size_t q) {
        if (hi[q] >= 0) return;
        if (succ[q].empty()) { lo[q] = hi[q] = 0; return; }
        long a = 1L << 40, b = 0;
        for (auto t : succ[q]) { go(t); a = std::min(a, lo[t] + 1); b = std::max(b, hi[t] + 1); }
        lo[q] = a; hi[q] = b;
    };
    go(0);
    return {static_cast<std::size_t>(lo[0]), static_cast<std::size_t>(hi[0])};
}

static double predicted(const Compiled& c, const std::string& client, const Architecture& a, const std::vector<Number>& in) {
    std::map<std::string, double> env;
    for (const auto& cl : a.clients())
        if (cl.name == client)
            for (std::size_t i = 0; i < cl.args.size(); ++i) env[c.regs[cl.args[i]].name] = in[i].to_double();
    return amb::cost::eval(c.client_costs.at(client).formula, env);
}

/// The certified costs bound the measured steps, exactly when the worst branch is taken.
static void test_costs() {
    // a remote call with a loop: sum(n) = 0 + 1 + … + (n-1), n ∈ [0, 10]
    {
        Architecture a;
        a.location("Front");
        a.location("Back");
        a.component("Calc", "Back");
        const nat n = a.local("Calc", "n"), i = a.local("Calc", "i"), acc = a.local("Calc", "acc");
        Api api;
        api.input(n, Interval::closed(Rational(0), Rational(10)));
        a.define("Calc", Function{"sum", {n},
            seq({arch::assign(i, mdf::Int(0)), arch::assign(acc, mdf::Int(0)),
                 loop(mdf::lt(Var(i), Var(n)), seq({arch::assign(acc, Var(acc) + Var(i)), arch::assign(i, Var(i) + mdf::Int(1))}))}),
            Var(acc), api});
        a.client("u", "Calc", "sum");
        const auto c = a.compile();
        const auto& fc = c.costs.at("Calc.sum");
        CHECK(fc.big_o == "O(Calc.n)");
        CHECK(fc.worst == 2 + 3 * 10 + 1);  // two assignments, 10 × (test + 2 assignments), the last test
        for (int v : {0, 1, 4, 10}) {
            const auto [lo, hi] = measured_steps(c, {Number(v)});
            CHECK(lo == hi);
            CHECK(static_cast<double>(hi) == predicted(c, "u", a, {Number(v)}));  // exact: no branch
        }
        CHECK(c.client_costs.at("u").worst == predicted(c, "u", a, {Number(10)}));
    }
    // branches, calls in the same location and inlined, an atomic region, a monitored bound
    {
        Architecture a;
        a.location("L");
        const nat total = a.variable("L", "total", Number(0), Interval::at_least(Rational(0)));
        a.component("A", "L");
        a.component("B", "L");
        const nat x = a.local("A", "x"), y = a.local("A", "y"), h = a.local("A", "h"), t = a.local("A", "t");
        const nat p = a.local("B", "p"), q = a.local("B", "q");
        a.define("A", Function{"half", {h}, skip(), Var(h) * mdf::Int(2), {}});
        a.define("B", Function{"bump", {p},
            seq({arch::assign(q, Var(total)), arch::assign(total, Var(q) + Var(p))}), Var(total), {}});
        Api api;
        api.input(x, Interval::closed(Rational(0), Rational(5)));
        a.define("A", Function{"f", {x},
            seq({ite(mdf::gt(Var(x), mdf::Int(2)),
                     seq({call(y, "A", "half", {Var(x)}), call(t, "B", "bump", {Var(y)})}),   // worst branch
                     arch::assign(y, mdf::Int(0))),
                 arch::assign(total, Var(total) + mdf::Int(1))}),
            Var(y), api});
        a.client("u", "A", "f");
        const auto c = a.compile();
        CHECK(c.costs.at("A.f").big_o == "O(1)");
        for (int v : {0, 3, 5}) {
            const auto [lo, hi] = measured_steps(c, {Number(v)});
            CHECK(lo == hi);
            const double bound = predicted(c, "u", a, {Number(v)});
            CHECK(static_cast<double>(hi) <= bound);
            if (v > 2) CHECK(static_cast<double>(hi) == bound);  // the worst branch: exact
        }
    }
    // a loop without a counter: no certified bound
    {
        Architecture a;
        a.location("L");
        a.component("W", "L");
        const nat z = a.local("W", "z");
        a.define("W", Function{"spin", {z}, loop(mdf::gt(Var(z) * Var(z), mdf::Int(1)), arch::assign(z, Var(z) / mdf::Int(2))), Var(z), {}});
        a.client("u", "W", "spin");
        const auto c = a.compile();
        CHECK(c.costs.at("W.spin").big_o == "unbounded");
        CHECK(!c.costs.at("W.spin").notes.empty());
    }
}

int main() {
    test_sync();
    test_costs();
    test_inputs_per_client();
    test_deadlock();
    test_reentry();
    test_abort_ends_computation();
    test_verify_with_policy();
    test_mobility();
    test_restriction();
    test_strong_prefix();
    test_philosophers();
    test_finite_control();
    test_data();
    test_races();
    test_rpc_contracts();
    test_while_bodies();
    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "ambient tests passed\n";
    return 0;
}
