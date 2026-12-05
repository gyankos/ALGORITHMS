// formallogic -- tests of Christine in the orchestration language (spec/christine.hpp):
//  * extraction: the reference semantics of the extracted program computes what Christine's
//    normalize computes (Peano numbers, booleans, lists);
//  * the block machine (COtt) computes the same, and its steps never exceed the certified bound;
//  * the While code, in a specification, gives the same answers (orchestrate's runs);
//  * a theorem returns 1; calls are refused where they cannot be compiled.
// GNU GPL v3 or later (see COPYING).
#include <algorithm>
#include <limits>
#include <bit>
#include <cmath>
#include <fstream>
#include <iostream>
#include <sstream>

#include "christine/christine.hpp"
#include "spec/christine.hpp"
#include "spec/christine_rt.hpp"
#include "spec/spec.hpp"

using namespace spec;
using mdf::BigInt;

namespace {

int failures = 0;
void check(bool ok, const std::string& what) {
    if (!ok) {
        std::cerr << "FAIL: " << what << "\n";
        ++failures;
    }
}

christine::Compiled module(const std::string& src) {
    std::string out;
    christine::Compiled c = christine::compile_module(src, out);
    check(c.ok, "the module checks: " + c.error);
    return c;
}

/// Christine's own value of f a1 … an (numerals), as a number (nat) or a constructor name
std::string christine_value(const christine::Env& env, const std::string& f, const std::vector<long long>& args) {
    std::string src = f;
    for (auto a : args) src += " " + std::to_string(a);
    auto lexed = christine::lex(src);
    auto p = christine::parse_expression(christine::layout(std::get<std::vector<christine::Token>>(lexed)));
    const auto v = christine::normalize(env, christine::desugar_expression(p.expr, env));
    // Succ^n Zero -> n
    long long n = 0;
    christine::T t = v;
    while (t && t->k == christine::Node::K::Constr && t->index == 2 && t->args.size() == 1) {
        ++n;
        t = t->args[0];
    }
    if (t && t->k == christine::Node::K::Constr && t->index == 1 && t->args.empty() && (t->ind->name.ends_with("nat") || t->ind->name.ends_with("Nat")))
        return std::to_string(n);
    if (v && v->k == christine::Node::K::Constr && v->args.empty()) {
        for (const auto& c : v->ind->constrs)
            if (c.index == v->index) return c.name;
    }
    return christine::to_string(v);
}

struct Run {
    BigInt value;
    std::size_t steps = 0;
    double bound = 0;
};

Run run(const christine::Env& env, const std::string& f, const std::vector<long long>& args, std::string* shown = nullptr) {
    chr::Program p = chr::extract(env, f, args.size());
    chr::Machine m = chr::compile(p);
    chr::Certificate c = chr::certify(p, m);
    std::vector<BigInt> as;
    std::map<std::string, double> at;
    for (std::size_t i = 0; i < args.size(); ++i) {
        as.emplace_back(args[i]);
        at["@" + std::to_string(i)] = static_cast<double>(args[i]);
    }
    const BigInt ref = chr::evaluate(p, as);
    chr::BlockMachine bm(m);
    auto [v, steps] = bm.run(as);
    check(v == ref, f + ": the machine computes what the reference semantics computes");
    // the services' runtime (machine words, shared data), with the prelude's operations as the
    // machine's and as the program defines them: the same value, in no more steps than the blocks
    {
        const mdf::Number want = chr::value_of(p, p.result_ind, ref);
        for (bool natives : {true, false}) {
            chr::rt::Runtime rtm(p, natives);
            std::vector<chr::rt::Val> vs;
            for (std::size_t i = 0; i < args.size(); ++i) vs.push_back(rtm.of_number(mdf::Number(args[i]), i < p.param_inds.size() ? p.param_inds[i] : -1));
            chr::rt::Stats st;
            const mdf::Number got = rtm.to_number(rtm.run(vs, &st), p.result_ind);
            check(got == want, f + ": the runtime computes it (" + got.to_string() + ", natives " + (natives ? "on" : "off") + ")");
            // (the machine runs the operations as machine operations too: steps compare with them on)
            if (natives) check(st.steps <= steps, f + ": the runtime's " + std::to_string(st.steps) + " steps within the machine's " + std::to_string(steps));
        }
    }
    Run r{v, steps, amb::cost::eval(c.blocks, at)};
    check(static_cast<double>(steps) <= r.bound, f + ": " + std::to_string(steps) + " steps within the certified " + std::to_string(r.bound) +
                                                     " (" + amb::cost::show(c.blocks) + ")");
    if (shown) *shown = p.to_string() + "\ncost: " + amb::cost::show(c.blocks);
    return r;
}

void test_nat() {
    auto c = module("Module N.\n"
                    "Fixpoint fact (n : nat) : nat := match n with | Zero => Succ Zero | Succ k => mult (Succ k) (fact k) end.\n"
                    "Fixpoint double (n : nat) : nat := match n with | Zero => Zero | Succ k => Succ (Succ (double k)) end.\n");
    for (const char* f : {"plus", "minus", "mult", "max", "Coq.plus"})
        for (long long a = 0; a <= 4; ++a)
            for (long long b = 0; b <= 4; ++b) {
                const Run r = run(c.env, f, {a, b});
                const std::string g = std::string(f) == "Coq.plus" ? "plus" : f;
                check(r.value.to_string() == christine_value(c.env, g, {a, b}),
                      std::string(f) + " " + std::to_string(a) + " " + std::to_string(b) + " = " + christine_value(c.env, f, {a, b}) + " (got " + r.value.to_string() + ")");
            }
    for (const char* f : {"beq_nat", "leb"})
        for (long long a = 0; a <= 4; ++a)
            for (long long b = 0; b <= 4; ++b) {
                const Run r = run(c.env, f, {a, b});
                const std::string want = christine_value(c.env, f, {a, b});
                check(r.value.to_string() == (want == "true" ? "1" : "0"), std::string(f) + " " + std::to_string(a) + " " + std::to_string(b));
            }
    for (long long a = 0; a <= 6; ++a) {
        check(run(c.env, "evenb", {a}).value.to_string() == (a % 2 == 0 ? "1" : "0"), "evenb " + std::to_string(a));
        check(run(c.env, "double", {a}).value.to_string() == std::to_string(2 * a), "double " + std::to_string(a));
    }
    long long f = 1;
    for (long long a = 0; a <= 5; ++a) {
        if (a > 0) f *= a;
        check(run(c.env, "fact", {a}).value.to_string() == std::to_string(f), "fact " + std::to_string(a));
    }
}

/// Lists and trees: the general encoding (pairs), recursion on lists, accumulators, two recursive calls
void test_structures() {
    auto c = module("Module S.\n"
                    "Fixpoint upto (n : nat) : list nat := match n with | Zero => nil nat | Succ k => cons nat k (upto k) end.\n"
                    "Fixpoint total (l : list nat) : nat := match l with | nil => Zero | cons x xs => plus x (total xs) end.\n"
                    "Fixpoint len (l : list nat) : nat := match l with | nil => Zero | cons x xs => Succ (len xs) end.\n"
                    "Fixpoint rev_acc (l : list nat) (acc : list nat) : list nat := match l with | nil => acc | cons x xs => rev_acc xs (cons nat x acc) end.\n"
                    "Definition sum_upto (n : nat) : nat := total (upto n).\n"
                    "Definition len_rev (n : nat) : nat := len (rev_acc (upto n) (nil nat)).\n"
                    "Definition first_of_rev (n : nat) : nat := match rev_acc (upto n) (nil nat) with | nil => 100 | cons x xs => x end.\n"
                    "Inductive tree : Set := | leaf : tree | node : tree -> nat -> tree -> tree.\n"
                    "Fixpoint full (n : nat) : tree := match n with | Zero => leaf | Succ k => node (full k) n (full k) end.\n"
                    "Fixpoint tsum (t : tree) : nat := match t with | leaf => Zero | node l v r => plus v (plus (tsum l) (tsum r)) end.\n"
                    "Fixpoint size (t : tree) : nat := match t with | leaf => Zero | node l v r => Succ (plus (size l) (size r)) end.\n"
                    "Definition tree_size (n : nat) : nat := size (full n).\n"
                    "Definition tree_sum (n : nat) : nat := tsum (full n).\n"
                    "Fixpoint fill (n : nat) (t : tree) : tree := match n with | Zero => t | Succ k => fill k (node t n leaf) end.\n"
                    "Definition comb_size (n : nat) : nat := size (fill n leaf).\n"
                    "Definition comb_sum (n : nat) : nat := tsum (fill n leaf).\n");
    for (long long n = 0; n <= 6; ++n) {
        check(run(c.env, "sum_upto", {n}).value.to_string() == std::to_string(n * (n - 1) / 2), "sum_upto " + std::to_string(n));
        check(run(c.env, "len_rev", {n}).value.to_string() == std::to_string(n), "len_rev " + std::to_string(n));
        check(run(c.env, "first_of_rev", {n}).value.to_string() == (n == 0 ? "100" : "0"), "first_of_rev " + std::to_string(n));
        check(run(c.env, "tree_size", {n}).value.to_string() == std::to_string((1LL << n) - 1), "tree_size " + std::to_string(n));
        // Σ over levels: the level of depth d (from the root, n … 1) has 2^(n-d) nodes labelled d
        long long want = 0;
        for (long long d = 1; d <= n; ++d) want += d * (1LL << (n - d));
        check(run(c.env, "tree_sum", {n}).value.to_string() == std::to_string(want), "tree_sum " + std::to_string(n));
    }
    // the values agree with Christine's own evaluation
    for (long long n = 0; n <= 4; ++n) {
        check(run(c.env, "sum_upto", {n}).value.to_string() == christine_value(c.env, "sum_upto", {n}), "sum_upto as Christine computes it");
        check(run(c.env, "tree_size", {n}).value.to_string() == christine_value(c.env, "tree_size", {n}), "tree_size as Christine computes it");
    }
    // a value of a list type itself: its code, decoded
    chr::Program p = chr::extract(c.env, "upto", 1);
    const BigInt v = chr::evaluate(p, {BigInt(3)});
    int list = -1;
    for (std::size_t i = 0; i < p.inds.size(); ++i)
        if (p.inds[i].name.ends_with("list")) list = static_cast<int>(i);
    check(list >= 0 && chr::show_value(p, list, v).rfind("(cons 2 ", 0) == 0, "upto 3 = cons 2 … (" + chr::show_value(p, list, v) + ")");
    // trees: two recursive calls on disjoint parts, the left one first in a pair (its length
    // prefix, α·log₂): bounded by the Master theorem's first case
    // (full n builds 2^n nodes by two calls on the same part: no polynomial bound, rightly)
    for (const char* f : {"size", "tsum", "comb_size", "comb_sum"}) {
        chr::Program tp = chr::extract(c.env, f, 1);
        for (long long n = 0; n <= 6 && std::string(f).rfind("comb", 0) == 0; ++n) run(c.env, f, {n});
        const auto tc = chr::certify(tp, chr::compile(tp));
        std::string notes;
        for (const auto& n : tc.notes) notes += " / " + n;
        check(amb::cost::finite(tc.blocks), std::string(f) + " has a certified bound: " + amb::cost::show(tc.blocks) + notes);
    }
    // the inequality it rests on: S ≤ A + B·log₂(S + 1)  ⇒  S ≤ 2A + 4B·bitlen(4B + 2) + 2
    for (double A : {0.0, 1.0, 3.0, 10.0, 1000.0, 1e6})
        for (double B : {0.0, 0.5, 1.0, 3.0, 10.0, 100.0, 1e4}) {
            double S = 1e30;
            for (int i = 0; i < 5000; ++i) S = A + B * std::log2(S + 1);  // the largest fixpoint
            const double M = 2 * A + 4 * B * amb::cost::eval(amb::cost::log2(amb::cost::num(4 * B + 2)), {}) + 2;
            check(S <= M + 1e-6, "the Master-theorem bound at A = " + std::to_string(A) + ", B = " + std::to_string(B));
        }
    // the certificates are polynomial (sum_upto: quadratic, through plus)
    chr::Machine m = chr::compile(chr::extract(c.env, "sum_upto", 1));
    const auto cert = chr::certify(chr::extract(c.env, "sum_upto", 1), m);
    check(amb::cost::finite(cert.blocks), "sum_upto has a certified bound: " + amb::cost::show(cert.blocks));
}

/// Theorems return 1; what cannot be compiled is refused, with the reason
/// The certified bounds are Θ: marked tight, and bound / blocks run settles at a constant (the
/// ratio at the largest input within 1.25 of the ratio at the middle one; it does not grow)
void test_theta() {
    // (the prelude's plus and mult are machine operations, of one step: the module's own add and
    // times recurse, as plus and mult are defined, so the cases of the Master theorem show)
    auto c = module("Module Theta.\n"
                    "Fixpoint add (n : nat) (m : nat) : nat := match n with | Zero => m | Succ k => Succ (add k m) end.\n"
                    "Fixpoint times (n : nat) (m : nat) : nat := match n with | Zero => Zero | Succ k => add m (times k m) end.\n"
                    "Fixpoint double (n : nat) : nat := match n with | Zero => Zero | Succ k => Succ (Succ (double k)) end.\n"
                    "Fixpoint upto (n : nat) : list nat := match n with | Zero => nil nat | Succ k => cons nat k (upto k) end.\n"
                    "Fixpoint total (l : list nat) : nat := match l with | nil => Zero | cons x xs => add x (total xs) end.\n"
                    "Fixpoint len (l : list nat) : nat := match l with | nil => Zero | cons x xs => Succ (len xs) end.\n"
                    "Fixpoint rev_acc (l : list nat) (acc : list nat) : list nat := match l with | nil => acc | cons x xs => rev_acc xs (cons nat x acc) end.\n"
                    "Definition sum_upto (n : nat) : nat := total (upto n).\n"
                    "Definition len_rev (n : nat) : nat := len (rev_acc (upto n) (nil nat)).\n"
                    "Inductive tree : Type := | leaf : tree | node : tree -> nat -> tree -> tree.\n"
                    "Fixpoint full (n : nat) : tree := match n with | Zero => leaf | Succ k => node (full k) n (full k) end.\n"
                    "Fixpoint size (t : tree) : nat := match t with | leaf => Zero | node l v r => Succ (add (size l) (size r)) end.\n"
                    "Fixpoint tsum (t : tree) : nat := match t with | leaf => Zero | node l v r => add v (add (tsum l) (tsum r)) end.\n"
                    "Definition full_size (n : nat) : nat := size (full n).\n"
                    "Fixpoint fill (n : nat) (t : tree) : tree := match n with | Zero => t | Succ k => fill k (node t n leaf) end.\n"
                    "Definition comb_size (n : nat) : nat := size (fill n leaf).\n"
                    "Definition comb_sum (n : nat) : nat := tsum (fill n leaf).\n"
                    "Definition mul2 (n : nat) (m : nat) : nat := times n m.\n"
                    "Fixpoint ptotal (l : list nat) : nat := match l with | nil => Zero | cons x xs => plus x (ptotal xs) end.\n"
                    "Definition psum_upto (n : nat) : nat := ptotal (upto n).\n"
                    "Definition pmul (n : nat) (m : nat) : nat := mult n m.\n");
    struct Case {
        const char* f;
        std::size_t arity;
        int mid, top;
        const char* order;
    };
    for (const Case& k : {Case{"double", 1, 32, 128, "Θ(@0)"}, Case{"sum_upto", 1, 32, 128, "Θ(@0²)"}, Case{"len_rev", 1, 32, 128, "Θ(@0)"},
                          Case{"full", 1, 6, 11, "Θ(2^@0)"}, Case{"full_size", 1, 6, 11, "Θ(2^@0·@0)"}, Case{"comb_size", 1, 32, 128, "Θ(@0²)"},
                          Case{"comb_sum", 1, 16, 48, "Θ(@0³)"}, Case{"mul2", 2, 32, 128, "Θ(@0·@1)"},
                          // with the prelude's, machine operations: linear, constant
                          Case{"psum_upto", 1, 32, 128, "Θ(@0)"}, Case{"pmul", 2, 32, 128, "Θ(1)"}}) {
        chr::Program p;
        chr::Machine m;
        chr::Certificate cert;
        christine::with_big_stack([&] {
            p = chr::extract(c.env, k.f, k.arity);
            m = chr::compile(p);
            cert = chr::certify(p, m);
        });
        check(cert.tight, std::string(k.f) + " certified tight: " + amb::cost::show(cert.blocks));
        check(amb::cost::theta(cert.blocks) == k.order, std::string(k.f) + ": " + amb::cost::theta(cert.blocks) + ", expected " + k.order);
        chr::BlockMachine bm(m);
        auto ratio = [&](int n) {
            std::vector<BigInt> a(k.arity, BigInt(n));
            const auto [v, steps] = bm.run(a);
            std::map<std::string, double> env;
            for (std::size_t i = 0; i < k.arity; ++i) env["@" + std::to_string(i)] = n;
            const double b = amb::cost::eval(cert.blocks, env);
            check(b >= static_cast<double>(steps), std::string(k.f) + " " + std::to_string(n) + ": " + std::to_string(steps) + " blocks above the bound");
            return b / static_cast<double>(steps);
        };
        const double r1 = ratio(k.mid), r2 = ratio(k.top);
        check(r2 <= 1.25 * r1, std::string(k.f) + ": the ratio grows (" + std::to_string(r1) + " -> " + std::to_string(r2) + "): not Θ");
    }
}

void test_refusals() {
    auto c = module("Module R.\n"
                    "Theorem t : forall (n : nat), eq nat (plus n Zero) n.\nProof.\ninduction n.\n reflexivity.\n simpl. rewrite IHn. reflexivity.\nQed.\n"
                    "Definition apply (f : nat -> nat) (n : nat) : nat := f n.\n");
    check(run(c.env, "t", {5}).value == BigInt(1), "a theorem returns 1");
    auto refused = [&](const std::string& f, std::size_t arity, const std::string& why) {
        try {
            chr::extract(c.env, f, arity);
            check(false, f + " is refused");
        } catch (const std::invalid_argument& e) {
            check(std::string(e.what()).find(why) != std::string::npos, f + ": " + e.what());
        }
    };
    refused("apply", 1, "takes a function");
    refused("plus", 1, "takes 2 argument(s)");
    refused("nosuch", 0, "unknown Christine name");
}

/// In a specification: the While code compiled into the service answers what Christine computes,
/// within the certified bound
void test_specification() {
    const std::string src = R"(architecture C;
christine {
Module M.
Fixpoint upto (n : nat) : list nat := match n with | Zero => nil nat | Succ k => cons nat k (upto k) end.
Fixpoint total (l : list nat) : nat := match l with | nil => Zero | cons x xs => plus x (total xs) end.
Definition triangle (n : nat) : nat := total (upto (Succ n)).
}
location L;
service S at L {
  local r : INTEGER;
  local i : INTEGER;
  function f(n : INTEGER, m : INTEGER) -> INTEGER
    requires n in [0, 6] exact;
    requires m in [0, 6] exact;
  {
    r := M.triangle(n) + Coq.mult(n, m);
    i := 0;
    while (Coq.leb(i, 2) == 1) { i := i + 1; }
    if (beq_nat(n, m) == 1) { r := r + 1000; }
    return r + i;
  }
}
intent u1 : S.f(4, 3);
property done : eventually <event "u1.done"> tt;
)";
    const Specification s = parse(src);
    const Report r = run(s);
    check(r.errors.empty(), "no errors" + (r.errors.empty() ? std::string() : ": " + r.errors[0]));
    check(r.christine.size() == 4, "four private functions (" + std::to_string(r.christine.size()) + ")");
    for (const auto& pf : r.christine) {
        check(pf.service == "S" && pf.called_from == std::vector<std::string>{"S.f"}, pf.name + ": private to S, from S.f");
        check(pf.cost.find("∞") == std::string::npos, pf.name + ": certified " + pf.cost);
        check(pf.code.rfind("private function", 0) == 0, pf.name + ": its While code");
    }
    // triangle 4 = 10, 4·3 = 12, the leb loop: i = 3  -> 25 (and S.f(3, 3) = 6 + 9 + 1000 + 3: the
    // same code, beq_nat true, in the second run)
    std::map<std::string, std::string> answers;
    for (const auto& ic : r.intents) answers[ic.intent] = ic.outputs.empty() ? "" : ic.outputs[0];
    check(answers["u1"] == "25", "u1 answers 25 (" + answers["u1"] + ")");
    {
        std::string src2 = src;
        src2.replace(src2.find("S.f(4, 3)"), 9, "S.f(3, 3)");
        const Report r2 = run(parse(src2));
        check(!r2.intents.empty() && !r2.intents[0].outputs.empty() && r2.intents[0].outputs[0] == "1018", "S.f(3, 3) answers 1018");
    }
    for (const auto& ic : r.intents) {
        // (∞ here: the loop on Coq.leb's result is the user's, not a counter)
        check(static_cast<double>(ic.measured_max) <= ic.bound, ic.intent + ": measured " + std::to_string(ic.measured_max) + " within " + std::to_string(ic.bound));
    }
    // not in the API: the services expose f only, and the private registers are locals
    const Specification s2 = parse(src);
    Specification lowered = s2;
    chr::lower(lowered);
    check(lowered.services[0].functions.size() == 1, "no function added to the service's API");
    check(lowered.christine.empty(), "the modules are compiled away");
    // a call in a property is refused (only from function bodies)
    {
        const Specification bad = parse(src + "property p : always {M.triangle(1) == 1};\n");
        const Report rb = run(bad);
        check(!rb.errors.empty() || !rb.properties.back().holds, "a Christine call in a property is refused");
    }
}

/// A module injected from a .christine file: checked first; refused, nothing runs
/// The functions and clients as parametric automata: shop's checkout is 4 states, its loop a cycle,
/// its probe the function it was resolved to; no more states than code points, whatever the data
void test_parametric(const std::string& dir) {
    const Report r = run(parse_file(dir + "/shop.orch"));
    const ParametricLts* f = nullptr;
    std::size_t clients = 0;
    for (const auto& l : r.parametric) {
        if (l.name == "Till.checkout") f = &l;
        if (l.name.rfind("client ", 0) == 0) ++clients;
    }
    check(clients == 2, "two parametric clients");
    check(f != nullptr, "Till.checkout as a parametric automaton");
    if (!f) return;
    check(f->nodes == 4 && f->edges.size() == 4, "Till.checkout: 4 states, 4 transitions:\n" + f->to_string());
    bool cycle = false, call = false;
    for (const auto& e : f->edges) {
        cycle = cycle || e.dst < e.src;
        call = call || e.action.find("Warehouse.take(") != std::string::npos;
    }
    check(cycle, "the loop is a cycle");
    check(call, "the probe resolved, in the transition");
    std::size_t states = 0;
    for (const auto& l : r.parametric) states += l.nodes;
    check(states < r.states / 10, "the parametric automata are far smaller than the runs of the data");
}

/// The compact runs (one transaction a step) answer as the runs of every step do, on every example
void test_compact(const std::string& dir) {
    for (const char* f : {"shop.orch", "records.orch", "data_mesh.orch", "ecs_shooter.orch", "ecs_declarative.orch", "christine.orch",
                          "christine_injected/stats.orch"}) {
        RunOptions o;
        o.export_lts = true;
        o.parametric_max_states = 0;  // (the runs drawn: the data written)
        const Report r = run(parse_file(dir + "/" + f), o);
        check(r.compact != nullptr, std::string(f) + ": compact runs");
        if (!r.compact) continue;
        check(r.compact_states <= r.states, std::string(f) + ": the runs drawn are the verified ones, merged");
        const auto& L = *r.compact;
        std::size_t finals = 0;
        for (std::size_t q = 0; q < L.stores.size(); ++q) {
            if (!L.final[q]) continue;
            ++finals;
            check(!L.aborted[q], std::string(f) + ": a compact run aborts");
            for (const auto& ic : r.intents) {
                const auto it = std::find(L.registers.begin(), L.registers.end(), "client_" + ic.intent + ".result");
                check(it != L.registers.end(), std::string(f) + ": " + ic.intent + " answers");
                if (it == L.registers.end()) continue;
                const std::string got = L.stores[q][static_cast<std::size_t>(it - L.registers.begin())];
                check(std::find(ic.outputs.begin(), ic.outputs.end(), got) != ic.outputs.end(),
                      std::string(f) + ": " + ic.intent + " answers " + got + ", not as simulated");
            }
        }
        check(finals > 0, std::string(f) + ": the compact runs end");
    }
}

/// The partial-order reduction keeps every answer, every measured cost and every property's verdict
void test_reduction(const std::string& dir) {
    for (const char* f : {"shop.orch", "records.orch", "data_mesh.orch", "christine_injected/stats.orch"}) {
        RunOptions full;
        full.reduce = false;
        full.parametric_max_states = 0;
        const Report a = run(parse_file(dir + "/" + f), [] { RunOptions r; r.parametric_max_states = 0; return r; }()), b = run(parse_file(dir + "/" + f), full);
        check(a.states < b.states || a.states == b.states, std::string(f) + ": reduced");
        std::cout << "  reduction: " << f << ": every interleaving " << b.states << " states, reduced " << a.states << "\n";  // (docs/language/verification.md)
        check(a.certified == b.certified, std::string(f) + ": the same certification");
        check(a.intents.size() == b.intents.size(), std::string(f) + ": the same intents");
        for (std::size_t i = 0; i < a.intents.size() && i < b.intents.size(); ++i) {
            check(a.intents[i].outputs == b.intents[i].outputs, std::string(f) + ": " + a.intents[i].intent + " answers the same");
            check(a.intents[i].measured_min == b.intents[i].measured_min && a.intents[i].measured_max == b.intents[i].measured_max, std::string(f) + ": " + a.intents[i].intent + " costs the same");
        }
        check(a.properties.size() == b.properties.size(), std::string(f) + ": the same properties");
        for (std::size_t i = 0; i < a.properties.size() && i < b.properties.size(); ++i)
            check(a.properties[i].holds == b.properties[i].holds, std::string(f) + ": " + a.properties[i].name + " decided the same");
    }
}

/// Races: two processes, one location variable, not both in a critical section, one a write -- the
/// orchestration refused, with a schedule when the runs reach both accesses
void test_races(const std::string& dir) {
    const std::string racy = dir + "/../../tests/specs/racy.orch";
    const Report r = run(parse_file(racy));
    check(!r.certified && r.races.size() == 1, "racy.orch refused");
    check(!r.races.empty() && r.races[0].find("after the schedule") != std::string::npos, "with a schedule");
    std::ifstream in(racy);
    std::stringstream ss;
    ss << in.rdbuf();
    std::string one, locked;
    std::istringstream lines(ss.str());
    for (std::string l; std::getline(lines, l);) {
        if (l.rfind("intent bob", 0) != 0) one += l + "\n";
        locked += (l == "synchronisation none;" ? std::string("synchronisation automatic;") : l) + "\n";
    }
    const Report r1 = run(parse(one));
    check(!r1.certified && r1.races.size() == 1 && r1.races[0].find("Adder.add writes it") != std::string::npos,
          "one client: refused by the sufficient conditions");
    check(run(parse(locked)).races.empty(), "with the locks: no race");
}

void test_injection(const std::string& dir) {
    const std::string orch = dir + "/christine_injected/stats.orch";
    {
        const Report r = run(parse_file(orch));
        check(r.errors.empty(), "the injected module checks");
        check(!r.intents.empty() && !r.intents[0].outputs.empty() && r.intents[0].outputs[0] == "14", "stats.orch answers 14");
    }
    // the same, with a false theorem in the module: an error at its line, in the module's file
    std::map<std::string, std::string> files;
    const FileReader reader = [&](const std::string& p) -> std::optional<std::string> {
        std::ifstream in(p);
        if (!in) return std::nullopt;
        std::stringstream ss;
        ss << in.rdbuf();
        std::string t = ss.str();
        if (p.ends_with("Stats.christine")) {
            const auto at = t.find("eq nat (plus n Zero) n.");
            t.replace(at, 23, "eq nat (plus n Zero) (Succ n).");
        }
        return t;
    };
    const Report r = run(parse(expand_file(orch, reader)));
    check(!r.errors.empty() && r.errors[0].find("Stats.christine:") != std::string::npos && r.errors[0].find("does not check") != std::string::npos,
          "a module that does not check is refused at its file: " + (r.errors.empty() ? std::string("(no error)") : r.errors[0]));
    check(r.states == 0 && r.intents.empty(), "and nothing runs");
}

}  // namespace

/// Parametric verification: the clients as use cases, every value of their contracts at once.  Shop
/// with 0 items allowed: the data written (4 and 2 items) pass, yet the orchestration is refused --
/// the till never reaches the warehouse for 0 items -- with that instance; with [1, 10] it is verified
void test_for_every_value(const std::string& dir) {
    const std::string text = [&] {
        std::ifstream in(dir + "/shop.orch");
        std::stringstream b;
        b << in.rdbuf();
        return b.str();
    }();
    const Report ok = run(parse(text));
    check(ok.parametric_verified && ok.parametric_complete, "shop: verified for every value of its clients' parameters");
    check(ok.parametric_quotient > 0 && ok.parametric_quotient < ok.parametric_states, "shop: checked modulo branching bisimilarity");
    std::string bad = text;
    bad.replace(bad.find("requires items in [1, 10]"), 25, "requires items in [0, 10]");
    const Report r = run(parse(bad));
    bool zero = false;
    for (const auto& e : r.parametric_errors) zero = zero || (e.find("Till -> Warehouse") != std::string::npos && e.find(".arg1 = 0") != std::string::npos);
    check(!r.parametric_errors.empty() && !r.certified, "shop with 0 items: refused for every value, not only the data written");
    check(zero, "shop with 0 items: the instance given has 0 items");
    for (const auto& ic : r.intents) check(ic.outputs.size() == 1, "shop with 0 items: the data written still run (" + ic.intent + ")");
}

/// Dead code, relative to the clients' API: Stock.reserve's bulk branch (more than 10 items) is dead
/// for the only client (1 to 5 items), not for Stock.reserve's own contract (0 to 20); restock, Audit
/// and the variable audits are reached by nobody -- all gone from the deployed specification, which
/// is what runs: the answers are the same
void test_dead_code(const std::string& dir) {
    const std::string path = dir + "/../../tests/specs/dead.orch";
    const Report r = run(parse_file(path));
    RunOptions keep;
    keep.eliminate_dead = false;
    const Report k = run(parse_file(path), keep);
    auto has = [&](const std::string& t) {
        for (const auto& d : r.dead_code)
            if (d.find(t) != std::string::npos) return true;
        return false;
    };
    check(has("Stock.reserve, line 15") && has("then-branch removed"), "the bulk branch is dead for the client");
    check(has("Stock.restock: no client") && has("service Audit") && has("variable Shop.audits"), "restock, Audit, audits are dead");
    check(r.deployed && r.deployed->services.size() == 2, "two services deployed");
    check(r.certified && k.certified, "certified, with and without the elimination");
    check(r.intents.size() == 1 && k.intents.size() == 1 && r.intents[0].outputs == k.intents[0].outputs, "the same answer");
    check(r.states <= k.states, "no more states (" + std::to_string(r.states) + " vs " + std::to_string(k.states) + ")");
}

// A record: a one-constructor inductive with named arguments, a concept of the ontology named
// after its module; a service's record variable passed to the module's functions, assigned from
// their results field by field, sent to a service of another ontology (aligned); a constant
// certified bound used whatever the arguments
void test_records(const std::string& dir) {
    const Report r = run(parse_file(dir + "/christine_records.orch"));
    check(r.errors.empty() && r.certified, "christine_records.orch is certified");
    check(!r.intents.empty() && !r.intents[0].outputs.empty() && r.intents[0].outputs[0] == "20", "christine_records.orch answers 20");
    check(r.christine_ontologies.size() == 1 && r.christine_ontologies[0].name == "People" &&
              r.christine_ontologies[0].text.find("\"Person\" { \"age\": INTEGER \"is_student\": BOOLEAN }") != std::string::npos,
          "the module's record is the concept Person of the ontology People");
    bool typed = false;
    for (const auto& f : r.christine)
        if (f.name == "People.older") typed = f.type.find("-> Person") != std::string::npos;
    check(typed, "older keeps its declared result type (Person, not Any)");
    bool finite = false;
    for (const auto& [k, c] : r.function_costs)
        if (k == "Registry.birthday") finite = amb::cost::finite(c);
    check(finite, "a constant certified bound needs no symbolic argument");
}

/// The services' runtime: 64-bit words with overflow inadmissible, natives, recursion deeper than
/// the host's stack, shared nodes taken apart without copying, Data.Float
void test_runtime() {
    auto c = module("Module R.\nImport Data.Float.\n"
                    "Fixpoint upto (n : nat) : list nat := match n with | Zero => nil nat | Succ k => cons nat k (upto k) end.\n"
                    "Fixpoint total (l : list nat) : nat := match l with | nil => Zero | cons x xs => plus x (total xs) end.\n"
                    "Definition sum_upto (n : nat) : nat := total (upto n).\n"
                    "Definition next (n : nat) : nat := Succ n.\n"
                    "Definition square (n : nat) : nat := mult n n.\n"
                    "Definition add64 (a : float) (b : float) : float := fadd binary64 RNE a b.\n");
    auto one = [&](const std::string& f, std::vector<mdf::Number> xs, chr::rt::Stats* st = nullptr) {
        const chr::Program p = chr::extract(c.env, f, xs.size());
        chr::rt::Runtime r(p);
        std::vector<chr::rt::Val> vs;
        for (std::size_t i = 0; i < xs.size(); ++i) {
            const int ind = i < p.param_inds.size() ? p.param_inds[i] : -1;
            const std::string type = ind >= 0 ? p.inds[static_cast<std::size_t>(ind)].name : "";
            vs.push_back(r.of_number(mdf::christine_value(xs[i], type.substr(type.rfind('.') == std::string::npos ? 0 : type.rfind('.') + 1)), ind));
        }
        return r.to_number(r.run(vs, st), p.result_ind);
    };
    const mdf::Number max(mdf::BigInt::parse("9223372036854775807"));
    check(one("next", {mdf::Number(41)}) == mdf::Number(42), "Succ 41 = 42");
    bool overflow = false;
    try {
        one("next", {max});
    } catch (const chr::rt::Overflow&) {
        overflow = true;
    }
    check(overflow, "Succ (2^63 - 1): an overflow");
    overflow = false;
    try {
        one("square", {mdf::Number(3037000500LL)});
    } catch (const chr::rt::Overflow&) {
        overflow = true;
    }
    check(overflow, "3037000500 * 3037000500: an overflow");
    check(one("square", {mdf::Number(3037000499LL)}) == mdf::Number(mdf::BigInt::parse("9223372030926249001")), "3037000499^2 fits");
    // a list of a million, built and summed: deeper than the host's stack, in memory
    chr::rt::Stats st;
    check(one("sum_upto", {mdf::Number(1000000)}, &st) == mdf::Number(499999500000LL), "sum_upto 10^6 = 499999500000");
    check(st.max_depth >= 1000000 && st.natives == 1000000, "a million activations deep, plus as the machine's (" + std::to_string(st.natives) + ")");
    check(st.moved >= 1000000, "each node of the list taken apart without a copy (" + std::to_string(st.moved) + " moved)");
    // binary64, as the processor computes it
    const mdf::Safe s = mdf::number_value(one("add64", {mdf::Number::real(0.1), mdf::Number::real(0.2)}));
    check(s.admissible && s.value.to_double() == 0.1 + 0.2, "0.1 + 0.2 = 0.30000000000000004 (" + s.value.to_string() + ")");
    // Data.Float's binary64 operations: the processor's (natives) and their definitions agree, bit for
    // bit, on normals, subnormals, signed zeros, infinities, NaN, overflow and underflow
    {
        const double inf = std::numeric_limits<double>::infinity(), nan = std::numeric_limits<double>::quiet_NaN();
        const std::vector<double> xs = {0.1, -0.2, 3.0, 1e308, -1e308, 5e-324, -5e-324, 2.2250738585072014e-308, 0.0, -0.0, inf, -inf, nan, 1.0 / 3.0};
        std::size_t n = 0, same = 0;
        for (const char* op : {"fadd64", "fsub64", "fmul64", "fdiv64", "fsqrt64", "ffma64"}) {
            const std::size_t arity = std::string(op) == "fsqrt64" ? 1 : std::string(op) == "ffma64" ? 3 : 2;
            const chr::Program p = chr::extract(c.env, op, arity);
            const chr::rt::Runtime native(p, true), defined(p, false);
            auto at = [&](std::size_t k) { return xs[k % xs.size()]; };
            for (std::size_t i = 0; i < xs.size() * xs.size(); ++i) {
                std::vector<double> a = {at(i), at(i / xs.size()), at(i * 7 + 3)};
                a.resize(arity);
                std::vector<chr::rt::Val> vs;
                for (double x : a) vs.push_back(native.of_number(mdf::float_data(x), p.param_inds[0]));
                const auto r1 = mdf::float_double(native.to_number(native.run(vs), p.result_ind));
                const auto r2 = mdf::float_double(defined.to_number(defined.run(vs), p.result_ind));
                const double want = chr::native_float_op(op, a);
                ++n;
                const auto bits = [](double d) { return std::isnan(d) ? std::uint64_t(1) : std::bit_cast<std::uint64_t>(d); };
                if (r1 && r2 && bits(*r1) == bits(*r2) && bits(*r1) == bits(want)) ++same;
                else check(false, std::string(op) + " differs on " + std::to_string(a[0]));
            }
        }
        check(same == n, "Data.Float's binary64 operations: " + std::to_string(same) + " of " + std::to_string(n) + " the same as their definitions, bit for bit");
        std::cout << "  runtime: " << same << " binary64 operations, the processor's as Data.Float defines them\n";
    }
}

int main(int argc, char** argv) {
    const std::string dir = argc > 1 ? argv[1] : "examples/specs";
    christine::with_big_stack([&] {
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "nat") test_nat();
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "structures") test_structures();
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "runtime") test_runtime();
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "theta") test_theta();
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "refusals") test_refusals();
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "spec") test_specification();
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "inject") test_injection(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "parametric") test_parametric(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "compact") test_compact(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "reduction") test_reduction(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "races") test_races(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "every") test_for_every_value(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "dead") test_dead_code(dir);
        if (!getenv("ONLY") || std::string(getenv("ONLY")) == "records") test_records(dir);
    });
    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "christine in specifications: all tests passed\n";
    return 0;
}
