// formallogic -- tests of the Reducer: the short-circuits of DECLAREd, modulo the data, in
// Poly-DECLARE, on HML read as LTLf; and a differential test against the automaton (every
// reduction checked equivalent to its input, every ⊥ checked against the graph).
// GNU GPL v3 or later (see COPYING).
#include <atomic>
#include <iostream>
#include <mutex>
#include <thread>
#include <random>
#include <string>
#include <vector>

#include "spec/declare.hpp"
#include "spec/reducer.hpp"
#include "spec/lrat.hpp"
#include <cadical.hpp>

#include <sstream>

using namespace spec;
using reducer::Decision;
using reducer::Verdict;

static std::atomic<int> failures{0};
#define CHECK(c)                                                                     \
    do {                                                                             \
        if (!(c)) {                                                                  \
            std::cerr << __FILE__ << ":" << __LINE__ << ": CHECK failed: " #c "\n"; \
            ++failures;                                                              \
        }                                                                            \
    } while (0)

/// the requirements, as users write them (HML and Declare): one per line
static std::vector<Hml> reqs(const std::vector<std::string>& lines, bool polyadic = false) {
    std::string text = "architecture T;\n";
    if (polyadic) text += "concurrency polyadic;\n";
    for (std::size_t i = 0; i < lines.size(); ++i) text += "property p" + std::to_string(i) + " : " + lines[i] + ";\n";
    std::vector<Hml> out;
    for (const auto& p : spec::parse(text).properties) out.push_back(p.formula);
    return out;
}

static reducer::Options opts(bool polyadic = false, bool intervals = false) {
    reducer::Options o;
    o.polyadic = polyadic;
    o.intervals = intervals;
    o.ranges["L.x"] = Interval::closed(Rational(0), Rational(10));
    return o;
}

static Verdict verdict(const std::vector<std::string>& lines, bool polyadic = false, bool intervals = false) {
    const auto r = reducer::reduce(reqs(lines, polyadic), opts(polyadic, intervals));
    return r.verdict;
}

static bool says(const reducer::Result& r, const std::string& text) {
    for (const auto& h : r.requirements)
        if (h.to_string() == text) return true;
    return false;
}

static void test_short_circuits() {
    // DECLAREd, Example 2: a must happen, and the step after it must be both c and d
    const std::vector<std::string> ex2 = {"Existence(event \"a\")", "ChainResponse(event \"a\", event \"c\")",
                                          "ChainResponse(event \"a\", event \"d\")"};
    CHECK(verdict(ex2) == Verdict::unsatisfiable);
    // Poly-DECLARE: c and d may be one step's constituents
    CHECK(verdict(ex2, true) != Verdict::unsatisfiable);
    // without the Existence: a is absent, and the chains hold vacuously
    const auto r = reducer::reduce(reqs({"ChainResponse(event \"a\", event \"c\")", "ChainResponse(event \"a\", event \"d\")"}), opts());
    CHECK(r.verdict == Verdict::reduced);
    CHECK(r.requirements.size() == 1 && says(r, "Absence(event \"a\")"));
    // a cycle of responses: monadic, never ends; Poly-DECLARE: a and b may share a step
    const std::vector<std::string> cyc = {"Response(event \"a\", event \"b\")", "Response(event \"b\", event \"a\")", "Existence(event \"a\")"};
    CHECK(verdict(cyc) == Verdict::unsatisfiable);
    CHECK(verdict(cyc, true) != Verdict::unsatisfiable);
    // a cycle of precedences: no first step (in both readings)
    const std::vector<std::string> pre = {"Precedence(event \"a\", event \"b\")", "Precedence(event \"b\", event \"a\")", "Existence(event \"b\")"};
    CHECK(verdict(pre) == Verdict::unsatisfiable);
    CHECK(verdict(pre, true) != Verdict::unsatisfiable);  // (Poly-DECLARE: nothing derived; the graph decides)
    // Reducer's precedence rule made the activation of a precedence into a cycle absent: wrong
    const auto p2 = reducer::reduce(reqs({"Precedence(event \"a\", event \"b\")", "Precedence(event \"b\", event \"c\")",
                                          "Precedence(event \"c\", event \"b\")", "Existence(event \"a\")"}),
                                    opts());
    CHECK(p2.verdict == Verdict::reduced);
    CHECK(says(p2, "Existence(event \"a\")") && says(p2, "Absence(event \"b\")") && says(p2, "Absence(event \"c\")"));
    // Choice with both absent; NotCoExistence with both present
    CHECK(verdict({"Choice(event \"a\", event \"b\")", "Absence(event \"a\")", "Absence(event \"b\")"}) == Verdict::unsatisfiable);
    CHECK(verdict({"NotCoExistence(event \"a\", event \"b\")", "Existence(event \"a\")", "Existence(event \"b\")"}) ==
          Verdict::unsatisfiable);
    // a response and its negation
    CHECK(verdict({"Response(event \"a\", event \"b\")", "NotSuccession(event \"a\", event \"b\")", "Existence(event \"a\")"}) ==
          Verdict::unsatisfiable);
    // End and a chain response from the last step
    CHECK(verdict({"End(event \"a\")", "ChainResponse(event \"a\", event \"b\")"}) == Verdict::unsatisfiable);
    // nothing to find
    CHECK(verdict({"Response(event \"a\", event \"b\")", "Existence(event \"a\")"}) == Verdict::reduced);
}

static void test_modulo_theories() {
    // the targets cannot share a step: x > 5 and x < 3 after it
    const std::vector<std::string> disjoint = {"Existence(event \"a\")", "ChainResponse(event \"a\", event \"b\" where { L.x > 5 })",
                                               "ChainResponse(event \"a\", event \"b\" where { L.x < 3 })"};
    CHECK(verdict(disjoint) == Verdict::unsatisfiable);
    // Poly-DECLARE: no short-circuit rule, even when the data conflict (each constituent has its own)
    const auto pd = reducer::reduce(reqs(disjoint, true), opts(true));
    CHECK(pd.verdict != Verdict::unsatisfiable && pd.log.empty() && pd.to_string().find("no short-circuit rule applies") != std::string::npos);
    // ... only A and ¬A
    CHECK(verdict({"Existence(event \"a\")", "Absence(event \"a\")"}, true) == Verdict::unsatisfiable);
    CHECK(verdict(disjoint, false, true) == Verdict::unsatisfiable);  // intervals decide boxes exactly
    // they can: x > 5 and x > 3
    CHECK(verdict({"Existence(event \"a\")", "ChainResponse(event \"a\", event \"b\" where { L.x > 5 })",
                   "ChainResponse(event \"a\", event \"b\" where { L.x > 3 })"}) != Verdict::unsatisfiable);
    // implication: every b with x > 5 is a b with x > 0, which never happens
    CHECK(verdict({"Absence(event \"b\" where { L.x > 0 })", "Existence(event \"b\" where { L.x > 5 })"}) == Verdict::unsatisfiable);
    // not the converse
    CHECK(verdict({"Absence(event \"b\" where { L.x > 5 })", "Existence(event \"b\" where { L.x > 0 })"}) != Verdict::unsatisfiable);
    // the ranges are part of the theory: x is in [0, 10]
    CHECK(verdict({"Existence(event \"b\" where { L.x > 20 })"}) == Verdict::unsatisfiable);
    // a relation between variables: polyhedra see it, intervals do not (sound: no ⊥ claimed)
    const std::vector<std::string> rel = {"Existence(event \"a\")", "ChainResponse(event \"a\", event \"b\" where { L.x > L.y })",
                                          "ChainResponse(event \"a\", event \"b\" where { L.y > L.x })"};
    CHECK(verdict(rel) == Verdict::unsatisfiable);
    CHECK(verdict(rel, false, true) != Verdict::unsatisfiable);
    // a response is true when every activation is already a target
    const auto r = reducer::reduce(reqs({"Response(event \"a\" where { L.x > 5 }, event \"a\" where { L.x > 3 })"}), opts());
    CHECK(r.verdict == Verdict::valid);
}

static void test_hml() {
    // HML read on a run: [a] ff everywhere is Absence
    CHECK(verdict({"always [event \"a\"] ff", "Existence(event \"a\")"}) == Verdict::unsatisfiable);
    // eventually is on every path (AF), and <a> tt on some successor: AF EX a does not make a happen on a
    // run (a state where a could happen may be passed by another step) -- not read on a run
    CHECK(verdict({"always [event \"a\"] ff", "eventually <event \"a\"> tt"}) != Verdict::unsatisfiable);
    // [a] <b> tt: after an a, b *could* happen (AX EX b) -- branching, not a chain response on the run
    CHECK(verdict({"always [event \"a\"] <event \"b\"> tt", "always [event \"a\"] <event \"c\"> tt", "Existence(event \"a\")"}) !=
          Verdict::unsatisfiable);
    // never b after an a: [a] always [b] ff is NotSuccession; with a response, a never happens
    CHECK(verdict({"always [event \"a\"] always [event \"b\"] ff", "Response(event \"a\", event \"b\")", "Existence(event \"a\")"}) ==
          Verdict::unsatisfiable);
    // an existential: some run starts with a, and a never happens on any run
    CHECK(verdict({"<event \"a\"> tt", "always [event \"a\"] ff"}) == Verdict::unsatisfiable);
    // two existentials may choose different runs: not read together
    CHECK(verdict({"<event \"a\"> tt and <event \"b\"> tt"}) != Verdict::unsatisfiable);
    // a formula simplified by an absence: the box on a holds, the rest stays
    const auto r = reducer::reduce(reqs({"always [event \"a\"] ff", "always ([event \"a\"] <event \"b\"> tt and [event \"c\"] { L.x > 1 })"}), opts());
    CHECK(r.verdict == Verdict::reduced);
    CHECK(says(r, "Absence(event \"a\")"));
    // a condition on the configuration, always and never
    CHECK(verdict({"always { L.x > 5 }", "eventually { L.x < 2 }"}) == Verdict::unsatisfiable);
    // and a step whose data contradicts it
    CHECK(verdict({"always { L.x > 5 }", "Existence(event \"a\" where { L.x < 2 })"}) == Verdict::unsatisfiable);
}

static void test_decide() {
    // what the rules cannot decide, the graph does: a cycle of three responses, one of them on data
    auto d = reducer::decide(reqs({"Response(event \"a\", event \"b\")", "Existence(event \"a\")"}), opts());
    CHECK(d.decision == Decision::satisfiable && !d.witness.empty());
    // the graph finds what the rules miss: Init(b) and Precedence(a, b) through an AltPrecedence
    d = reducer::decide(reqs({"Init(event \"b\")", "AltPrecedence(event \"a\", event \"b\")"}), opts());
    CHECK(d.decision == Decision::unsatisfiable);
}

static reducer::Options machine(unsigned bits, unsigned threads) {
    reducer::Options o;
    o.machine = true;
    o.machine_bits = bits;
    o.threads = threads;
    return o;
}

/// the LRAT checker: a proof that checks, and the same proof tampered with, refused
static void test_lrat() {
    const std::vector<std::vector<int>> cnf = {{1, 2}, {-1, 2}, {1, -2}, {-1, -2}};
    auto run = [&](const std::string& proof) {
        std::istringstream in(proof);
        return spec::lrat::check(cnf, in);
    };
    CHECK(run("5 2 0 1 2 0\n6 0 5 3 4 0\n").ok);
    CHECK(!run("5 2 0 1 2 0\n6 0 5 4 0\n").ok);           // a hint missing: no conflict
    CHECK(!run("5 -2 0 1 2 0\n6 0 5 3 4 0\n").ok);        // a lemma that does not follow
    CHECK(!run("5 2 0 1 2 0\n").ok);                       // no empty clause
    CHECK(!run("5 2 0 1 -2 0\n6 0 5 3 4 0\n").ok);        // a RAT step
    CHECK(!run("5 2 0 1 7 0\n6 0 5 3 4 0\n").ok);         // a hint to nothing
    // the input clauses interleaved with lemmas (as CaDiCaL writes them): 3 a lemma, the inputs 3 and 4 at 4 and 5
    CHECK(run("3 2 0 1 2 0\n6 0 3 4 5 0\n").ok);
    // checked in memory, as the solver derives it: the clauses given, and a refutation
    CHECK(spec::lrat::certify(cnf).ok && spec::lrat::certify(cnf).lemmas > 0);
    CHECK(!spec::lrat::certify({{1, 2}, {-1, 2}}).ok);  // satisfiable: nothing to certify
    {
        // incremental, with an assumption: the core (a negated assumption) derived and checked
        CaDiCaL::Solver s;
        spec::lrat::Online p;
        p.connect(s);
        for (const auto& c : std::vector<std::vector<int>>{{-1, 2}, {-2, 3}}) {
            p.add(c);
            for (int x : c) s.add(x);
            s.add(0);
        }
        s.assume(1);
        p.assume(1);
        s.assume(-3);
        p.assume(-3);
        CHECK(s.solve() == 20 && p.conclude(s).ok);
        // a clause the program never gave: refused
        s.add(-1);
        s.add(0);
        CHECK(p.failed());
    }
}

static void test_machine() {
    // ∞ is the word's limit: with 16-bit integers, x > 32766 has one value, x > 32767 none
    for (unsigned threads : {1u, 2u, 4u}) {
        auto d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32766 })"}), machine(16, threads));
        CHECK(d.decision == Decision::satisfiable);
        CHECK(!d.witness.empty() && d.witness.back().find("32767") != std::string::npos);
        CHECK(d.reason.find("certified: the run replayed") != std::string::npos);
        // none: proved (no run of any length) by k-induction or IC3, not by running out of depth
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32767 })"}), machine(16, threads));
        CHECK(d.decision == Decision::unsatisfiable);
        CHECK(d.reason.find("k-induction") != std::string::npos || d.reason.find("IC3") != std::string::npos);
        CHECK(d.reason.find("certified: ") != std::string::npos && d.reason.find("LRAT") != std::string::npos);
    }
    // IC3 alone, and IC3 where k-induction runs out of depth (k = 0 is not enough here)
    {
        auto d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32767 })"}), machine(16, 0));
        CHECK(d.decision == Decision::unsatisfiable && d.reason.find("IC3") != std::string::npos);
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32766 })"}), machine(16, 0));
        // IC3 says reachable; the run, from bounded model checking, is the certificate
        CHECK(d.decision == Decision::satisfiable && d.reason.find("certified: the run replayed") != std::string::npos);
        reducer::Options shallow = machine(16, 2);
        shallow.ic3 = false;
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32767 })"}), shallow, {}, 20000, 0);
        CHECK(d.decision == Decision::unknown);
        shallow.ic3 = true;
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32767 })"}), shallow, {}, 20000, 0);
        CHECK(d.decision == Decision::unsatisfiable && d.reason.find("IC3") != std::string::npos);
    }
    // exact arithmetic has no limit: the same requirement is satisfiable over the integers
    CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x > 32767 })"}), reducer::Options{}).decision == Decision::satisfiable);
    // the ranges still apply, within the word
    reducer::Options o = machine(16, 2);
    o.ranges["L.x"] = Interval::closed(Rational(0), Rational(10));
    CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x > 10 })"}), o).decision == Decision::unsatisfiable);
    // a relation between two variables, at the word's edge: x + y overflows no word (exact arithmetic on words)
    auto d = reducer::decide(reqs({"Existence(event \"a\" where { L.x + L.y > 65000 })"}), machine(16, 2));
    CHECK(d.decision == Decision::satisfiable);
    d = reducer::decide(reqs({"Existence(event \"a\" where { L.x + L.y > 65534 })"}), machine(16, 2));
    CHECK(d.decision == Decision::unsatisfiable);
    // floating point: finite binary64 values (SymFPU unpacks them), conditions exact on them
    for (unsigned threads : {0u, 2u}) {
        o = machine(16, threads);
        o.reals.insert("L.x");
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 1 })"}), o);
        CHECK(d.decision == Decision::satisfiable);
        // 0.1 is no binary64 value: over the rationals it is satisfiable, with machine data not
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x == 0.1 })"}), o);
        CHECK(d.decision == Decision::unsatisfiable);
        CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x == 0.1 })"}), reducer::Options{}).decision == Decision::satisfiable);
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x == 0.375 })"}), o);
        CHECK(d.decision == Decision::satisfiable);
        if (threads) CHECK(!d.witness.empty() && d.witness.back().find("0.375") != std::string::npos);
        // between two neighbours there is none: 1 < x < 1 + 2^-52 has no binary64 value, 1 < x < 1 + 2^-51 one
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 1 && L.x < 1.0000000000000002220446049250313080847263336181640625 })"}), o);
        CHECK(d.decision == Decision::unsatisfiable);
        d = reducer::decide(reqs({"Existence(event \"a\" where { L.x > 1 && L.x < 1.000000000000000444089209850062616169452667236328125 })"}), o);
        CHECK(d.decision == Decision::satisfiable);
        // a range applies exactly; ∞ is the largest finite value; integers and floats together
        o.ranges["L.x"] = Interval::closed(Rational(0), Rational(1));
        CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x > 1 })"}), o).decision == Decision::unsatisfiable);
        CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x >= 1 })"}), o).decision == Decision::satisfiable);
        CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x + L.n > 32767 })"}), o).decision == Decision::satisfiable);
        CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x + L.n > 32768 })"}), o).decision == Decision::unsatisfiable);
    }
    // binary32
    o = machine(16, 2);
    o.reals.insert("L.x");
    o.float_bits = 32;
    CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x > 340282346638528859811704183484516925440 })"}), o).decision == Decision::unsatisfiable);
    CHECK(reducer::decide(reqs({"Existence(event \"a\" where { L.x >= 340282346638528859811704183484516925440 })"}), o).decision == Decision::satisfiable);
}

/// random requirements over three activities (and two conditions), checked against the automaton
static void test_differential() {
    const std::vector<std::string> bin = {"Response", "Precedence", "ChainResponse", "ChainPrecedence", "RespExistence",
                                          "CoExistence", "Succession", "ChainSuccession", "AltResponse", "AltPrecedence",
                                          "NotCoExistence", "NotSuccession", "Choice", "ExclChoice"};
    const std::vector<std::string> un = {"Existence", "Absence", "Init", "End"};
    const std::vector<std::string> acts = {"event \"a\"", "event \"b\"", "event \"c\"", "event \"a\" where { L.x > 5 }",
                                           "event \"a\" where { L.x < 3 }"};
    std::mt19937 rng(20261204);
    // the sets, drawn in order (the same 400 whatever the threads), then reduced and compared with
    // their graphs on every core; the decisions with machine data (IC3 forks a child process: not
    // from a process with other threads running) after, one at a time
    struct Round {
        std::vector<std::string> lines;
        bool poly = false;
        bool unsat = false, empty = false, equivalent = false, machine = false;
    };
    std::vector<Round> rounds(400);
    for (int round = 0; round < 400; ++round) {
        Round& R = rounds[static_cast<std::size_t>(round)];
        R.poly = round % 3 == 2;
        const bool data = round % 2 == 1;
        const std::size_t na = data ? acts.size() : 3;
        const int n = 2 + static_cast<int>(rng() % 4);
        for (int i = 0; i < n; ++i) {
            const auto a = acts[rng() % na], b = acts[rng() % na];
            if (rng() % 3 == 0) R.lines.push_back(un[rng() % un.size()] + "(" + a + ")");
            else R.lines.push_back(bin[rng() % bin.size()] + "(" + a + ", " + b + ")");
        }
    }
    std::mutex out;
    std::atomic<std::size_t> next{0};
    auto work = [&] {
        for (std::size_t i; (i = next.fetch_add(1)) < rounds.size();) {
            Round& R = rounds[i];
            const auto in = reqs(R.lines, R.poly);
            const auto o = opts(R.poly);
            const auto r = reducer::reduce(in, o);
            declare::Env env;
            env.polyadic = R.poly;
            Hml all{Hml::Kind::conjunction, false, {}, in, {}};
            const Hml x = declare::expand(all, env);
            const auto al = declare::alphabet(x, env);
            R.empty = declare::build(x, env, al, declare::representative_letters(al, R.poly)).empty();
            if (r.verdict == Verdict::unsatisfiable) {
                R.unsat = true;
                if (!R.empty) {
                    std::lock_guard<std::mutex> g(out);
                    std::cerr << "unsound ⊥ (" << (R.poly ? "polyadic" : "monadic") << "):\n";
                    for (const auto& l : R.lines) std::cerr << "  " << l << "\n";
                    std::cerr << r.to_string();
                }
                CHECK(R.empty);
                continue;
            }
            R.machine = i % 8 == 0;
            const auto res = r.verdict == Verdict::valid ? std::vector<Hml>{} : r.requirements;
            const auto eq = reducer::equivalent(in, res, o);
            CHECK(eq.has_value());
            if (eq && !*eq) {
                std::lock_guard<std::mutex> g(out);
                std::cerr << "not equivalent (" << (R.poly ? "polyadic" : "monadic") << "):\n";
                for (const auto& l : R.lines) std::cerr << "  " << l << "\n";
                std::cerr << r.to_string();
            }
            R.equivalent = eq && *eq;
            CHECK(!eq || *eq);
        }
    };
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < std::max(1u, std::thread::hardware_concurrency()); ++t) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    std::size_t checked = rounds.size(), unsat = 0, equivalent = 0, missed = 0, machine_agree = 0, ic3_agree = 0;
    for (std::size_t round = 0; round < rounds.size(); ++round) {
        const Round& R = rounds[round];
        unsat += R.unsat;
        equivalent += R.equivalent;
        if (!R.unsat && R.empty) ++missed;  // the rules are incomplete: decide finds these
        if (!R.machine) continue;
        // machine data agrees with exact data here (x in [0, 10]: no word limit reached)
        const auto in = reqs(R.lines, R.poly);
        const auto o = opts(R.poly);
        reducer::Options m = o;
        m.machine = true;
        m.machine_bits = 16;
        m.threads = 1 + static_cast<unsigned>(round % 3);
        const auto dm = reducer::decide(in, m), de = reducer::decide(in, o);
        if (dm.decision != Decision::unknown && de.decision != Decision::unknown) {
            CHECK(dm.decision == de.decision);
            ++machine_agree;
        }
        m.threads = 0;  // IC3 alone: the same answer
        const auto di = reducer::decide(in, m);
        if (di.decision != Decision::unknown && dm.decision != Decision::unknown) {
            CHECK(di.decision == dm.decision);
            ++ic3_agree;
        }
        CHECK(dm.decision != Decision::satisfiable || !R.empty);
    }
    std::cout << "  differential: " << checked << " random requirement sets, " << unsat << " found unsatisfiable (each confirmed by the graph), "
              << equivalent << " reductions equivalent to their input, " << missed << " unsatisfiable sets left to the graph, " << machine_agree
              << " decided the same with 16-bit machine data, " << ic3_agree << " the same again by IC3 alone\n";
}

int main() {
    test_short_circuits();
    test_modulo_theories();
    test_hml();
    test_decide();
    test_lrat();
    test_machine();
    test_differential();
    if (failures) {
        std::cerr << failures << " reducer test(s) failed\n";
        return 1;
    }
    std::cout << "reducer tests passed\n";
    return 0;
}
