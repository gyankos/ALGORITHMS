// formallogic -- tests of the Christine port:
//  * golden: every module of the library and of the tests prints what the original prints
//    (`mix christine.test FILE`, christine/golden/) when desugaring as the original does, and
//    what is expected (christine/expected/) with the corrected desugaring;
//  * the prelude's recursive functions compute what Coq computes (beq_nat 3 3 = true);
//  * the original's ExUnit tests of the type checker (universes, η, evaluation);
//  * tactics: a REPL session, a proof that fails, an unknown tactic;
//  * the COtt head reduction: its normal forms are convertible to `reduce`'s.
// GNU GPL v3 or later (see COPYING).
#include <filesystem>
#include <bit>
#include <cfenv>
#include <cmath>
#include <limits>
#include <cstdint>
#include <chrono>
#include <fstream>
#include <unistd.h>
#include <iostream>
#include <sstream>

#include "christine/christine.hpp"
#include "christine/semantics.hpp"

namespace fs = std::filesystem;
using namespace christine;

namespace {

int failures = 0;
void check(bool ok, const std::string& what) {
    if (!ok) {
        std::cerr << "FAIL: " << what << "\n";
        ++failures;
    }
}

std::string read(const fs::path& p) {
    std::ifstream in(p, std::ios::binary);
    std::stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

std::string dir;

/// The output of `christine test FILE` without its header and summary, as in the golden file
std::string run_file(const fs::path& f, bool& ok, std::string& module) {
    std::string out;
    Compiled c = compile_module(read(f), out);
    ok = c.ok;
    module = c.module;
    return out;
}

std::string golden_body(const fs::path& g) {
    std::istringstream in(read(g));
    std::string line, body;
    while (std::getline(in, line)) {
        if (line.rfind("Running Christine", 0) == 0 || line.rfind("⚙ Testing", 0) == 0) continue;
        if (line.rfind("✓ OK", 0) == 0 || line.rfind("✗", 0) == 0) break;
        body += line + "\n";
    }
    return body;
}

/// mode original: what the original prints (christine/golden); corrected: christine/expected
void test_golden(bool original) {
    options().original_desugaring = original;
    // the original's files; with the corrected desugaring, christine/corrected/ replaces some
    // (proofs the original's unsound induction accepted) and adds others (the Matita tutorial)
    std::map<std::string, fs::path> files;
    for (const char* sub : {"lib", "test"})
        for (const auto& e : fs::recursive_directory_iterator(fs::path(dir) / sub))
            if (e.path().extension() == ".christine") files[fs::relative(e.path(), dir).string()] = e.path();
    if (!original && fs::exists(fs::path(dir) / "corrected"))
        for (const auto& e : fs::recursive_directory_iterator(fs::path(dir) / "corrected"))
            if (e.path().extension() == ".christine") files[fs::relative(e.path(), fs::path(dir) / "corrected").string()] = e.path();
    int n = 0;
    for (const auto& [r, path] : files) {
        fs::path rel = r;
        rel.replace_extension();
        std::string name;
        for (const auto& p : rel) name += (name.empty() ? "" : "_") + p.string();
        const fs::path g = fs::path(dir) / (original ? "golden" : "expected") / (name + ".txt");
        // the modules added to the library here (Data.Bin, Data.Z, Data.Float) have no original
        if (original && !fs::exists(g) && fs::exists(fs::path(dir) / "expected" / (name + ".txt"))) continue;
        check(fs::exists(g), "golden file for " + name);
        bool ok = false;
        std::string mod;
        const std::string got = run_file(path, ok, mod);
        // the tactics only the original had, with no proof term and not in Matita (intuition,
        // ring), are removed: the original's module that uses one is refused now
        if (original && name == "test_Test_Bertot") {
            check(!ok && got.find("intuition") != std::string::npos, name + ": refused (intuition is removed)");
            ++n;
            continue;
        }
        check(ok, name + " compiles");
        const std::string want = golden_body(g);
        check(got == want, name + (original ? " prints what the original prints" : " prints what is expected"));
        check(read(g).find("✓ OK (" + mod + ")") != std::string::npos, name + ": module name " + mod);
        ++n;
    }
    // the original's 19 (20 with the Matita tutorial), and the library's own modules
    check(original ? n == 19 : n >= 20, "the modules (" + std::to_string(n) + ")");
    options().original_desugaring = false;
}

/// Unsound proofs are refused: the original's proof of mult_S_r (its induction hypothesis was the
/// goal itself), a false statement
void test_soundness() {
    auto fails = [](const std::string& src, const std::string& what) {
        std::string out;
        const auto c = compile_module(src, out);
        check(!c.ok, what + " is refused");
    };
    fails("Module S1.\nTheorem mult_S_r : forall (n m : nat), eq nat (mult n (Succ m)) (plus n (mult n m)).\n"
          "Proof.\ninduction n.\n reflexivity.\n simpl. rewrite IHn. reflexivity.\nQed.\n",
          "the original's proof of mult_S_r");
    fails("Module S2.\nTheorem f : forall (n : nat), eq nat (plus n Zero) (Succ n).\n"
          "Proof.\ninduction n.\n reflexivity.\n simpl. rewrite IHn. reflexivity.\nQed.\n",
          "a proof of n + 0 = S n");
    fails("Module S3.\nTheorem g : forall (n : nat), eq nat n (Succ n).\nProof.\nintros n. induction n. reflexivity. simpl. rewrite IHn. reflexivity.\nQed.\n",
          "a proof of n = S n");
    // the kernel's checks (Asperti et al., Sadhana 2009): positivity, guarded by destructors
    fails("Module S4.\nInductive bad : Set :=\n| c : (bad -> nat) -> bad.\n", "a non-positive inductive type");
    fails("Module S5.\nFixpoint loop (n : nat) : nat := loop n.\n", "a fixpoint calling itself on its argument");
    fails("Module S6.\nFixpoint f (n : nat) : nat := match n with | Zero => Zero | Succ k => f (Succ k) end.\n",
          "a fixpoint calling itself on a larger argument");
    std::string out;
    check(compile_module("Module S7.\nInductive tree : Set :=\n| leaf : tree\n| node : list tree -> tree.\n"
                         "Fixpoint half (n : nat) : nat := match n with | Zero => Zero | Succ Zero => Zero | Succ (Succ k) => Succ (half k) end.\n",
                         out).ok,
          "a nested inductive type, a fixpoint on a part of a part: accepted");
    // Matita's kernel decides (christine/kernel_check.hpp): what Christine's checker let through
    fails("Module S8.\nDefinition bad (n : nat) : bool := n.\n", "a body of another type than the declared one");
    fails("Module S9.\nDefinition bad (A : Prop) (B : Prop) (x : A) : B := x.\n", "a proof of B from A");
    // a match on b generalises f : B_nat b -> W (the convoy); f tt is smaller than Sup b f, and
    // the kernel accepts the recursive call on it, not on a term built from it
    const std::string w = "Module S10.\nimport Data.W.\nimport Data.Unit.\n"
                          "Fixpoint wp (m : W bool B_nat) (n : W bool B_nat) : W bool B_nat :=\n  match m with\n  | Sup b f =>\n"
                          "    match b with\n    | false => n\n    | true => succ_w (wp (F f) n)\n    end\n  end.\n";
    auto with = [&](const std::string& call) {
        std::string s = w;
        s.replace(s.find("F f"), 3, call);
        return s;
    };
    check(compile_module(with("f tt"), out).ok, "a recursion through the convoy, on f tt: accepted");
    fails(with("succ_w (f tt)"), "a recursion through the convoy, on succ_w (f tt)");
    {
        const auto c = compile_module("Module S11.\nTheorem t : forall (n : nat), eq bool (beq_nat Zero (Succ n)) true -> eq nat Zero (Succ n).\n"
                                      "Proof.\nintros n H. discriminate H.\nQed.\n",
                                      out);
        check(c.ok && c.kernel_checked == 1, "discriminate: a proof term the kernel checks");
    }
    // apply: each subgoal's proof goes to its own premise (the original mapped them by name, and
    // the anonymous premises of conj, both "_", both got the last proof: conj a b y y)
    {
        std::string out;
        const auto c = compile_module("Module S12.\nTheorem t : forall (a b : Prop), a -> b -> and a b.\n"
                                      "Proof.\nintros a b x y. apply conj. exact x. exact y.\nQed.\n",
                                      out);
        check(c.ok && c.kernel_checked == 1, "apply conj: each premise its own proof, the kernel checks it");
    }
    // destruct names conj's anonymous arguments; a name it picks is not one of the context's
    // (the original named the first one a, then renamed a in every type: H3 : a became H3 : H3)
    {
        std::string out;
        const auto c = compile_module("Module S13.\nTheorem t : forall (a b : Prop), and a b -> a.\n"
                                      "Proof.\nintros a b H. destruct H as [H3 H4]. exact H3.\nQed.\n",
                                      out);
        check(c.ok && c.kernel_checked == 1, "destruct: the names it picks capture nothing");
    }
    // intuition and ring are not tactics (they were the original's, with no proof term; Matita has neither)
    fails("Module S14.\nTheorem t : forall (a b : Prop), and a b -> and b a.\nProof.\nintros a b H. intuition.\nQed.\n",
          "intuition (not a tactic)");
    fails("Module S15.\nTheorem t : forall (n : nat), eq nat (plus n Zero) n.\nProof.\nintros n. ring.\nQed.\n",
          "ring (not a tactic)");
}

/// The evaluator (closed terms, an environment machine with call by need) and the reducer
/// (substitution) agree: the same normal forms for the binary arithmetic of Data.Bin, on random
/// operands small enough for the reducer
void test_evaluator() {
    std::string out;
    Compiled c = compile_module("Module EvalCheck.\nImport Data.Bin.\n", out);
    check(c.ok, "a module importing Data.Bin");
    if (!c.ok) return;
    unsigned seed = 7;
    auto rnd = [&](unsigned m) { seed = seed * 1103515245u + 12345u; return (seed >> 8) % m; };
    auto bin = [](unsigned v) {
        std::string s = "BZ";
        std::vector<int> bits;
        for (; v; v >>= 1) bits.push_back(v & 1);
        for (auto it = bits.rbegin(); it != bits.rend(); ++it) s = std::string(*it ? "(B1 " : "(B0 ") + s + ")";
        return s;
    };
    const char* ops[] = {"add", "sub", "mul", "div", "modulo", "shiftl", "shiftr", "compare"};
    int agree = 0;
    for (int i = 0; i < 60; ++i) {
        const std::string op = ops[i % 8];
        const unsigned a = rnd(400), b = op == "shiftl" || op == "shiftr" ? rnd(6) : rnd(60) + (op == "div" || op == "modulo" ? 1 : 0);
        const std::string src = "norm (" + op + " " + bin(a) + " " + bin(b) + ")";
        const std::string e = op == "compare" ? op + " " + bin(a) + " " + bin(b) : src;
        auto parsed = parse_expression(layout(std::get<std::vector<Token>>(lex(e))));
        if (!parsed.ok) { check(false, "parses: " + e); continue; }
        const T t = desugar_expression(parsed.expr, c.env);
        options().evaluator = true;
        const T fast = normalize(c.env, t);
        options().evaluator = false;
        const T slow = normalize(c.env, t);
        options().evaluator = true;
        const bool same = structural_equal(c.env, fast, slow);
        check(same, "the evaluator and the reducer agree on " + e);
        agree += same;
    }
    std::cout << "  the evaluator and the reducer: " << agree << " normal forms the same\n";
}

/// Data.Float computes what the processor computes: binary32 and binary64, the four rounding
/// modes the processor has, add, sub, mul, div, sqrt, fma and the comparisons, bit for bit (a
/// NaN must give a NaN)
template <class F, class U>
void float_against_cpu(const char* fmt, const Env& env, int samples) {
    auto bin = [](U v) {
        std::string s = "BZ";
        std::vector<int> bits;
        for (; v; v >>= 1) bits.push_back(static_cast<int>(v & 1));
        for (auto it = bits.rbegin(); it != bits.rend(); ++it) s = std::string(*it ? "(B1 " : "(B0 ") + s + ")";
        return s;
    };
    auto value = [](const T& t, bool& ok) {
        U v = 0;
        int k = 0;
        for (T x = t; ok; ++k) {
            if (!is(x, Node::K::Constr) || k > 100000) { ok = false; break; }
            if (x->index == 1) break;
            if (x->index == 3) {
                if (k >= static_cast<int>(8 * sizeof(U))) { ok = false; break; }  // (leading zeros are fine)
                v |= U{1} << k;
            }
            x = x->args.empty() ? nullptr : x->args.back();
        }
        return v;
    };
    auto eval = [&](const std::string& e, bool& ok) -> T {
        auto parsed = parse_expression(layout(std::get<std::vector<Token>>(lex(e))));
        if (!parsed.ok) { ok = false; return nullptr; }
        try {
            const auto t0 = std::chrono::steady_clock::now();
            T r = normalize(env, desugar_expression(parsed.expr, env));
            const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (secs > 0.5) std::cerr << "  slow (" << secs << " s): " << e.substr(0, 60) << "\n";
            return r;
        } catch (const Crash& c) {
            std::cerr << "  " << c.what() << ": " << e.substr(0, 60) << "\n";
            ok = false;
            return nullptr;
        }
    };
    std::vector<F> xs = {F(0), -F(0), F(1), F(-1), F(0.1), F(3), F(1) / F(3), std::numeric_limits<F>::min(), std::numeric_limits<F>::denorm_min(),
                         -std::numeric_limits<F>::denorm_min(), std::numeric_limits<F>::max(), -std::numeric_limits<F>::max(),
                         std::numeric_limits<F>::infinity(), -std::numeric_limits<F>::infinity(), std::numeric_limits<F>::quiet_NaN(),
                         F(1) + std::numeric_limits<F>::epsilon()};
    unsigned seed = 12345;
    auto rnd = [&]() { seed = seed * 1664525u + 1013904223u; return seed; };
    while (static_cast<int>(xs.size()) < samples) {
        U u = 0;
        for (unsigned i = 0; i < sizeof(U) / 4; ++i) u = (u << 16 << 16) | rnd();
        xs.push_back(std::bit_cast<F>(u));
        xs.push_back(std::ldexp(F(static_cast<int>(rnd() % 20001) - 10000) / F(997), static_cast<int>(rnd() % 40) - 20));
    }
    const char* modes[] = {"RNE", "RTP", "RTN", "RTZ"};
    const int cpu[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    auto same = [](F c, U got) { return std::isnan(c) ? std::isnan(std::bit_cast<F>(got)) : std::bit_cast<U>(c) == got; };
    int checked = 0, wrong = 0;
    const std::string f = std::string(" ") + fmt + " ";
    for (int mi = 0; mi < 4; ++mi) {
        const std::string m = modes[mi];
        for (std::size_t i = 0; i < xs.size(); ++i) {
            const F x = xs[i], y = xs[(i * 7 + 3 + static_cast<std::size_t>(mi)) % xs.size()], w = xs[(i * 13 + 5) % xs.size()];
            const std::string bx = "(of_bits" + f + bin(std::bit_cast<U>(x)) + ")", by = "(of_bits" + f + bin(std::bit_cast<U>(y)) + ")",
                              bw = "(of_bits" + f + bin(std::bit_cast<U>(w)) + ")";
            std::fesetround(cpu[mi]);
            volatile F vx = x, vy = y, vw = w;
            const F want[] = {vx + vy, vx - vy, vx * vy, vx / vy, std::sqrt(vx), std::fma(vx, vy, vw)};
            std::fesetround(FE_TONEAREST);
            const std::string exprs[] = {"fadd" + f + m + " " + bx + " " + by, "fsub" + f + m + " " + bx + " " + by, "fmul" + f + m + " " + bx + " " + by,
                                         "fdiv" + f + m + " " + bx + " " + by, "fsqrt" + f + m + " " + bx, "ffma" + f + m + " " + bx + " " + by + " " + bw};
            for (int k = 0; k < 6; ++k) {
                bool ok = true;
                const U got = value(eval("to_bits" + f + "(" + exprs[k] + ")", ok), ok);
                const bool good = ok && same(want[k], got);
                if (!good && ++wrong <= 5)
                    std::cerr << "  " << fmt << " " << exprs[k].substr(0, 6) << " " << m << ": " << std::hexfloat << x << ", " << y << ", " << w << " -> "
                              << std::bit_cast<F>(got) << " (" << (ok ? "" : "not computed, ") << "the processor: " << want[k] << ")" << std::defaultfloat << "\n";
                ++checked;
            }
            if (mi == 0) {
                const bool want_c[] = {x < y, x <= y, x == y};
                const char* cmp[] = {"flt", "fle", "feq"};
                for (int k = 0; k < 3; ++k) {
                    bool ok = true;
                    const T r = eval(std::string(cmp[k]) + " " + bx + " " + by, ok);
                    const bool got = ok && is(r, Node::K::Constr) && r->index == 2;
                    if (got != want_c[k] && ++wrong <= 5) std::cerr << "  " << cmp[k] << " " << x << ", " << y << "\n";
                    ++checked;
                }
            }
        }
    }
    check(wrong == 0, std::string("Data.Float ") + fmt + " computes what the processor computes");
    std::cout << "  Data.Float " << fmt << ": " << checked << " operations, " << checked - wrong << " bit for bit as the processor\n";
}

void test_float() {
    std::string out;
    Compiled c = compile_module("Module FloatCheck.\nImport Data.Bin.\nImport Data.Z.\nImport Data.Float.\n", out);
    check(c.ok, "a module importing Data.Float");
    if (!c.ok) return;
    float_against_cpu<double, std::uint64_t>("binary64", c.env, 40);
    float_against_cpu<float, std::uint32_t>("binary32", c.env, 40);
}

/// The recursive definitions of the prelude compute what Coq computes (not so in the original)
void test_corrected() {
    Repl r(Paths::standard(), false);
    std::string out;
    Env env;
    std::string printed;
    Compiled c = compile_module("Module C.\n", printed);
    check(c.ok, "the prelude loads");
    auto value = [&](const std::string& src) {
        auto lexed = lex(src);
        auto p = parse_expression(layout(std::get<std::vector<Token>>(lexed)));
        return to_string(normalize(c.env, desugar_expression(p.expr, c.env)));
    };
    auto nat = [](int n) {
        std::string s = "Coq.nat.Zero";
        for (int i = 0; i < n; ++i) s = "(Coq.nat.Succ " + (i ? "(" + s + ")" : s) + ")";
        return s;
    };
    const std::string T = "Coq.bool.true", F = "Coq.bool.false";
    const std::vector<std::pair<std::string, std::string>> cases = {
        {"beq_nat 3 3", T}, {"beq_nat 2 3", F}, {"beq_nat 3 2", F}, {"leb 2 3", T}, {"leb 4 3", F}, {"leb 3 3", T},
        {"evenb 4", T}, {"evenb 5", F}, {"evenb 0", T}, {"minus 5 2", nat(3)}, {"minus 2 5", nat(0)},
        {"max 3 7", nat(7)}, {"max 7 3", nat(7)}, {"plus 2 3", nat(5)}, {"mult 3 2", nat(6)}};
    for (const auto& [e, want] : cases) {
        const std::string got = value(e);
        check(got == want, e + " = " + want + " (got " + got + ")");
    }
    // and the original's desugaring, as the original computes them
    options().original_desugaring = true;
    Compiled o = compile_module("Module O.\n", printed);
    {
        auto lexed = lex("beq_nat 3 3");
        auto p = parse_expression(layout(std::get<std::vector<Token>>(lexed)));
        check(to_string(normalize(o.env, desugar_expression(p.expr, o.env))) == F, "the original: beq_nat 3 3 = false");
    }
    options().original_desugaring = false;
}

// ---------------------------------------------------------------- the original's ExUnit tests

IndP nat_ind() {
    auto n = std::make_shared<Inductive>();
    n->name = "Nat";
    n->constrs = {{1, "Zero", var("Nat")}, {2, "Succ", pi("n", var("Nat"), var("Nat"))}};
    return n;
}

void test_typechecker() {
    const IndP nat = nat_ind();
    Env env;
    env.env.put("Nat", nat);
    // Type0 : Type1
    check(equal(env, infer(env, universe(0)), universe(1)), "universe consistency");
    // λ x -> f x == f
    Env eta = env.with_ctx("f", pi("x", universe(0), universe(0)));
    check(equal(eta, lam("x", universe(0), app(var("f"), var("x"))), var("f")), "eta-equality");
    // plus 2 1 == 3
    const T plus = fixpoint("plus", var("Any"),
                            lam("m", var("Nat"),
                                lam("n", var("Nat"),
                                    ind_elim(nat, pi("_", var("Nat"), var("Nat")),
                                             {var("m"), lam("k", var("Nat"), lam("ih", var("Nat"), constr(2, nat, {var("ih")})))},
                                             var("n")))));
    Env ep = env;
    ep.defs.put("plus", plus);
    ep.global_ctx.put("plus", var("Any"));
    const T zero = constr(1, nat, {}), one = constr(2, nat, {zero}), two = constr(2, nat, {one}), three = constr(2, nat, {two});
    const T e = app(app(var("plus"), two), one);
    check(equal(ep, normalize(ep, e), three), "plus evaluation");
    // the head reduction agrees
    HeadReduction h(ep);
    auto [hnf, steps] = h.evaluate(e);
    check(steps > 0 && equal(ep, hnf, three), "plus: the head normal form of the small steps");
    check(h.visit(std::make_shared<Term>(Term{e})), "plus: the reduction graph is finite");
    check(h.visited_nodes.size() == steps + 1, "plus: the reduction graph is the path of the steps");
}

// ---------------------------------------------------------------- tactics

void test_repl() {
    Repl r(Paths::standard(), false);
    std::string out;
    auto feed = [&](const std::string& l) {
        out.clear();
        r.line(l, out);
        return out;
    };
    // without the library: the numbers are still numbers
    check(feed("Theorem t : forall (A : Prop), A -> A.") == "Proof started for t\n", "a theorem starts a proof");
    check(r.prompt() == "Proof> ", "the proof prompt");
    check(feed("intro A") == "1 goals remaining.\n", "intro");
    check(feed("frobnicate") == "Error: :unknown_tactic\n", "an unknown tactic");
    check(feed("intro a") == "1 goals remaining.\n", "intro again");
    check(feed("Qed.") == "Error: Proof not finished. Remaining goals: 1\n", "Qed with goals left");
    check(feed("exact a") == "All goals solved!\n", "exact");
    check(feed("Qed.") == "Proof complete!\n", "Qed");
    const std::string printed = feed("Print t");
    check(printed.find("EVAL: (λ A : U-1 -> (λ a : A -> a))") != std::string::npos, "the proof term: " + printed);
    std::string ignored;
    check(!r.line(":q", ignored), ":q ends");
}

void test_failing_proof() {
    std::string out;
    const auto c = compile_module("Module Bad.\nInductive pnat := | PO | PS (n : pnat).\n"
                                  "Theorem bad : forall n : pnat, eq pnat n PO.\nProof.\nintro n.\nreflexivity.\nQed.\n",
                                  out);
    check(!c.ok, "a wrong proof fails");
    check(c.error.find("tactic_error") != std::string::npos, "with a tactic error: " + c.error);
    check(out.find("Tactic error in bad at 'reflexivity'") != std::string::npos, "and says where: " + out);
}

/// A name is defined once: redefining one of the prelude's, of an imported library module's, or one
/// of the module's own fails; two imported modules defining one name clash; and a module means the
/// same whoever imports it (it sees its own imports only)
void test_redefinition() {
    auto error_of = [](const std::string& src, const Paths& paths = Paths::standard()) {
        std::string out;
        const auto c = compile_module(src, out, paths);
        return c.ok ? std::string() : c.error;
    };
    auto has = [](const std::string& e, const std::string& what) { return e.find(what) != std::string::npos; };
    std::string e = error_of("Module R1.\nDefinition plus (n : nat) : nat := n.\n");
    check(has(e, "redefinition") && has(e, "Coq"), "redefining the prelude's plus fails: " + e);
    e = error_of("Module R2.\nDefinition f (n : nat) : nat := n.\nDefinition f (n : nat) : nat := Zero.\n");
    check(has(e, "redefinition") && has(e, "twice"), "defining f twice fails: " + e);
    e = error_of("Module R3.\nImport Data.Bin.\nDefinition bleb (n : nat) : nat := n.\n");
    check(has(e, "redefinition") && has(e, "Data.Bin"), "redefining a library module's name fails: " + e);
    e = error_of("Module R4.\nInductive nat : Set := | Zip : nat.\n");
    check(has(e, "redefinition"), "redefining a type of the prelude fails: " + e);
    check(error_of("Module R5.\nImport Data.Bin.\nImport Data.Z.\nImport Data.Float.\nDefinition mine (n : nat) : nat := n.\n").empty(),
          "the library's modules load together, with a new name");
    // two modules of one name: a clash; a module using a name it does not import: an error
    const fs::path tmp = fs::temp_directory_path() / ("christine-clash-" + std::to_string(::getpid()));
    fs::create_directories(tmp);
    auto write = [&](const std::string& name, const std::string& text) { std::ofstream(tmp / (name + ".christine")) << text; };
    write("ClashA", "Module ClashA.\nDefinition same (n : nat) : nat := n.\nDefinition helper (n : nat) : nat := Succ n.\n");
    write("ClashB", "Module ClashB.\nDefinition same (n : nat) : nat := Zero.\n");
    write("UsesHelper", "Module UsesHelper.\nDefinition twice (n : nat) : nat := helper (helper n).\n");
    Paths paths = Paths::standard();
    paths.dirs.insert(paths.dirs.begin(), tmp.string());
    e = error_of("Module R6.\nImport ClashA.\nImport ClashB.\n", paths);
    check(has(e, "name_clash") && has(e, "same"), "two imported modules defining one name clash: " + e);
    e = error_of("Module R7.\nImport ClashA.\nImport UsesHelper.\n", paths);
    check(!e.empty(), "a module using a name it does not import does not load, whatever its importer imported before");
    fs::remove_all(tmp);
}

// ---------------------------------------------------------------- the head reduction on the library

void test_head_reduction() {
    std::string out;
    Compiled c = compile_module("Module HR.\n", out);
    check(c.ok, "the library loads: " + c.error);
    std::string out2;
    Compiled s = compile_module(read(fs::path(dir) / "test/Test/W.christine"), out2);
    check(s.ok, "Test.W loads");
    int n = 0;
    for (const char* src : {"plus 2 3", "plus (Succ (Succ Zero)) (Succ Zero)", "mult 3 2", "beq_nat 3 3", "minus 5 2", "evenb 4"}) {
        auto lexed = lex(src);
        auto p = parse_expression(layout(std::get<std::vector<Token>>(lexed)));
        check(p.ok, std::string("parses ") + src);
        if (!p.ok) continue;
        const T e = desugar_expression(p.expr, c.env);
        HeadReduction h(c.env);
        auto [hnf, steps] = h.evaluate(e);
        check(steps > 0, std::string("steps for ") + src);
        check(equal(c.env, hnf, reduce(c.env, e)), std::string("convertible to reduce: ") + src + " ~> " + to_string(hnf));
        check(deep_equal(normalize(c.env, hnf), normalize(c.env, e)), std::string("same normal form: ") + src);
        ++n;
    }
    // test_W of Test.W: W-types through the eliminators
    {
        const T e = var("test_W");
        HeadReduction h(s.env);
        auto [hnf, steps] = h.evaluate(e);
        check(steps > 0, "test_W takes steps");
        check(deep_equal(normalize(s.env, hnf), normalize(s.env, e)), "test_W: the same normal form");
        check(equal(s.env, hnf, reduce(s.env, e)), "test_W: convertible to reduce");
    }
    check(n == 6, "six expressions");
}

}  // namespace

/// The prover of the IDE (à la Matita): a script stepped sentence by sentence -- the goals, the
/// locked region, a failing tactic stopping it, the proof so far as a While program with its holes
void test_prover() {
    const std::string script =
        "Module P.\n"
        "Definition two : nat := Succ (Succ Zero).\n"
        "Theorem plus_0_r : forall (n : nat), eq nat (plus n Zero) n.\n"
        "Proof.\n"
        "induction n.\n"
        " reflexivity.\n"
        " simpl. rewrite IHn. reflexivity.\n"
        "Qed.\n";
    const auto ss = sentences(script);
    check(ss.size() == 10, "ten sentences (" + std::to_string(ss.size()) + ")");
    check(ss[2].k == Sentence::K::theorem && ss[4].k == Sentence::K::tactic && ss[9].k == Sentence::K::qed, "their kinds");
    const ScriptState a = execute(script, 5);  // after induction n
    check(a.executed == 5 && a.proving == "plus_0_r" && a.goals.size() == 2, "induction: two goals");
    check(a.program.find("while (k1 < n)") != std::string::npos && a.program.find("…") != std::string::npos, "the proof so far: a loop, with holes");
    const ScriptState b = execute(script, 100);
    check(b.executed == 10 && !b.error_at && b.proving.empty(), "the whole script");
    bool closed = false;
    for (const auto& e : b.browser) closed = closed || (e.name == "plus_0_r" && e.status == "proved" && e.program.find("…") == std::string::npos);
    check(closed, "plus_0_r closed, its program without holes");
    std::string bad = script;
    bad.replace(bad.find(" reflexivity.\n"), 14, " discriminate.\n");
    const ScriptState c = execute(bad, 100);
    check(c.error_at && *c.error_at == 5 && c.executed == 5, "a tactic that does not apply stops there");
    const ScriptState d = execute(script, 9);
    check(d.executed == 9 && d.goals.empty() && d.proving == "plus_0_r", "no goal left before Qed");
}

int main(int argc, char** argv) {
    dir = argc > 1 ? argv[1] : "christine";
    with_big_stack([] {
        test_golden(true);
        test_golden(false);
        test_corrected();
        test_evaluator();
        with_big_stack([] { test_float(); });
        test_soundness();
        test_typechecker();
        test_repl();
        test_failing_proof();
        test_redefinition();
        test_head_reduction();
        test_prover();
    });
    if (failures) {
        std::cerr << failures << " failure(s)\n";
        return 1;
    }
    std::cout << "christine: all tests passed\n";
    return 0;
}
