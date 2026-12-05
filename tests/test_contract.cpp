// Tests of the interval domain (mdf/interval.hpp) and of contracts (mdf/contract.hpp):
// lattice and Galois laws, soundness of every abstract function and of test
// refinement by random sampling, verification examples, guarded runs, and
// soundness of verify() against concrete runs.
#include <iostream>
#include <random>
#include <string>

#include "lattice/lattice.hpp"
#include "mdf/contract.hpp"
#include "mdf/mdf.hpp"

using namespace mdf;
using namespace mdf::absint;

namespace {

int failures = 0;
int checks = 0;
int rounds_scale = 6;  // 1 with the argument "quick" (e.g. under sanitizers)

void check(bool ok, const std::string& what) {
    ++checks;
    if (!ok) {
        ++failures;
        std::cerr << "FAIL " << what << '\n';
    }
}

Rational Q(long long n, long long d = 1) { return Rational(BigInt(n), BigInt(d)); }

std::vector<Interval> sample_intervals() {
    return {Interval::empty(),
            Interval::top(),
            Interval::point(Q(0)),
            Interval::closed(Q(-1), Q(1)),
            Interval::open(Q(-1), Q(1)),
            Interval::closed_open(Q(0), Q(1, 2)),
            Interval::open_closed(Q(1, 2), Q(3)),
            Interval::at_least(Q(0)),
            Interval::at_least(Q(0), true),
            Interval::at_most(Q(5)),
            Interval::at_most(Q(-1, 3), true),
            Interval::closed(Q(2), Q(3))};
}

void test_interval_lattice() {
    check(Interval::closed_open(Q(0), Q(1)).to_string() == "[0, 1)", "to_string [0, 1)");
    check(Interval::at_least(Q(1, 2), true).to_string() == "(1/2, +∞)", "to_string (1/2, +∞)");
    check(Interval::open(Q(1), Q(1)).is_empty() && Interval::closed(Q(1), Q(0)).is_empty(), "empty intervals");
    check(Interval::open(Q(0), Q(1)).contains(Number(Rational(Q(1, 2)))) && !Interval::open(Q(0), Q(1)).contains(Number(0)),
          "open endpoints are excluded");
    check(Interval::closed(Q(0), Q(1)).contains(Number::real(1.0)) && !Interval::closed(Q(0), Q(1)).contains(Number::real(1.0000000000000002)),
          "reals are checked exactly");
    check(Interval::open(Q(0), Q(1)).join(Interval::point(Q(1))) == Interval::open_closed(Q(0), Q(1)), "join closes an end");
    check(Interval::closed(Q(0), Q(2)).meet(Interval::open(Q(1), Q(5))) == Interval::open_closed(Q(1), Q(2)), "meet");
    check(Interval::closed(Q(0), Q(1)).widen(Interval::closed(Q(0), Q(2))) == Interval::at_least(Q(0)), "widening");
    check(Interval::at_least(Q(0)).narrow(Interval::closed(Q(0), Q(10))) == Interval::closed(Q(0), Q(10)), "narrowing");
    const auto xs = sample_intervals();
    check(lattice::check_lattice(IntervalLattice{}, xs).ok, "intervals form a lattice (on samples)");

    // α ⊣ γ between ℘(U) and intervals
    const std::set<Rational> U{Q(-1), Q(0), Q(1, 2), Q(1), Q(3)};
    const auto g = interval_connection(U);
    const auto r = lattice::check_galois(g, g.p_lattice.elements(), xs);
    check(r.ok(), "interval Galois connection:\n" + r.summary());
    check(!lattice::check_insertion(g, xs).ok, "…but not an insertion over a finite U (many intervals, same γ)");
    check(g.closure({Q(-1), Q(1)}) == std::set<Rational>{Q(-1), Q(0), Q(1, 2), Q(1)}, "γα({-1, 1}) fills the gaps");
}

// ------------------------------------------------------------------- soundness by sampling
std::mt19937_64 rng(20261201);

/// A random interval with endpoints in {-10, …, 10}/4, open/closed, sometimes infinite.
Interval random_interval() {
    std::uniform_int_distribution<int> v(-40, 40), coin(0, 5);
    int a = v(rng), b = v(rng);
    if (a > b) std::swap(a, b);
    const Bound lo = coin(rng) == 0 ? Bound::minus_infinity() : (coin(rng) < 2 ? Bound::open_at(Q(a, 4)) : Bound::closed(Q(a, 4)));
    const Bound hi = coin(rng) == 0 ? Bound::plus_infinity() : (coin(rng) < 2 ? Bound::open_at(Q(b, 4)) : Bound::closed(Q(b, 4)));
    return Interval(lo, hi);
}

/// Values in the interval: endpoints (if closed), nearby and interior points, exact or as doubles.
std::vector<Number> samples_in(const Interval& i, bool exact) {
    std::vector<Rational> cand;
    const Rational lo = i.lo().finite() ? i.lo().value : Q(-1000);
    const Rational hi = i.hi().finite() ? i.hi().value : Q(1000);
    for (int k = 0; k <= 8; ++k) cand.push_back(lo + (hi - lo) * Q(k, 8));
    for (const Rational& special : {Q(0), Q(1), Q(-1), Q(1, 1000000), Q(-1, 1000000), Q(1, 2), Q(2)}) cand.push_back(special);
    std::vector<Number> out;
    for (const Rational& q : cand) {
        if (!i.contains(q)) continue;
        if (exact) out.emplace_back(q);
        else {
            const double d = q.to_double();
            if (i.contains(*Rational::from_double(d))) out.push_back(Number::real(d));
        }
    }
    return out;
}

void test_abstract_functions_sound() {
    int bad = 0, tried = 0;
    std::string first;
    for (Fn f : all_fns()) {
        for (int round = 0; round < 5 * rounds_scale; ++round) {
            std::vector<AbsVal> args;
            std::vector<std::vector<Number>> vals;
            for (int k = 0; k < fn_arity(f); ++k) {
                const bool exact = rng() % 2;
                Interval I = random_interval();
                if (k == 1 && (f == Fn::root || f == Fn::pow) && rng() % 2) I = Interval::point(Q(static_cast<long long>(rng() % 5) - 1));
                args.push_back({I, exact});
                vals.push_back(samples_in(I, exact));
            }
            const AbsVal r = abstract_apply(f, args);
            auto test = [&](const std::vector<Number>& xs) {
                ++tried;
                const Safe s = apply(f, xs);
                const bool in = r.range.contains(s.value);
                const bool ex = !r.exact || s.value.is_exact();
                if (!in || !ex) {
                    ++bad;
                    if (first.empty()) {
                        first = std::string(fn_name(f)) + "(";
                        for (std::size_t k = 0; k < xs.size(); ++k) first += (k ? ", " : "") + xs[k].to_string() + " in " + args[k].range.to_string();
                        first += ") = " + s.value.to_string() + " not in " + r.range.to_string() + (in ? " (exactness)" : "");
                    }
                }
            };
            if (vals.size() == 1)
                for (const auto& x : vals[0]) test({x});
            else
                for (const auto& x : vals[0])
                    for (const auto& y : vals[1]) test({x, y});
        }
    }
    check(bad == 0, "abstract functions are sound on " + std::to_string(tried) + " samples; first failure: " + first);
    check(tried > 1500 * rounds_scale, "enough samples: " + std::to_string(tried));

    // poles of tan near pi/2 (inexact)
    const AbsVal near_pole{Interval::closed(*Rational::from_double(1.5), *Rational::from_double(1.6)), false};
    check(abstract_apply(Fn::tan, {near_pole}).range.is_top(), "tan over an interval containing pi/2 is ⊤");
    const AbsVal no_pole{Interval::closed(Q(0), Q(1)), true};
    const Interval t = abstract_apply(Fn::tan, {no_pole}).range;
    check(t.lo().finite() && t.hi().finite() && t.contains(Number::real(std::tan(1.0))), "tan over [0, 1] is bounded");
}

void test_refine_sound() {
    int bad = 0, tried = 0;
    const Rop ops[] = {Rop::Le, Rop::Lt, Rop::Ge, Rop::Gt, Rop::Eq, Rop::Ne};
    for (int round = 0; round < 33 * rounds_scale; ++round) {
        const bool ex = rng() % 2, ey = rng() % 2;
        const AbsVal X{random_interval(), ex}, Y{random_interval(), ey};
        for (Rop op : ops) {
            const Interval R = refine(X, op, Y);
            for (const Number& x : samples_in(X.range, ex))
                for (const Number& y : samples_in(Y.range, ey)) {
                    ++tried;
                    if (rop_holds(op, compare_tolerant(x, y)) && !R.contains(x)) ++bad;
                }
        }
    }
    check(bad == 0, "refine is sound on " + std::to_string(tried) + " samples (" + std::to_string(bad) + " bad)");
}

// ------------------------------------------------------------------- contracts
const Expr x1 = Var(1), x2 = Var(2), x3 = Var(3), x4 = Var(4);

void test_verification() {
    {
        // x1 ∈ [0, 100]; x2 := sqrt(x1); x3 := x2 / 10   — x2 ∈ [0, 10], x3 ∈ [0, 1] (up to rounding)
        const Program p(assign(2, sqrt(x1)) >> assign(3, x2 / Int(10)));
        Contract c;
        c.input(1, Interval::closed(Q(0), Q(100))).bound(2, Interval::closed(Q(0), Q(11))).bound(3, Interval::closed(Q(0), Q(2)));
        const auto r = verify(p, c);
        check(r.verified && r.warnings.empty(), "sqrt / 10 verified, no warnings:\n" + r.to_string());
    }
    {
        // exact loop: x1 ∈ [0, 100] exact; x2 := 0; while x2 < x1 do x2 := x2 + 1
        const Program p(assign(2, Int(0)) >> While(lt(x2, x1), assign(2, x2 + Int(1))));
        Contract c;
        c.input(1, Interval::closed(Q(0), Q(100)), true).bound(2, Interval::closed_open(Q(0), Q(101)));
        const auto r = verify(p, c);
        check(r.verified, "counting loop verified (x2 ∈ [0, 101)):\n" + r.to_string());
        Contract tight = c;
        tight.bound(2, Interval::closed(Q(0), Q(99)));
        check(!verify(p, tight).verified, "a bound that does not hold ([0, 99]) is not proven");
    }
    {
        // x1 ∈ [-1, 1]; x2 := sqrt(x1); x3 := 1 / x1  — warnings, x3 unbounded
        const Program p(assign(2, sqrt(x1)) >> assign(3, Int(1) / x1));
        Contract c;
        c.input(1, Interval::closed(Q(-1), Q(1))).bound(3, Interval::closed(Q(-10), Q(10)));
        const auto r = verify(p, c);
        check(!r.verified, "1/x1 over [-1, 1] is not bounded");
        check(r.warnings.size() == 2, "warnings for sqrt of a negative and division by zero:\n" + r.to_string());
    }
    {
        // open inputs: x1 ∈ (0, +∞); x2 := log(x1); x3 := exp(-x1) ∈ [0, 1.5]
        const Program p(assign(2, log(x1)) >> assign(3, exp(-x1)));
        Contract c;
        c.input(1, Interval::at_least(Q(0), true)).bound(3, Interval::closed(Q(0), Q(3, 2)));
        const auto r = verify(p, c);
        check(r.verified && r.warnings.empty(), "log over (0, +∞) needs no warning; exp(-x1) ∈ [0, 3/2]:\n" + r.to_string());
    }
    {
        // a branch narrows: x1 ∈ [-5, 5]; if x1 >= 0 then x2 := sqrt(x1) else x2 := sqrt(-x1)
        const Program p(se(x1 >= Int(0), assign(2, sqrt(x1)), assign(2, sqrt(-x1))));
        Contract c;
        c.input(1, Interval::closed(Q(-5), Q(5)), true).bound(2, Interval::closed(Q(0), Q(3)));
        const auto r = verify(p, c);
        check(r.verified && r.warnings.empty(), "exact inputs: branches narrow x1, no sqrt of a negative:\n" + r.to_string());
        // with real inputs, x1 >= 0 also holds for x1 just below 0 (down to -1e-12, the comparison's
        // tolerance), where sqrt snaps to 0 (the same tolerance): each sqrt within its domain, proven
        Contract real = c;
        real.input(1, Interval::closed(Q(-5), Q(5)));
        const auto rr = verify(p, real);
        check(rr.verified && rr.warnings.empty() && rr.domains.size() == 2, "real inputs: verified, the domains proven:\n" + rr.to_string());
        // a partial function applied where its domain is not proven: the contracts are not verified
        const Program q(assign(2, sqrt(x1)));
        Contract open = c;
        open.bound(2, Interval::closed(Q(0), Q(3)));
        const auto rq = verify(q, open);
        check(!rq.verified && rq.domains.size() == 1 && !rq.domains[0].proven, "sqrt over [-5, 5]: its domain not proven:\n" + rq.to_string());
    }
    {
        // uninitialised reads are reported
        const Program p(assign(2, x1 + x3));
        Contract c;
        c.input(1, Interval::top());
        check(verify(p, c).warnings.size() == 1, "reading x3 before assignment is reported");
    }
}

void test_guarded_runs() {
    const Program safe(assign(2, sqrt(x1)) >> assign(3, x2 / Int(10)));
    Contract c;
    c.input(1, Interval::closed(Q(0), Q(100))).bound(3, Interval::closed(Q(0), Q(2)));
    {
        const auto g = guarded_run(safe, c, {{1, Number(49)}});
        check(g.status == GuardedRun::Status::completed && !g.runtime_checks && g.execution.store.at(3) == Number(Rational(Q(7, 10))),
              "verified: runs without runtime checks");
    }
    {
        const auto g = guarded_run(safe, c, {{1, Number(-5)}});
        check(g.status == GuardedRun::Status::precondition_violated && g.execution.steps == 0,
              "input outside its interval: aborted before running (" + g.message + ")");
        check(guarded_run(safe, c, {}).status == GuardedRun::Status::precondition_violated, "missing input: aborted");
        check(guarded_run(safe, c, {{1, Number(4)}, {7, Number(0)}}).status == GuardedRun::Status::precondition_violated,
              "a variable that is not an input: aborted");
        Contract exact = c;
        exact.input(1, Interval::closed(Q(0), Q(100)), true);
        check(guarded_run(safe, exact, {{1, Number::real(4.0)}}).status == GuardedRun::Status::precondition_violated,
              "a real where an exact number is required: aborted");
        check(guarded_run(safe, c, {{1, Number::real(100.00000000000001)}}).status == GuardedRun::Status::precondition_violated,
              "the input check is exact: 100.00000000000001 ∉ [0, 100]");
    }
    const Program unsafe(assign(3, Int(1) / x1));
    Contract u;
    u.input(1, Interval::closed(Q(-1), Q(1))).bound(3, Interval::closed(Q(-10), Q(10)));
    {
        const auto g = guarded_run(unsafe, u, {{1, Number(Rational(Q(1, 2)))}});
        check(g.status == GuardedRun::Status::completed && g.runtime_checks, "unproven: monitored run within bounds completes");
        const auto h = guarded_run(unsafe, u, {{1, Number(Rational(Q(1, 20)))}});
        check(h.status == GuardedRun::Status::bound_violated && h.message == "label 0: x3 = 20 ∉ [-10, 10]",
              "monitored run aborts at the violating assignment: " + h.message);
        const auto k = guarded_run(unsafe, u, {{1, Number(Rational(Q(1, 2)))}}, OnUnproven::refuse);
        check(k.status == GuardedRun::Status::refused && k.execution.steps == 0, "policy refuse: not run");
    }
}

void test_verify_sound_on_runs() {
    // Every assigned value lies in the interval verify() computed for that assignment.
    std::vector<std::pair<Program, Contract>> cases;
    auto all_top = [](Contract c) {
        for (nat x = 1; x <= 6; ++x)
            if (!c.inputs.count(x)) c.bound(x, Interval::top());
        return c;
    };
    cases.emplace_back(Program(assign(2, sqrt(x1)) >> assign(3, x2 / Int(10)) >> assign(4, log(x1 + Int(1)))),
                       all_top(Contract().input(1, Interval::closed(Q(0), Q(100)))));
    cases.emplace_back(Program(assign(2, Int(0)) >> While(lt(x2, x1), assign(2, x2 + Rat(1, 3)) >> assign(3, x2 * x2))),
                       all_top(Contract().input(1, Interval::closed(Q(0), Q(10)))));
    cases.emplace_back(Program(se(ge(x1, Real(0.5)), assign(2, asin(x1)) >> assign(3, Int(1) / (x1 - Real(0.5))),
                                  assign(2, acos(x1 * Int(3))) >> assign(3, tan(x1)))),
                       all_top(Contract().input(1, Interval::closed(Q(-1), Q(1)))));
    cases.emplace_back(Program(assign(2, Real(1)) >> While(gt(x1, Real(1e-3)), assign(1, x1 / Int(2)) >> assign(2, x2 * Real(1.5)))),
                       all_top(Contract().input(1, Interval::open_closed(Q(0), Q(1000)))));
    int bad = 0, runs = 0;
    for (const auto& [p, c] : cases) {
        const auto r = verify(p, c);
        const auto& in = c.inputs.begin()->second.range;
        for (const Number& v : samples_in(in, true))
            for (const Number& x : {v, Number::real(v.to_double())}) {
                if (!in.contains(x)) continue;
                RunOptions opt;
                opt.fuel = 100000;
                opt.on_assign = [&](nat label, nat var, const Number& val) -> std::optional<std::string> {
                    for (const auto& o : r.obligations)
                        if (o.label == label && o.var == var && !o.computed.contains(val)) ++bad;
                    return std::nullopt;
                };
                run(p, {{1, x}}, opt);
                ++runs;
            }
    }
    check(bad == 0 && runs > 30, "verify() over-approximates every run (" + std::to_string(runs) + " runs, " +
                                     std::to_string(bad) + " values outside)");
}

}  // namespace

int main(int argc, char** argv) {
    if (argc > 1 && std::string(argv[1]) == "quick") rounds_scale = 1;
    test_interval_lattice();
    test_abstract_functions_sound();
    test_refine_sound();
    test_verification();
    test_guarded_runs();
    test_verify_sound_on_runs();
    std::cout << checks - failures << '/' << checks << " interval/contract checks passed\n";
    return failures == 0 ? 0 : 1;
}
