// formallogic -- interval contracts for While programs: static verification by
// abstract interpretation, and guarded execution.
// GNU GPL v3 or later (see COPYING).
//
// A Contract states
//   * inputs:  for each input variable, the interval its initial value must lie in
//              (open or closed ends, ±∞), optionally requiring an exact number;
//   * bounds:  for other variables, the interval they must stay in: every value
//              assigned to them must lie in it.
//
// verify() runs an interval abstract interpretation (a non-relational store
// abstraction built on the Galois connection of mdf/interval.hpp, with widening /
// narrowing from include/lattice) from the input intervals.  Branch and loop
// conditions narrow the intervals of the variables they compare.  For every
// assignment to a bounded variable it reports whether the computed interval is
// included in the bound (proven) or not; it also warns about every operation
// that might be inadmissible, or read a variable before it is assigned, when
// the inputs satisfy the contract.  The analysis is sound: if the obligation of
// an assignment is proven, no run from inputs satisfying the contract assigns a
// value outside the bound there.
//
// guarded_run():
//   1. aborts before running if the store does not satisfy the inputs (missing,
//      outside its interval — checked exactly —, not exact when required, or a
//      variable that is not an input);
//   2. runs without runtime checks if verify() proved every bound;
//   3. otherwise refuses to run (OnUnproven::refuse), or runs with a monitor that
//      aborts at the first assignment outside its bound (OnUnproven::monitor).
#pragma once

#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "mdf/eval.hpp"
#include "mdf/interval.hpp"

namespace mdf::absint {

/// What is known about one variable at a program point.
struct VarState {
    Interval range;          ///< its values, when it has been assigned
    bool exact = true;       ///< all of them are exact numbers
    bool maybe_unset = true; ///< it may not have been assigned yet (a read then gives 0)
    friend bool operator==(const VarState&, const VarState&) = default;
};

/// An abstract store: unreachable (⊥), or a VarState per variable (absent = never assigned).
class AbsStore {
public:
    static AbsStore unreachable() { return AbsStore(); }
    static AbsStore start() {
        AbsStore s;
        s.reachable_ = true;
        return s;
    }

    bool reachable() const noexcept { return reachable_; }
    VarState get(nat x) const;
    void set(nat x, VarState v) { vars_[x] = std::move(v); }
    const std::map<nat, VarState>& vars() const noexcept { return vars_; }

    bool leq(const AbsStore& o) const;
    AbsStore join(const AbsStore& o) const;
    AbsStore meet(const AbsStore& o) const;
    AbsStore widen(const AbsStore& next) const;
    AbsStore narrow(const AbsStore& next) const;
    std::string to_string() const;  ///< "{x1 ∈ [0, 1], x2 ∈ (-∞, 3) (maybe unset)}" or "⊥"
    friend bool operator==(const AbsStore&, const AbsStore&) = default;

private:
    AbsStore() = default;
    template <class F>
    AbsStore combine(const AbsStore& o, F f) const;
    bool reachable_ = false;
    std::map<nat, VarState> vars_;
};

/// The lattice of abstract stores over a fixed set of variables (for include/lattice).
struct AbsStoreLattice {
    using value_type = AbsStore;
    std::set<nat> variables;
    bool leq(const AbsStore& a, const AbsStore& b) const { return a.leq(b); }
    AbsStore join(const AbsStore& a, const AbsStore& b) const { return a.join(b); }
    AbsStore meet(const AbsStore& a, const AbsStore& b) const { return a.meet(b); }
    AbsStore bottom() const { return AbsStore::unreachable(); }
    AbsStore top() const;
};

struct InputSpec {
    Interval range;
    bool exact_only = false;  ///< the value must be an exact number (Nat, Int, Rat)
};

struct Contract {
    std::map<nat, InputSpec> inputs;
    std::map<nat, Interval> bounds;

    Contract& input(nat x, Interval range, bool exact_only = false) {
        inputs[x] = InputSpec{std::move(range), exact_only};
        return *this;
    }
    Contract& bound(nat x, Interval range) {
        bounds[x] = std::move(range);
        return *this;
    }
};

/// One assignment to a bounded variable.
struct Obligation {
    nat label = 0;
    nat var = 0;
    Interval required;
    Interval computed;  ///< over-approximation of the values assigned there
    bool proven = false;
};

struct VerificationReport {
    bool verified = true;                               ///< every obligation proven
    std::vector<Obligation> obligations;                ///< by label
    std::vector<std::pair<nat, std::string>> warnings;  ///< (label, possible inadmissible operation / unset read)
    /// every machine conversion of an operation (int64(e), binary64(e): spec/machine_ops.hpp): e
    /// must be within the machine's range, or the operation overflows (C++'s undefined behaviour);
    /// each with the operation's source.  Part of `verified`.
    std::vector<std::pair<Obligation, std::string>> operations;
    /// every application of a partial function (/, idiv, mod, pow, sqrt, root, log, tan, asin,
    /// acos, atan2, acosh, atanh, Γ, quot, …): its arguments, as the interval analysis bounds them,
    /// within the function's real domain -- else the step may be inadmissible (its safe value at run
    /// time, an abort at verification).  Part of `verified`.
    struct Domain {
        nat label = 0;
        std::string source;  ///< the application
        std::string why;     ///< what may fall outside the domain ("" when proven)
        bool proven = true;
    };
    std::vector<Domain> domains;
    std::map<nat, AbsStore> before;                     ///< the abstract store before each block (by label)
    AbsStore final_store = AbsStore::unreachable();     ///< after the program
    std::string to_string() const;
};

/// Static verification of the contract.
VerificationReport verify(const Program& p, const Contract& c, const MathConfig& cfg = {});

/// The abstract value of an expression in an abstract store (warnings appended if given).
AbsVal abstract_eval(const Expr& e, const AbsStore& s, const MathConfig& cfg = {},
                     std::vector<std::string>* warnings = nullptr);

/// The stores of s in which b evaluates to `truth` (the abstract test: a sound filter, unreachable
/// when no concrete store of s makes b so).
AbsStore assume(const BExpr& b, bool truth, const AbsStore& s, const MathConfig& cfg = {});

enum class OnUnproven { refuse, monitor };

struct GuardedRun {
    enum class Status { completed, precondition_violated, refused, bound_violated, out_of_fuel };
    Status status = Status::completed;
    std::string message;
    bool runtime_checks = false;  ///< the monitor was active (some bound was not proven)
    Execution execution;
    VerificationReport report;
};

const char* status_name(GuardedRun::Status s) noexcept;

/// The violations of the contract's inputs by a store (empty if it satisfies them).
std::vector<std::string> precondition_violations(const Contract& c, const Store& s);

GuardedRun guarded_run(const Program& p, const Contract& c, const Store& inputs,
                       OnUnproven policy = OnUnproven::monitor, RunOptions opt = {});

}  // namespace mdf::absint
