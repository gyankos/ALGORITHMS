// formallogic -- an interpreter for the (extended) While language.
// GNU GPL v3 or later (see COPYING).
//
// The Matita library only analyses programs; this evaluates them, over the
// numeric tower ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ of mdf/numeric.hpp with the safe functions of
// mdf/safe_math.hpp.  Nothing ever yields NaN or ±inf: an operation that is
// not defined at its arguments returns its safe value and admissible = 0, and
// the flag of an expression is 1 only if every operation in it was admissible.
// Reading a variable that was never assigned is also inadmissible (value 0).
#pragma once

#include <cstddef>
#include <functional>
#include <optional>
#include <map>
#include <string>
#include <vector>

#include "mdf/program.hpp"
#include "mdf/safe_math.hpp"

namespace mdf {

/// A program state: variable → value.
using Store = std::map<nat, Number>;

/// An inadmissible step.
struct Diagnostic {
    nat label = 0;        ///< block label (0 for a standalone expression)
    nat step = 0;         ///< number of the block execution (1-based) in a run, 0 for a standalone expression
    std::string message;  ///< "sqrt(x1) with x1 = -4: square root of a negative number: not a real number"
};

/// The value of an expression (Safe: value + admissible + first reason).
Safe eval(const Expr& e, const Store& s, const MathConfig& cfg = {}, std::vector<Diagnostic>* diagnostics = nullptr);

struct SafeBool {
    bool value = false;
    int admissible = 1;
    std::string reason;
};
/// The value of a test; comparisons are numeric across kinds (1/2 <= 0.5 holds).
SafeBool eval(const BExpr& b, const Store& s, const MathConfig& cfg = {}, std::vector<Diagnostic>* diagnostics = nullptr);

struct Execution {
    Store store;                  ///< final (or last) state
    int admissible = 1;           ///< 1 iff every evaluated operation was admissible
    bool terminated = true;       ///< false if the step budget ran out
    nat steps = 0;                ///< blocks executed (assignments, skips, tests)
    nat inadmissible_steps = 0;   ///< blocks whose evaluation had at least one inadmissible operation
    bool aborted = false;         ///< stopped by RunOptions::on_assign
    std::string abort_reason;
    std::vector<Diagnostic> diagnostics;  ///< at most max_diagnostics, in order
};

struct RunOptions {
    nat fuel = 1000000;              ///< maximum number of blocks executed
    std::size_t max_diagnostics = 100;
    MathConfig math;
    /// Called after every assignment; returning a message aborts the run (Execution::aborted).
    std::function<std::optional<std::string>(nat label, nat var, const Number& value)> on_assign;
};

/// Run a program from `initial`.
Execution run(const Program& p, Store initial = {}, const RunOptions& opt = {});

}  // namespace mdf
