// formallogic -- the machine semantics of each operation: an expression as the generated C++
// computes it.
//
// With `arithmetic machine;` (the default) an INTEGER is a 64-bit two's-complement integer and a
// DOUBLE an IEEE-754 binary64, and every operation is the machine's, as in C++: the type of each
// operation is that of its operands (an INTEGER with a DOUBLE: the INTEGER converted to binary64;
// an integer literal is an INTEGER, a literal with a decimal point a DOUBLE), and
//
//   * an INTEGER operation (+ - * neg abs min max idiv mod …) is exact if its result is within
//     [-2^63, 2^63 - 1] -- int64(·) checks it; beyond, C++'s undefined behaviour, the step is
//     inadmissible --, and `/` between INTEGERs is C++'s: truncated toward zero (quot);
//   * a DOUBLE operation (+ - * / sqrt) is the exact result rounded once to the nearest binary64
//     (binary64(·)), which is what IEEE 754 defines them to be; the other functions (sin, exp, pow,
//     …) are computed in double and rounded once to binary64; beyond the largest finite double the
//     step is inadmissible (safe mathematics has no infinity);
//   * an operation with an exact operand (a register of `arithmetic exact;`, a Christine value, a
//     record field of a Christine type) is exact, the tower's.
//
// typed() makes all of this explicit in the expression, with the functions int64, binary64 and
// quot of mdf/safe_math.hpp, so that every consumer -- the simulation, the interval analysis, the
// symbolic runs, the generated C++ -- computes the same thing by construction.  A store converts
// to its register's kind anyway, so the outermost conversion is left to the store when they agree.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <functional>
#include <optional>

#include "spec/spec.hpp"

namespace spec::machine {

enum class Kind { exact, int64, binary64 };

/// The kind of a variable named in the expression (a register): exact when it is not a machine one.
using KindOf = std::function<Kind(const Target&)>;

/// e with every operation's machine conversion explicit; `store`: the kind of the register it is
/// stored into, if any (its conversion is the store's).
Expr typed(const Expr& e, const KindOf& kind_of, std::optional<Kind> store = std::nullopt);
/// c with each comparison's sides typed, and converted as C++ converts them (an INTEGER compared
/// with a DOUBLE is converted to binary64); the comparison itself is exact.
Cond typed(const Cond& c, const KindOf& kind_of);

}  // namespace spec::machine
