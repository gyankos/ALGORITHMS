# Data: numbers, contracts, data types

[← the guide](README.md) · previous: [Architecture](architecture.md) · next: [Ontologies](ontologies.md)

**In short.** An `INTEGER` is a 64-bit integer and a `DOUBLE` a binary64, as in the generated C++, and the tool proves nothing overflows (`arithmetic exact;` for unbounded numbers); expressions are exact where they can be, and no function ever returns NaN or infinity. You state the ranges your inputs and variables must stay in; the tool proves they do, for every input, before anything runs. Structured values (a shape that is a circle or a rectangle, a pair of coordinates) have their own types, and you take them apart with `match`.

## Numbers and safe mathematics

Numbers form the tower ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ. Naturals, integers and rationals are exact and of
arbitrary precision; a number is kept in its most specific form (`6/3` is the natural 2), and
results stay exact while the true result is rational (`7/2`, `2^-3 = 1/8`, `sqrt(9/4) = 3/2`).
Otherwise they are reals.

Every mathematical function is **safe**: it never returns NaN or ±inf. Where it is undefined it
returns a safe value (the one Lean's Mathlib uses for its total functions) and flags the step
*inadmissible*. That is the run-time behaviour, so the generated code never crashes. Verification
is stricter, in three steps:

1. **Each function's real domain** is known: the table below.
2. **Each variable's interval** at each step is computed by the interval analysis, from the
   contracts (`requires`, the locations' bounds), narrowed by the tests on the way.
3. **Every application of a partial function is an obligation**: its arguments' intervals must lie
   within its domain (`atan2(dy, dx) within its domain`). One that cannot be proven makes the
   contracts *not all proven*, and the report names it (`atan2(0, 0) may occur`). In a run of
   the intents, a step that is inadmissible aborts that run, and the report gives the reason.

| Function | Undefined when | Safe value |
|---|---|---|
| `x / y`, `idiv(x, y)` | y = 0 | 0 |
| `mod(x, y)` | y = 0 | x |
| `sqrt(x)` | x < 0 | 0 |
| `log(x)` | x ≤ 0 | log\|x\|; 0 at 0 |
| `asin(x)`, `acos(x)` | \|x\| > 1 | ±π/2; 0 or π |
| `atan2(y, x)` | x = y = 0 | 0 |
| `exp`, `pow`, `*`, … | beyond the `double` range | ±1.797…e308 |

The full table, the tolerance rules and the interpreter are in the
[mdf library](../libraries/mdf.md#numbers-and-safe-mathematics).

## Machine numbers, by default

An `INTEGER` is a 64-bit two's-complement integer and a `DOUBLE` an IEEE-754 binary64, and **every
operation is the machine's, as in C++**. The verification, the simulation, the symbolic runs and the
generated C++ compute the same thing by construction: before any of them sees an expression, each
operation's conversion is made explicit in it (`spec/machine_ops.hpp`), with three functions of the
language — `int64(e)`, `binary64(e)` and `quot(a, b)` — that you may also write yourself.

* **The type of an operation** is that of its operands, as C++ types it: two `INTEGER`s give an
  `INTEGER`; an `INTEGER` with a `DOUBLE` gives a `DOUBLE`, the `INTEGER` converted first; `2` is an
  `INTEGER` literal and `2.0` or `0.1` a `DOUBLE` one (rounded to the nearest binary64, as the
  compiler rounds it). `sqrt`, `exp`, `pow`, `sin`, … are `DOUBLE` functions (C++'s `std::sqrt(int)`
  converts its argument); `abs`, `min`, `max`, `floor`, `idiv`, `mod`, … keep their operands' type.
* **An `INTEGER` operation** is exact when its result is within [−2⁶³, 2⁶³ − 1]; beyond — undefined
  behaviour in C++ — the step is **inadmissible**, the value saturated, and the generated code
  reports a runtime error. `/` between `INTEGER`s is C++'s: truncated toward zero, so `7 / 2 * 2`
  is 6.
* **A `DOUBLE` operation** is its exact result rounded once to the nearest binary64 (ties to
  even) — which is what IEEE 754 defines `+ − × / √` to be, so `0.1 + 0.2` is the binary64
  0.30000000000000004 —; the other functions are computed in double and rounded once. Beyond the
  largest finite value the step is inadmissible (never an infinity, never a NaN).
* **A store** converts as C++ converts: into an `INTEGER`, truncated toward zero; into a `DOUBLE`,
  rounded to the nearest binary64; the same range checks.
* **Comparisons** are exact, between the values so computed (an `INTEGER` compared with a `DOUBLE`
  is converted, as in C++).
* An operation with an **exact** operand — a variable of `arithmetic exact;`, a Christine value —
  is exact.

So **the contracts must prove that nothing overflows**, operation by operation: every store into an
`INTEGER` or a `DOUBLE`, and every operation inside an expression, is an obligation of the interval
analysis, beside the invariants (`unproven: Calc.run: no overflow of Calc.run.a*Calc.run.b` when
`min(a * b, 100)` multiplies two numbers up to 10¹⁰: the product overflows before `min` bounds it).
A counter needs a bound — `var frames : INTEGER = 0 in [0, 1000000];` and
`frames := min(frames + 1, 1000000);` — and a function whose result is stored needs one too: its
`ensures`, or what the analysis infers from its body (callees first). `0 in [0, inf)` is not enough
any more: that is the exact tower's range.

The symbolic runs (for every value of the parameters) convert the same way, by cases: an integer
expression within the range is kept, beyond it saturates; an integer within ±2⁵³ is a binary64
exactly; any other rounding is over-approximated by a fresh symbol, and the report says so.

`arithmetic exact;` asks for the exact tower instead: unbounded integers and rationals, as
before; numbers that grow without bound (Peano naturals from Christine, counters of a simulation
that runs for ever) are its use. A Christine function's natural is `Data.Nat` (unbounded) either
way, and the fields of the records generated from Christine's are exact too: where the program
stores one into an `INTEGER` of its own, that store is the one checked. At the boundary of a
Christine function, a number passed where `Data.Bin`'s `bin`, `Data.Z`'s `z` or `Data.Float`'s
`float` is expected becomes that value, and such a result becomes a number again
(`mdf::christine_value`, `mdf::number_value`), in the simulation and in the C++ alike.

The requirements are decided with machine data too (`orchestrate SPEC --requirements`; `--exact`
for the tower): see [Requirements](requirements.md).

## Contracts and invariants

A function's **contract** constrains its parameters, its result and its internal variables;
a location variable's **invariant** constrains it at every assignment:

```
location Arm { var heading : DOUBLE = 0 in [-4, 4]; }

function steer(dx : INTEGER, dy : INTEGER, n : INTEGER) -> DOUBLE
  requires dx in [-10, 10] exact;   // the interval an argument must lie in; exact: an exact number
  requires n in [1, 20] exact;
  ensures result in [-4, 4];        // the interval of the result
  bounds i in [0, 20];              // an interval a local must stay in
{ … }
```

Intervals have exact rational endpoints, open or closed, or ±∞: `[0, inf)`, `(-inf, 5]`,
`(1/2, 3)`. Contracts are **proven** by an abstract interpretation on intervals, which is the
Galois connection α(S) = [min S, max S], γ(I) = U ∩ I (see the [lattice](../libraries/lattice.md)
and [mdf](../libraries/mdf.md#interval-contracts) libraries). It is modular and
assume-guarantee: a call checks its arguments against the callee's `requires`, and assumes its
`ensures`. A call outside its callee's contract is refused, and the computation aborts.

The same `in` is a condition: `e in I` holds when `e` lies in γ(I), in a function's body as in
the [requirements](requirements.md).

**Intervals are not relational.** They do not know that two variables are related, so a test
`balance >= amount` does not bound `balance - amount`. Say what the test guarantees with `max`
or `min`, which is the identity under the test: `balance := max(balance - amount, 0)`. Write
`pow(x, 2)` rather than `x * x`, whose two operands the analysis does not know are equal.

## Use case: robotics

[`examples/guide/robot.orch`](../../examples/guide/robot.orch): a steering controller.

```
location Arm {
  var heading : DOUBLE = 0 in [-4, 4];       // radians: atan2 lies in [-pi, pi]
  var speed : DOUBLE = 0 in [0, 15];         // |(dx, dy)| for dx, dy in [-10, 10]
  var cycles : INTEGER = 0 in [0, inf) exact;
}
…
    while (i < n) {
      if (dx >= 1) { heading := atan2(dy, dx); }
      else { if (dx <= -1) { heading := atan2(dy, dx); }
             else { … ±pi/2 on the axis, 0 at the origin … } }
      speed := min(sqrt(pow(dx, 2) + pow(dy, 2)), 15);
      …
```

* `atan2(dy, dx)` is undefined at the origin, and `dx`, `dy` range over `[-10, 10]`: applied
  directly, its domain obligation is not proven (`atan2(0, 0) may occur`). The controller
  decides the origin itself and applies `atan2` only where `dx >= 1` or `dx <= -1`, giving ±π/2
  on the axis `dx = 0`. The `idle` client (0, 0) answers 0. The analysis is on intervals,
  one variable at a time: it cannot exclude the single point (0, 0), and it cannot narrow
  `dx != 0`. Each guard is therefore an interval with closed integer bounds.
* The actuator limits are the invariants of `Arm`'s variables, proven for every input of the
  contract. Inexact results are rounded outward, so a bound exactly at the edge (π) cannot be
  proven: leave a little room, as `[-4, 4]` does.
* The control loop is a counter loop, so its cost is certified: `5·max(0, n) + 20` steps,
  O(n), 120 at worst over the contract (see [Costs](costs.md)).

A property over a real-valued result (`always { Arm.speed in [0, 15] }`) is not needed here: the
invariant already proves it. The [parametric verification](verification.md) keeps a real result
as an unknown, so such a property could not be decided there for every input.

## Data types: tagged unions and tuples

Structured values are declared as types:

```
type Shape = circle(INTEGER) | rect(INTEGER, INTEGER) | empty;   // a tagged union
type Point = (INTEGER * INTEGER);                                 // a tuple
```

They can be used for the variables of locations, the locals, parameters and results of
functions, and the fields of ontologies:

| Syntax | Meaning |
|---|---|
| `Shape.circle(3)`, `Shape.empty` | a constructed value (its tag is `Shape.circle`) |
| `(w, h)`, `()` | a tuple, the unit |
| `p.0`, `p.1` | a projection (from 0) |
| `s is Shape.rect` | a tag test |
| `match s { Shape.circle(r) => { … } Shape.rect(x, y) => { … } _ => { … } }` | a case analysis: the fields bound to locals |
| `unreachable;` | a case that cannot happen |
| `var last : Shape = Shape.empty;` | a location variable with a structured initial value |

```
type Shape = circle(INTEGER) | rect(INTEGER, INTEGER) | empty;
type Point = (INTEGER * INTEGER);
ontology "Drawing" { concept "Item" { "Form": Shape "Origin": Point "Colour": INTEGER } }
location Canvas { var last : Shape = Shape.empty; }
service Geometry at Canvas ontology "Drawing" {
  record item : "Item";
  local s : Shape;
  local a : INTEGER;
  function area(k : INTEGER, w : INTEGER, h : INTEGER) -> INTEGER
    requires k in [0, 2] exact; requires w in [1, 10] exact; requires h in [1, 10] exact;
  {
    s := call Geometry.make(k, w, h);
    item.Form := s;
    match s {
      Shape.circle(r) => { a := 3 * r * r; }
      Shape.rect(x, y) => { a := x * y; }
      _ => { a := 0; }
    }
    if (s is Shape.empty) { last := last; } else { last := s; }
    return a;
  }
  …
}
```

(The whole example is [`examples/specs/data_types.orch`](../../examples/specs/data_types.orch).)

* `match` is an if-chain of tag tests; each arm binds the constructor's fields to locals.
* Each construction, projection and tag test is **one step**.
* **Arithmetic on a data value is refused** where it is written (`3 * s`: "not a number: match on
  it, or project a field"), and so is a constructor a type does not have (`Shape.square`).
* Comparison is structural: `s == Shape.rect(3, 4)`.
* An ontology field of a data type is an opaque value to the alignment, and a structured value
  in the records.
* The verification keeps tags and projections exact: the symbolic registry knows which
  constructor a variable holds and what its fields are.
* The general inductive types of a Christine module (`list`, `tree`, …) are data types too, and
  converted at the boundary when a Christine function is called (see [Christine](christine.md)).

In the CAF project the values are the runtime's `Number`s, with their tags as strings
(`orch::make`, `proj`, `is`, `unreachable`).
