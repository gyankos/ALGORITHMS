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
*inadmissible*:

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

An `INTEGER` is a 64-bit two's-complement integer and a `DOUBLE` an IEEE-754 binary64, as the
generated C++ holds them; the verification, the simulation and the C++ agree on every value
(`mdf::to_machine`, used by all three). Expressions are computed exactly; a value is converted when
it is stored:

* into an `INTEGER`: truncated toward zero (C++'s conversion, and its integer division); beyond
  [−2⁶³, 2⁶³ − 1] — undefined behaviour in C++ — the step is **inadmissible**, the value
  saturated at the limit, and the generated code reports a runtime error;
* into a `DOUBLE`: rounded to the nearest binary64 (ties to even, correctly rounded from the exact
  value, so `1/10` becomes the binary64 0.1, not 1/10); beyond the largest finite value, the step
  is inadmissible and the value saturated (never an infinity).

So **the contracts must prove that nothing overflows**: every store into an `INTEGER` or a `DOUBLE`
is an obligation of the interval analysis, beside the invariants. A counter needs a bound —
`var frames : INTEGER = 0 in [0, 1000000];` and `frames := min(frames + 1, 1000000);` — and a function
whose result is stored needs one too: its `ensures`, or what the analysis infers from its body
(callees first). `0 in [0, inf)` is not enough any more: that is the exact tower's range.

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
      heading := atan2(dy, dx);
      speed := min(sqrt(pow(dx, 2) + pow(dy, 2)), 15);
      …
```

* `atan2(0, 0)` is the safe value 0, not NaN: the `idle` client answers 0.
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
