# ALGORItHMS

This acronym stands for:

 ☑ **A**lignment of Ontologies (`include/onto`): a faithful C++ port of [simple-ontology-alignment](https://github.com/datagram-db/simple-ontology-alignment) (minimum-cost maximum-flow alignment of concepts and fields), checked against the Java original; ontologies in its barbara syntax or in OWL/RDFS (Turtle, via serd); bigram and ConceptNet Numberbatch similarities (see [Ontologies, alignment and microservices](#ontologies-alignment-and-microservices)).

 ☑ **L**abelled Transition Systems with \(\pi \)-calculus, Free-Registry Automata, and Multi-CCS Concurrency. (`include/ccs`, `include/hml`): Regular CCS with the generation of its LTS, and Hennessy–Milner Logic with recursion on finite LTSs. (`include/ambient`, `include/fra`): finite-control mobile ambients with Multi-CCS strong prefixes (atomic transactions), Fresh-Register Automata, and registers interpreted FRA-style so that the LTS stays finite over infinite data domains; While functions with interval contracts in components deployed in ambients, with race detection, automatic locks, and RPC by messenger ambients (see [Components in mobile ambients](#components-in-mobile-ambients-multi-ccs-fresh-registers-contracts)).

 ☑ **G**alois Connections (`include/lattice`): a generic library of ordered sets, lattices, closure operators, Galois connections and fixpoints. It is instantiated as the interval domain, which verifies **interval contracts** on While programs and guards their execution (`include/mdf/interval.hpp`, `contract.hpp`).

 ☑ **O**rchestration and Microservice Composition (`include/onto/services.hpp`, `include/ambient/architecture.hpp`): microservices exposing functions and ontologies; function headers as concepts; call-like probes resolved by ontology alignment before deployment; records passed across ontologies by element correspondence; compiled to mobile ambients.

  ☑ **R**untime (Time) Complexity Inference: see [Time Complexity Certification](#time-complexity-certification)

 ☑ **I**nference of Complexity / Small-Step Semantics (SOS)

 ☑ **T**heorem proving (`include/christine`, `christine/`): a C++ port of the whole [Christine](https://github.com/groupoid/christine) theorem prover (CoC + CIC in [Coq 6.3](https://rocq-prover.org/doc/V8.19.0/refman/history.html) syntax, with tactics), its desugaring corrected as Coq's, Leibniz equality and elimination principles as in Matita, the NCic kernel's positivity and guardedness checks; its functions and proven theorems called from the microservices' While bodies, compiled into them, with a certified cost (see [Christine](#christine-a-theorem-prover-in-the-orchestration-language)).

 ☑ **H**ennessy-Milner Logic

 ☑ **M**onotone Frameworks: (`include/mdf`) the monotone dataflow frameworks (AE, RD, VB, LV) for the While language, both as a faithful port of the Matita original and as corrected textbook analyses.

 ☑ **S**mall-Step Operational Semantics through **COtt** (`include/operational_semantics`): language semantics and small-step semantics defined by prioritised rules, with the generation of the transition graph. The small-step semantics of the (extended) While language is written with it (`include/mdf/sos.hpp`), and any COtt transition graph, finite CCS included, becomes an HML `LTS`.


This is only possible through the combined provision of:

* **Program graphs** (`include/mdf/program_graph.hpp`, `include/ccs/to_lts.h`): a While
  program, annotated with the results of its dataflow analyses, and a CCS term become the
  same `LTS` structure, so the same HML checker proves properties of both.
* **Numbers and safe mathematics** (`include/mdf/numeric.hpp`, `safe_math.hpp`, `eval.hpp`):
  the While language extended from ℕ to ℤ, ℚ (exact, arbitrary precision) and ℝ, with
  mathematical functions that never return NaN or ±inf. Each one returns a safe value plus
  an *admissible* flag (1 or 0). An interpreter runs programs and reports every
  inadmissible step.

## Build

```sh
git submodule update --init --recursive   # cadical, eigen, nanobind, actor-framework (CAF)
cmake -S . -B build
cmake --build build
cd build && ctest            # all tests (dataflow, HML, program graphs, Matita reference)
./build/program_graph        # HML properties of While programs and of a CCS process
./build/numeric              # safe functions, exact arithmetic, programs with diagnostics
./build/sos                  # small-step derivations of While programs, configuration graphs + HML
./build/contracts            # relational operators, Galois connections, interval contracts
./build/ambients             # components in ambients: races, locks, RPC, contracts, LTSs
./build/services             # microservices with ontologies: discovery by alignment, records
./build/data_mesh            # Fig. 1 of Bergami (SOCA 2024): the data mesh, five microservices + middleware
./build/data_mesh numberbatch-en-19.08.txt.gz --average   # the same, with ConceptNet Numberbatch
./build/onto_align A.txt B.txt   # align two ontologies (barbara; --rdf for OWL/Turtle; --java: the original)
./build/finite_ccs           # COtt's finite CCS, its LTS and HML properties
./build/all_lib              # dataflow: the queries of all_lib.ma (faithful port)
./build/compare              # dataflow: faithful vs corrected analyses
./build/hml  ./build/ccs     # the original HML and CCS examples
```

Requirements: a C++20 compiler (tested with GCC 13 and Clang 18) and CMake ≥ 3.20.
The ontology layer uses Eigen 3 and zlib, and serd for OWL/RDF import if it is found; the
TBox reasoner of the orchestration language uses the CaDiCaL SAT solver
(`apt install libeigen3-dev zlib1g-dev libserd-dev libcadical-dev`). The C++ Actor Framework (CAF 1.2.0, submodule
`submodules/actor-framework`) is the dependency of the projects "Generate CAF (C++)" writes: its
sources are copied into each. The IDE (below) also needs
Python ≥ 3.9 with its headers, Node.js with npm, and Java for PlantUML
(`apt install python3-dev nodejs npm default-jre`; then `pip install -r tools/ide/requirements.txt`).

| Library target | Contents | Depends on |
|---|---|---|
| `hmllib` | HML formulas, `LTS`/`Rel`, semantics, `solve_system`, `inv`/`pos`/`even`/`safe` | |
| `ccslib` | CCS terms, `build_graph`, `ccs_to_lts` | `hmllib` |
| `matita_dataflow` | While syntax, the dataflow analyses (`mdf::`, `mdf::fixed::`), numbers, safe math, interpreter, interval domain and contracts | `lattice_lib` |
| `lattice_lib` | header-only: lattices, Galois connections, fixpoints | |
| `operational_semantics_lib` | COtt (header-only): `language_semantics`, `small_step_semantics`, `small_step_to_lts` | (`hmllib` for `to_lts.h`) |
| `fra_lib` | Fresh-Register Automata: runs, symbolic emptiness, words up to permutation | |
| `ambient_lib` | ambient calculus + Multi-CCS (COtt), concrete/symbolic registers, components and their compilation | `matita_dataflow`, `hmllib`, `operational_semantics_lib`, `fra_lib` |
| `onto_lib` | ontologies (barbara, OWL/RDF), similarities, the alignment (port of simple-ontology-alignment) | Eigen, zlib, serd (optional) |
| `services_lib` | microservices with ontologies: headers as concepts, probes, element correspondence | `onto_lib`, `ambient_lib` |
| `mdf_lts` | `ProgramGraph`: While programs as `LTS`, dataflow facts as actions; `mdf::sos`: small-step semantics | `matita_dataflow`, `hmllib`, `operational_semantics_lib` |

## Program graphs: dataflow meets HML

A While program is turned into an LTS of the HML library. This is its *program graph*
(Nielson & Nielson, *[Formal Methods: An Appetizer](https://link.springer.com/book/10.1007/978-3-030-05156-3)*):

* **States:** one per label (the program point before that block), plus an end state with no
  control transitions.
* **Transitions:** the flow of the program, labelled by the block executed:
  `x1:=x1+x4`, `skip`, and for a test both `x2>=x1` (true branch) and `!(x2>=x1)` (false
  branch or loop exit).

The result of any analysis (`mdf::fixed::Solution`, or a faithful `State`) can then be
attached to the states as self-loops with namespaced actions. For example, `LV.exit:x2` at
state *l* means x2 ∈ LV_exit(*l*). HML formulas can then combine control and data:
`⟨LV.exit:x2⟩tt` says "x2 is live after this block" and `[LV.exit:x2]ff` says it is not.
The temporal patterns `inv`, `pos`, `even` and `safe` take the set of actions to range
over. Pass `control_actions()` so they follow program steps and ignore the annotation loops.

```cpp
#include "mdf/program_graph.hpp"
using namespace mdf;
using F = hml_formula;

Program p(stm);
ProgramGraph g(p);                                   // states 0..n-1 + end state n
g.annotate("LV", fixed::solve_LV(p).solution);       // LV.entry:x / LV.exit:x self-loops
StringSet C = g.control_actions();

// Dead store: an assignment to x here, with x not live afterwards.
F dead_x = F::AND(F::LDIAM(g.assignments_to(1), F{}),
                  F::BOX(ProgramGraph::fact_action("LV", "exit", "x1"), F::FALSEHOOD()));
ResultSet where = holds(g.lts(), dead_x);

// Every run terminates: even([C]ff) over control actions only.
ResultSet terminating = holds(g.lts(), {even(0, F::LBOX(C, F::FALSEHOOD()), C)});
bool ok = terminating.count(g.initial());
```

Running `program_graph` shows, among others:

* **Dead stores in the textbook live-variables example** (`profe_2` of `LVan.ma`): labels 0
  and 6. Label 0 is `x:=2`, overwritten before use. Label 6 is `x:=z`, never read again. The
  faithful LV finds only label 0, because its ι = FV(S) makes every variable live at the end.
* **Available expressions on NNH Example 2.5:** `a+b` is available every time the loop test
  is evaluated (`inv`), and `a*b` is not.
* **Termination:** a loop program *may* terminate (`pos([C]ff)`), but its graph does not
  guarantee it (`even([C]ff)` fails at the initial state). The graph ignores data, so this is
  a sound "possibly diverges" warning, not a proof of divergence.
* **CCS through the same checker:** `ccs_to_lts` numbers the states of `build_graph` and
  returns an `LTS` (labels `a`, `~a`, `tau`). For `BAD := coin.(coffee.0 + tea.BAD)`, HML
  shows it may deadlock.

## Numbers and safe mathematics

The original Matita library has only natural numbers and no evaluator: its analyses read
the syntax of programs. The C++ version extends the language and adds an interpreter. The
original constructors and every result on the original programs are unchanged; the Matita
reference test still matches byte for byte.

**Numbers** (`mdf/numeric.hpp`) form the tower ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ:

* `BigInt` and `Rational` are arbitrary precision and exact, written from scratch with no
  dependencies. They are tested against 5,000 vectors from Python's `int` and `Fraction`.
* Reals are `double`s.
* A `Number` is always kept in its most specific form: `6/3` is the natural 2. Results stay
  exact while the true result is rational: `7/2`, `2^-3 = 1/8`, `sqrt(9/4) = 3/2`,
  `8^(2/3) = 4`, `25!`, `exp(0) = 1`. Otherwise they are reals.

**Syntax.** Literals `Int(-3)`, `Rat(7, 2)`, `Real(0.5)`, `Num(n)`; the constants `Pi()` and
`E()`; division `a / b`, unary `-a`, and the functions below, through `call(Fn, …)` or named
builders such as `sqrt(x)` and `atan2(y, x)`. The analyses (faithful and corrected), the
printers and the program graphs all handle them. In particular, `sqrt(x1)` is an available
expression like `x1+x2`.

**Safe functions** (`mdf/safe_math.hpp`). `apply(f, args)` returns `Safe{value, admissible,
reason}`:

* **Admissible = 1:** the function is defined at the arguments, and the value is its result.
* **Admissible = 0:** the value is the one Lean's Mathlib uses for its total functions. That
  is the real part of the principal complex value when there is one, and 0 otherwise.
  `mod(x, 0) = x` follows Lean. An inexact result too large for a `double` becomes ±the
  largest finite double.

| Function | Inadmissible when | Safe value |
|---|---|---|
| `x / y`, `idiv(x, y)` | y = 0 | 0 |
| `mod(x, y)` (Euclidean, 0 ≤ r < \|y\|) | y = 0 | x |
| `sqrt(x)`, `root(x, n)` | x < 0 and n even; n not a positive integer | real part: 0 for `sqrt`, \|x\|^(1/n)·cos(π/n); 0 |
| `pow(x, y)` | x < 0, y not an integer; x = 0, y < 0 | \|x\|^y·cos(πy); 0 |
| `log`, `log2`, `log10`, `logb(x, b)` | x ≤ 0; b ≤ 0 or b = ±1 | log\|x\| (scaled); 0 for log 0 and b = ±1 |
| `asin(x)`, `acos(x)` | \|x\| > 1 | ±π/2; 0 or π |
| `atan2(y, x)` | x = y = 0 | 0 |
| `tan`, `sec` / `cot`, `csc` | at π/2 + kπ / at kπ | 0 |
| `acosh(x)` | x < 1 | acosh\|x\| for x < −1, else 0 |
| `atanh(x)` | \|x\| ≥ 1 | ½·log\|(1+x)/(1−x)\|; 0 at ±1 |
| `gamma(x)`, `fact(x)` = Γ(x+1) | pole at 0, −1, −2, … | 0 |
| `exp`, `sinh`, `cosh`, `pow`, `*`, … | result beyond the `double` range | ±1.797…e308 |
| always admissible | `+ - *` (exact), `neg`, `abs`, `sign`, `floor`, `ceil`, `round` (half away from 0), `trunc`, `min`, `max`, `sin`, `cos`, `atan`, `tanh`, `asinh`, `hypot` | |

`exp(-y)` is admissible for every real `y`. A negative base with a decimal exponent, such
as `(-e)^0.5`, is not.

**Tolerance** (`MathConfig::tolerance`, default 1e-12) applies only to inexact arguments,
in two cases:

* Poles at irrational points: floating point cannot represent π/2, so `tan(pi/2)` sees
  cos ≈ 6e-17 and would otherwise return 1.6e16. It is flagged when
  |cos x| ≤ tol·max(1, |x|).
* Rounding just outside a domain edge is snapped back and admissible: `sqrt(-1e-17) = 0`,
  `asin(1 + 1e-16) = π/2`.

Every other test is exact equality, so `1/1e-300` and `log(1e-300)` are admissible.
The values and flags match the real parts of Python's `cmath` principal values on a grid
of 250 inputs (`tests/numeric/gen_cmath.py`).

**Interpreter** (`mdf/eval.hpp`):

* `eval(expr, store)` returns a `Safe`, and `eval(bexpr, store)` a `SafeBool`. Admissible
  is 1 only if every operation was. Reading an unassigned variable gives 0 with
  admissible 0.
* `run(program, store, {fuel, …})` executes a program with a step budget. It returns the
  final store, `admissible`, `terminated`, the number of steps, and a `Diagnostic` (label,
  step, message) for each inadmissible step, for example
  `label 2, step 3: log(x1+(1/2)) with 0: logarithm of 0`.

```cpp
const Expr x1 = Var(1), x2 = Var(2), x3 = Var(3);
// x1 := 2; x2 := 1; x3 := 0; while x3 <= 4 do (x2 := (x2 + x1/x2)/2; x3 := x3 + 1)
Program newton(assign(1, Int(2)) >> assign(2, Int(1)) >> assign(3, Int(0)) >>
               While(x3 <= Int(4), assign(2, (x2 + x1 / x2) / Int(2)) >> assign(3, x3 + Int(1))));
Execution ex = run(newton);   // x2 = 886731088897/627013566048, exact; ex.admissible == 1

Safe s = apply(Fn::tan, eval(Pi() / Int(2), {}).value);   // s.value == 0.0, s.admissible == 0
```

## Relational operators

Tests can use `<`, `<=`, `==`, `>=`, `>`, `!=`. `>=` and `<=` keep their C++ operator form;
all six are available as `lt`, `le`, `eq`, `ge`, `gt`, `ne`. C++ `==` and `<` on `Expr` are
structural equality and ordering, which `std::set` relies on, so they can't build tests.

* **One comparison decides all six.** `compare_tolerant` returns −1, 0 or 1, so the relations
  are always consistent: exactly one of `<`, `==`, `>` holds, and `!(a < b)` is `a >= b`.
* **Exact numbers** (ℕ, ℤ, ℚ) are compared exactly: `10^20 < 10^20 + 1`.
* **When a real is involved**, a and b are equal when
  |a − b| ≤ max(`cmp_abs_tolerance`, `cmp_rel_tolerance`·max(|a|, |b|)). Both default to
  1e-12 (`MathConfig`). The absolute part is what makes comparisons with zero work
  (`1e-17 == 0`, `sin(pi) == 0`), and the relative part what makes them scale
  (`0.1 + 0.2 == 0.3`, `1e20 == 1e20 + 1e7`).

## Lattices and Galois connections

`include/lattice/lattice.hpp` is a generic, header-only library. Its definitions and names
follow H. A. Priestley, *Ordered Sets and Complete Lattices: A Primer for Computer Science*
(`lattices-for-CS.pdf`).

* **Lattices:** concepts `Poset`, `Lattice`, `BoundedLattice`; powerset, dual, product and
  pointwise lattices.
* **Law checkers** run on samples, so on a finite lattice they are proofs: partial order
  (po1–po3), lub/glb, monotonicity, closure (clo1–clo3) and interior operators.
* **`GaloisConnection<P, Q>`** pairs the lower adjoint F (α) with the upper adjoint G (γ):
  * `check_galois` checks Gal (F(p) ≤ q ⇔ p ≤ G(q)), Gal1–Gal3, that F preserves joins and G
    preserves meets, and that GF is a closure and FG an interior;
  * `check_insertion` checks FG = id (6.12);
  * `upper_adjoint` / `lower_adjoint` derive each map from the other (6.11);
  * also `compose` (6.1), `product`, `from_relation` (Method II, 6.6), and `best_transformer`
    (F ∘ f ∘ G).
* **Fixpoints:** Kleene `lfp` / `gfp`, `lfp_tarski` (⋀{x : f(x) ≤ x} on finite lattices), and
  `lfp_widening` (widening, then narrowing).

The section of the primer I could read (up to §7) doesn't include the fixpoint theorems; the
fixpoint functions use their standard statements.

## Interval contracts

The library is instantiated as the **interval domain** (`mdf/interval.hpp`):

* **Intervals** have exact rational endpoints, each open or closed, or ±∞: `[0, +∞)`,
  `(-∞, 5]`, `(1/2, 3)`.
* **The Galois connection** between ⟨℘(U), ⊆⟩ and intervals is α(S) = [min S, max S],
  γ(I) = U ∩ I (`interval_connection`; checked, and not an insertion over a finite U).
* **Abstract values** carry an `exact` flag (all concrete values are exact numbers).
  `abstract_apply` abstracts every safe function soundly, including the safe values of
  inadmissible cases: `sqrt` over [−4, 9] gives [0, 3], and `1/x` over an interval containing 0
  gives ⊤ with a warning. When a result may be inexact, its bounds are rounded outward by
  4 ulps, then tightened by facts every IEEE result obeys: `exp ≥ 0`, `|tanh| ≤ 1`, and signs of
  `+ − * /` and powers.
* **Sampling tests** check soundness: every concrete safe result lies in the abstract result,
  and is exact when the abstraction says so. Narrowing by tests is checked the same way.

A **`Contract`** states:
* **`input(x, interval, exact_only)`**: the interval an input variable must start in;
* **`bound(x, interval)`**: the interval a variable must stay in, checked at every assignment.

**`verify(program, contract)`** is an abstract interpretation over non-relational abstract
stores (each variable's interval, exactness, and whether it may be unassigned):
* Branch and loop conditions narrow the variables they compare: exactly for exact values, with
  the comparison tolerance when reals are involved.
* Loops use widening and narrowing (`lattice::lfp_widening`).
* The report lists, for every assignment to a bounded variable, the computed interval and
  whether it is **proven** to lie within the bound.
* It also warns about every operation that *might* be inadmissible under the contract, and every
  variable that might be read before it is assigned.

**`guarded_run(program, contract, inputs, policy)`**:
1. **aborts before running** if an input is missing, outside its interval (checked exactly:
   `100.00000000000001 ∉ [0, 100]`), not exact when required, or if the store has a variable
   that is not an input;
2. **runs with no runtime checks** if every bound was proven;
3. otherwise **refuses** (`OnUnproven::refuse`), or **monitors** the run and aborts at the first
   assignment that leaves its bound (`OnUnproven::monitor`, the default), e.g.
   `label 0: x3 = 20 ∉ [-10, 10]`.

```cpp
Contract c;
c.input(1, Interval::open_closed(Q(0), Q(1000)))      // mass   ∈ (0, 1000]
 .input(2, Interval::closed(Q(-50), Q(50)))           // speed  ∈ [-50, 50]
 .bound(3, Interval::closed(Q(0), Q(1300000)));       // energy ∈ [0, 1.3e6]
Program p(assign(3, Var(1) * pow(Var(2), Int(2)) / Int(2)));
VerificationReport r = verify(p, c);                  // r.verified == true
GuardedRun g = guarded_run(p, c, {{1, Number(0)}, {2, Number(1)}});
// g.status == precondition_violated: x1 = 0 ∉ (0, 1000]
```

**Limits.** Intervals are non-relational: they don't know that two variables are related, or
that the two operands of `x*x` are the same value. So write `pow(x, 2)` rather than `x*x`. A
bound that holds only through a relation between variables (e.g. `sqrt(2·E/m) = |v|`) stays
unproven and is checked at runtime. Outward rounding also means a bound exactly at the edge of
an inexact result (e.g. `exp(-x) ≤ 1`) can't be proven; leave a little room.

## Components in mobile ambients: Multi-CCS, fresh registers, contracts

Three layers, each usable on its own. The headers explain the rules in full.

**Fresh-Register Automata** (`include/fra/fra.hpp`, after Tzevelekos, [POPL 2011](https://dl.acm.org/doi/10.1145/1925844.1926420)). An FRA
⟨Q, q0, σ0, δ, F⟩ reads names from an infinite set 𝔸. A transition either compares the input
with a register (i), stores a name not currently in the registers (i•, locally fresh), or
stores a name never seen before in the run (i⊛, globally fresh). Configurations are
(q, σ, H), as in Definition 2. The library provides:

* the concrete runs (`accepts`, `step`);
* the finite symbolic graph over (q, dom σ), and the emptiness check built on it (`empty`, `witness`);
* the accepted words up to name permutation, one per orbit (`accepted_words`, Proposition 6).

The tests check the examples of the paper, and compare against brute force.

**Finite-control mobile ambients with Multi-CCS** (`include/ambient/process.hpp`, `calculus.hpp`).

* *Ambients.* `n[P]` with the capabilities `in n`, `out n` and `open n`, as in [Charatonik,
  Gordon & Talbot (ESOP 2002)](https://link.springer.com/chapter/10.1007/3-540-45927-8_21). `finite_control` checks a sufficient syntactic discipline
  (recursion never under `|`, nor inside an ambient that is never opened) and bounds the
  active ambients. This is *not* the paper's type system.
* *Multi-CCS.* [Gorrieri & Versari](https://link.springer.com/chapter/10.1007/978-3-319-21491-7_6)'s calculus, with the SOS of [Moschese's thesis](https://amslaurea.unibo.it/id/eprint/3132/1/moschese_giovanni_tesi.pdf):
  * strong prefixes `⌊α⌋.P` make atomic transactions;
  * labels are sequences of actions, and `Sync` merges two sequences, cancelling at least one complementary pair;
  * communication is local to an ambient.
* *Values travel as messages.* `a!(e⃗)` with `a?(x⃗)` becomes `x⃗ := e⃗`.
* *Prefixes as effects.* A prefix can act on registers: a guard `[b]`, an assignment, an
  input (FRA-style: any value, `x•` or `x⊛`), or an event `@e`.
* *COtt and HML.* The reduction semantics is a COtt `small_step_semantics`, so its graph
  becomes an HML `LTS`.

Example: three dining philosophers deadlock when they take the forks one at a time. They do
not when each takes both forks in one transaction, `⌊up_i!⌋.up_j!.eat`.

**Registers** (`include/ambient/data.hpp`). Data stays out of the names.

* *Concrete:* values from `mdf/numeric.hpp`, a history and an input word.
* *Symbolic (FRA-style):* only the partition of the registers into classes known to be equal.
  * An input has finitely many outcomes, whatever the domain: equal to one of the classes,
    or `x•` / `x⊛`.
  * An if-then-else is two transitions from one configuration, labelled `[b]` and `[!b]`,
    unless the partition decides `b`.
  * The symbolic LTS is finite, and the tests check that it simulates the concrete runs (`abstracts`).

**Components** (`include/ambient/architecture.hpp`, after Wright#).

* *Locations and variables.* Locations are ambients and own their variables.
* *Components.* A component lives in one location and offers functions. Their bodies are
  While statements (`from_while` takes a plain `mdf::Stm`) extended with calls and
  `atomic` blocks. Each function has an `Api` contract: input intervals for its
  parameters, an output interval, and optional bounds on internal variables.
* *One invocation at a time.* A component is one process that serves one invocation at a
  time, `Srv_C = Σ_f call_C_f?(params).body.ret_C_f!(result).Srv_C`. Recursion is rejected.
* *Calls.* Values cross ambients only as arguments and results.
  * A call within a location is a local handshake.
  * A call to another location is an RPC by mobile ambients. A messenger
    `rq[out L. in M. call! . ret? . rt[out M. in L. go?. …]]` carries the argument values
    and the caller's continuation, and the two locations open it.
* *Races* can only happen inside one location, between functions of *different* components
  (`races()`). `SyncPolicy::automatic` wraps every maximal call-free run that touches a racy
  variable in an atomic region. A region locks its variables in one Multi-CCS transaction,
  `⌊lock_x!⌋.lock_y!. … unlock_x!.unlock_y!`, so lock order cannot cause a deadlock.
* *Verification* (`verify`) is modular and assume-guarantee, by the interval abstract interpretation:
  * a call checks its arguments against the callee's input intervals, and assumes the callee's output interval;
  * outside atomic regions, a location variable that another component writes is re-read
    within its invariant;
  * whatever is not proven is checked at run time. A call outside the callee's input
    contract is refused and the computation aborts (`@abort:…`); clients always check
    their inputs.

```cpp
using namespace amb::arch;
Architecture a;
a.location("Bank");
nat balance = a.variable("Bank", "balance", Number(100), Interval::at_least(Rational(0)));
a.component("Teller", "Bank");
nat amount = a.local("Teller", "amount"), old = a.local("Teller", "old");
Api api; api.input(amount, Interval::closed(Rational(0), Rational(1000)));
a.define("Teller", Function{"deposit", {amount},
    seq({arch::assign(old, Var(balance)), arch::assign(balance, Var(old) + Var(amount))}),
    Var(balance), api});
// … a second component of Bank also writing balance …
a.client("alice", "Teller", "deposit");
for (auto& r : a.races()) …                       // Bank.balance, write/write
Compiled c = a.compile({SyncPolicy::automatic});  // locks, contracts, finite-control check
auto sym = amb::symbolic_lts(c.system, c.defs, c.regs);                 // finite, any input
auto run = amb::concrete_lts(c.system, c.defs, c.regs, {Number(50)});  // one input word
```

**Aborts and deadlocks.**

* *Aborts.* An abort (a refused call, a broken contract) ends the whole computation, so no
  process is left waiting on a lock or a reply of the aborted one.
* *Deadlocks.* A component serves one invocation at a time, and no lock is held across a
  call, so a deadlock needs a circular wait between components. Deployment (`compile`)
  checks for it:
  * When a client's chain of calls re-enters a busy component, the deadlock is certain.
    The deployment is refused at once, without exploring.
  * When a cycle among components is fed by at least two clients, the deadlock is only
    possible. The symbolic LTS is then explored, which is finite for any input. A
    reachable deadlock refuses the deployment, with the shortest trace to it.
  * With neither, the system is deadlock-free by construction.
* *Concrete runs.* `check_deadlocks(compiled, inputs)` checks a concrete run the same way.
  A client still waiting for input, once the input word is exhausted, does not count as
  deadlocked.
* *Names.* The states of the symbolic and concrete LTSs are named with the registers'
  names.
* *Interleavings are simulated, not executed.* The LTS holds every interleaving of the
  clients' runs. Each client brings its own data (`Inputs::by_ambient`), so the outcomes
  are those of all the possible concurrent runs. Concurrency shows where clients reach the
  same information on other microservices.
* *Confluence reduction.* The moves of the RPC messengers (`rq#`, `rt#`) are invisible
  and confluent, so they are taken alone, without being interleaved with the other steps
  (`Options::confluent_prefixes`). Every observable behaviour stays.

`examples/ambients.cpp` shows a lost update that is reachable without synchronisation and
gone with automatic locks. It also shows a contract that is proven only inside the atomic
regions, and an input outside the contract that is refused before any RPC starts.

## Ontologies, alignment and microservices

**The alignment** (`include/onto/alignment.hpp`) is a faithful C++ port of
[datagram-db/simple-ontology-alignment](https://github.com/datagram-db/simple-ontology-alignment)
(Giacomo Bergami, 2024). An ontology is a set of concepts with typed fields; a field holds
a native type or a reference to another concept, possibly as a `LIST`. `OntologyAlignment::run`
works in four steps:

1. Build a flow network from the left ontology to the right one. Every pair of fields
   becomes an edge, costed by the distance between the field names, scaled by how
   compatible the types are.
2. Run minimum-cost maximum flow. Each augmenting path concept → field → field′ → concept′
   becomes a correspondence.
3. Refine the correspondences:
   * recompute the cost of each field pair;
   * match the native fields that were left unmatched;
   * match concept-typed fields through the concept correspondences.
4. For every left concept, keep its cheapest right concept. The concept's cost is the name
   distance, plus the mean field cost, plus the number of unmatched fields.

The first two steps are actually from the "[Kernels and Distances for Structured Data](https://link.springer.com/chapter/10.1007/978-3-540-68856-3_9)" chapter by Luc de Raedt. 

Two modes (`AlignmentOptions::java_compat`):

* **`java_compat = true`: the original, exactly.** This mode emulates:
  * Java `HashMap` iteration orders, with the JDK 21 rules measured on the JDK;
  * Java `int` arithmetic and `DoubleStream` sums;
  * the original's exceptions.

  `tests/onto/data` holds outputs of the Java original, run on OpenJDK 21 (see
  `tests/onto/oracle`). The tests compare this mode against all of them, line by line
  and cost by cost:
  * 8 hand-written pairs;
  * 60 random pairs, some of which throw in the original (as they must here);
  * the Numberbatch distances.

  During the port, 400 random pairs were also checked against the oracle, with no difference.
* **`java_compat = false`: corrected, the default.**
  * Concepts and fields are iterated in name order. Ties are broken by name, and the result
    does not depend on hash values or on the order of the declarations (tested).
  * Sums do not depend on the order of their terms.
  * Field pairs are deduplicated per concept.
  * A right field that is a concept on the left but not on the right is not matched,
    instead of throwing.
  * Lists do not convert to `STRING`; they convert element-wise.
  * The bigram similarity skips empty words instead of throwing.

Both modes keep these behaviours, which are deliberate:

* the alignment is directed, left to right;
* edges are never repeated, because an alignment between two things is unique;
* overflow paths go from the source and to the sink;
* a field referring to its own concept has no node of its own, since the alignment is
  built from the fields;
* `WEEK` has no list type;
* a correspondence without field correspondences costs NaN, and is not listed.

**Ontologies and similarities**:

* *Ontology formats.* The original's barbara syntax (`Ontology::parse`), or OWL/RDFS in
  Turtle through serd (`Ontology::from_rdf`):
  * classes become concepts;
  * datatype properties become fields typed by their xsd range;
  * object properties become concept references, `LIST` unless the property is functional.
* *Similarities.*
  * The letter-bigram Dice similarity of the original (`DiceDistance`, which needs no data).
  * ConceptNet Numberbatch (`Numberbatch`), read from a local plain or gzipped file, in the
    English or the multilingual format. The original looks up a whole name in the
    vocabulary, so a multi-word name that is absent has no vector.
    `Numberbatch::Phrases::average` also averages the vectors of the name's words, and
    keeps the better of the two similarities.
  * Any other embedding, by implementing `Embedding`. BERT is not ported.
* *Matrices.* Eigen sparse matrices replace EJML (`LabelledMatrix`).

**Microservices** (`include/onto/services.hpp`) put this on top of the components of
`include/ambient/architecture.hpp`.

* *Services.* A microservice is a component exposing several functions and an ontology.
* *Typed variables.* A variable is a scalar of a native type, or a **record**: a variable
  of a concept, with one register per native field.
* *Function headers.* The header of a function is a concept named after it. Its fields
  are the parameters, plus a last field `<name>_result`. The **API ontology** of a service
  is its ontology plus its function headers.
* *Direct calls* stay the function calls of the architecture, within a service or across
  services. A record passed to a record parameter of another ontology is matched field by
  field through the alignment of the two ontologies (the *element correspondence*,
  `record_mappings()`).
* *Probes.* A **probe** is a call-like request, `probe(x, "name", {{"arg", e}, …})`, whose
  concept is built like a header.
  * When some function has exactly that name and those argument names, the probe is that call.
  * Otherwise, it is **discovered**: the caller's ontology, plus the probe concept, is
    aligned with each service's API ontology. When the probe aligns with a function header
    whose parameters all receive an argument, that function is a candidate, at the
    alignment's cost.
  * The lowest cost wins. Integration is refused when no candidate is viable, or when the
    best cost is NaN or above `max_cost`.
* *Directed, pairwise alignments.* An architecture is a collection of microservices, and
  alignment is pairwise and directional, following the calls. When a function of `a` calls
  a function of `b`, `a`'s ontology (left) is aligned with `b`'s (right). If `b` also calls
  `a`, the pair `(b, a)` gets its own, distinct alignment (`call_alignments()`).
* *Static resolution.* Probes and record mappings are resolved before deployment (`lower`,
  `compile`). The deployed system holds only ordinary calls, and `discoveries()` reports
  every decision.

```cpp
onto::DiceDistance e;
onto::svc::ServiceArchitecture s(e);
s.location("Maths");  s.location("Social");
s.service("Geometry", "Maths");
auto r = s.local("Geometry", "radius");
s.define("Geometry", {"circle_area", {{"radius", r}}, stm(amb::arch::skip()), Var(r) * Var(r) * Int(3), {}, {}});
s.service("FB", "Social", onto::Ontology::from_file("Facebook.txt"));
auto x = s.local("FB", "x"), id = s.local("FB", "id");
s.define("FB", {"share", {{"id", id}}, probe(x, "area of circle", {{"radius", Var(id)}}), Var(x), {}, {}});
auto arch = s.lower();                     // FB.share: probe area of circle -> Geometry.circle_area
auto deployed = arch.compile();            // mobile ambients, as for any architecture
```

## The orchestration language: intents, pathways and certified cost

One file describes a whole microservice architecture, the users' requests, the pathways
they want and the properties to verify. `orchestrate` deploys it, checks it and, when the
program is correct, certifies the cost of each computation.

```
orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only]
exit status: 0 certified, 1 not correct, 2 syntax or usage error
```

**The language.** The reference is the ANTLR 4 grammar `grammar/Orchestration.g4`. A
specification declares the following:

| Declaration | Meaning |
|---|---|
| `embedding bigram;` or `embedding numberbatch "file" average;` | the similarity used for alignment |
| `tariff 0.01 per step;` | the fee of one certified step |
| `threshold 2;` | the highest alignment cost a probe accepts |
| `synchronisation automatic;` or `none` | the race protection |
| `ontology "Name" { concept … }` | an ontology, in the barbara syntax |
| `location L { var x : INTEGER = 0 in [0, inf) exact; }` | an ambient and its variables (with invariants) |
| `service S at L ontology "Name" { local …; record r : "Concept"; function … }` | a microservice |
| `function f(p : INTEGER, q : concept "C") -> DOUBLE requires p in [1, 5] exact; ensures result in […]; bounds x in […]; { While }` | a function, its contract and its While body |
| `x := call S.f(e, …);` / `x := probe "name"(arg = e, …);` | a direct call / a call-like probe |
| `intent u : S.f(7, 2);` | a user asks `S.f` on its own data and waits for the answer |
| `pathways { require A -> B; forbid A -> B; disable C; leadsto S.f -> T.g; }` | the desired pathways |
| `property p : deadlockfree;` or `property p : φ;`, φ an HML formula | a property of the runs |

HML formulas are built from `tt`, `ff`, `<acts> φ`, `<-> φ`, `[acts] φ`, `and` and `or`.
They also have the three path modalities of HML with recursion:

* `always φ`, which is νX. φ ∧ [-]X;
* `possibly φ`, which is μX. φ ∨ <->X;
* `eventually φ`, which is μX. φ ∨ (<->tt ∧ [-]X).

These modalities nest, for example `always [call S.f] eventually <call T.g> tt`. A formula is
evaluated by the HML library (`include/hml`) as a system of HML equations:

* each modality becomes one of the library's patterns (`inv`, `pos` or `even` from
  `hml/system.h`);
* inner modalities come first, so an equation refers to earlier ones by their variables;
* the formula itself is the last equation.

The equations are solved by `solve_system_local`, a worklist solver added to the library.
It gives the same fixpoints as the Kleene iteration of `solve_system`, and `hml_tests`
checks this on 400 random systems. It re-evaluates a state only when a successor changed,
so a deep LTS no longer costs its depth times its states.

**Mutually recursive equations.** `solve_equations` (`hml/semantics.h`) solves systems
where any equation can refer to any other: `REC(j)` is X_j, whether equation j comes
before or after. This is the modal μ-calculus written as equations. The order of the
equations is the priority of their fixpoints, with the first one outermost, as in Mader's
hierarchical equation systems. So `ν X = Y; μ Y = <a>X ∨ <b>Y` holds where some path has
infinitely many `a`s, and swapping the two equations makes it hold nowhere.

On a finite LTS the solution always exists and is computable, so model checking stays
decidable. The solver works in two stages:

1. It splits the equations into strongly connected components of their dependencies and
   solves the depended-upon components first.
2. A component whose equations all have the same fixpoint type (all μ or all ν) is solved
   as one simultaneous fixpoint, by Bekić's lemma, using a worklist. A component that mixes
   μ and ν is solved by nested iteration, in the order of its equations.

`hml_tests` checks it on 400 random systems in each of two ways:

* on hierarchical systems, where each equation refers only to itself and earlier ones, it
  gives the same results as `solve_system`;
* on mutually recursive systems, it gives the same results as `solve_equations_naive`,
  the nested iteration that defines the solution.

The orchestration driver now uses `solve_equations`.

The library's modalities range over **activities** as well as over sets of action names. An
`Activity` (`hml/basic.h`) is the set of actions that have some property: a named test on
labels, compared by name, with each label tested once. Each action of the language becomes
one:

* `event "e"`;
* `call S` or `call S.f`;
* `return S` or `return S.f`;
* `link A -> B`;
* `action "text"`.

**HML modulo the data.** A formula can also state a condition on the data: `{ c }` holds in
a state when the condition `c` holds in the configuration that state stands for. In the
library this is an atomic proposition, `hml_formula::ATOM(Condition)`, where a `Condition`
is a named test on states, like an `Activity`. Both solvers support it.

The conditions are those of the While bodies, comparisons with `&&`, `||` and `!`, plus
the condition of the interval contracts: `e in I` means that `e` lies in γ(I), the
concretisation of the interval in the Galois connection of the interval domain. The same
`in` can also be written in a function's body.

A contract constrains a single function, through its parameters and its location. A data
condition instead ranges over the whole orchestration:

* `Location.x` is a variable of a location;
* `Service.x` is a local of a service;
* `Service.f.p` is a parameter of a function;
* `Service.record.Field` is a field of a record;
* `user.result` and `user.p` are a user's answer and data.

A variable that has no value yet makes the condition false. Some examples from the data
mesh:

```
property stock_kept : always { EnterpriseData.stock in [0, inf) };
property reports_consistent : always { InternalReports.revenue == 0 || InternalReports.revenue == EnterpriseData.revenue };
property the_model_learns_a_review : always [link Social -> Learning] eventually { MachineLearning.model == Learning.learn.stars };
```

Every intermediate state is visible to these conditions. For example, in the shop,
`always { Back.stock + Back.sold == 100 }` fails between the two updates of `take`, and the
counterexample stops right after `{Back.stock:=98}`.

A list `<a, b> φ` is `Activity::any_of`. So `<call Learning.learn> tt` is evaluated on the
LTS as it is, with no list of labels to enumerate. An action
set is `-` (any action) or a list of the following:

* `event "u.done"`;
* `call S` or `call S.f`;
* `return S` or `return S.f`;
* `link A -> B`, a call from a caller (a service, a function or a user) to a callee;
* `action "text"`.

Every call across components is observed in the transition of its request, with the event
`@link:<caller>-><callee>`. It is a strong prefix, so it costs no step.

**Parser.** `tests/spec/check_grammar.sh` checks the grammar with the ANTLR 4.9.2 tool and
its Java runtime: it parses every example and rejects a bad one. The library parses with a
hand-written recursive-descent parser that follows the grammar rule by rule
(`src/spec/parser.cpp`). The reason: the ANTLR C++ runtime here is 4.10, which does not
match the 4.9.2 tool, so C++ generated by the tool does not build against it. As in
ANTLR, keywords are never identifiers. A `(` that could open either a condition or an
expression is resolved by backtracking, as ANTLR's adaptive prediction would. `<->` is a
single token.

**How a specification is read.**

* *Intents.* Each intent is a client: an ambient of its own, with its own data, that
  invokes the function once. All the intents run together. Their LTS simulates every
  interleaving (it does not execute them), and the properties are checked on it.
* *Pathways* follow Chondamrongkul & Sun, SCP 2023, whose requirements are in LTLf. Here
  each pathway is an HML formula, checked on the runs of the intents like any property:

  | Pathway | Formula |
  |---|---|
  | `require A -> B` | `eventually <link A -> B> tt` |
  | `forbid A -> B` | `always [link A -> B] ff` |
  | `disable C` | `always [call C] ff` |
  | `leadsto S -> T` | `always [call S] eventually <call T> tt` |

  `forbid` and `disable` also prune connections before deployment. Discovery does not choose
  a pruned connection, and a direct call over one refuses the composition. An endpoint is
  a service, a function `S.f` or, as a caller, a user.
* *Properties.* A failing property or pathway comes with a counterexample, built by
  following the formula. For example, for `leadsto`, the run up to the call, then a run
  that ends without the other call.
* *Correctness.* The program is correct when all of these hold:
  * the probes resolve and nothing pruned is used;
  * every contract is proven;
  * there is no deadlock, either at deployment or in the runs;
  * no run of the intents aborts, which would mean an intent's data lies outside a contract;
  * every property and every pathway holds.

  Only then does certification run.

### Time Complexity Certification

**Certification** follows CerCo's labelling approach. The compiler knows how many steps of
the compiled ambient system each construct takes (its cost label). It lifts these costs
back to the source:

* a test costs the maximum of its branches;
* a loop costs its iteration bound times its body, where the bound is known for counter
  loops `while (i < e)` (or `<=`, `>`, `>=`) that increment `i` by a constant exactly once;
  any other loop has no certified bound;
* a call adds the callee's cost.

Each function, and each user's whole computation, gets a symbolic formula in its inputs,
its big-O, and its worst case over the contract (`Compiled::costs`, `client_costs`). For
each intent, the driver also reports the following:

* the bound for its data;
* the steps measured in the run of that intent alone, which must not exceed the bound;
* the fee, which is the tariff times the bound, and the highest fee any data within the
  contract could reach.

From `examples/specs/shop.orch`:

```
== the users' computations
  alice -> Till.checkout
      cost: 18·max(0, items) + 19   O(items)
      worst case over the contract: 199 steps
      bound on this data: 91 steps; measured: 91..91
      fee: 0.182 (0.002 per step; at most 0.398 for any data in the contract)
```

The examples are:

* `examples/specs/data_mesh.orch`: Fig. 1 of Bergami (SOCA 2024), with three users, a
  discovered purchase, a forbidden `Gateway -> Reports` connection and a `leadsto` from
  reviews to learning;
* `shop.orch`: a loop over a probe;
* `records.orch`: a record crossing ontologies.

## Declarative requirements: Declare and HML equations, their graphs and traces

The language also has a declarative layer for requirements. It stays within HML.

**Declare clauses as HML formulas.** A Declare clause such as
`Response(call A.f where { A.f.x > 0 }, call B.g)` is an HML formula, so it can appear
wherever a formula can. The 19 templates of Table 1 of Bergami (GRADES-NDA 2023) are
available, each with its activities and their data conditions:

> `Init`, `End`, `Existence`, `Absence`, `Exactly`, `Precedence`, `ChainPrecedence`,
> `Response`, `ChainResponse`, `RespExistence`, `CoExistence`, `Succession`,
> `ChainSuccession`, `AltResponse`, `AltPrecedence`, `Choice`, `ExclChoice`,
> `NotCoExistence`, `NotSuccession`

Each template is first written in LTLf, then translated into HML by T:

| LTLf | HML |
|---|---|
| p | ∨_{a∋p} ⟨a⟩tt |
| ¬p | ∨_{a∌p} ⟨a⟩tt ∨ [-]ff |
| X φ | ⟨-⟩T(φ) |
| X̃ φ | [-]T(φ) |
| φ U ψ | μZ.(T(ψ) ∨ (T(φ) ∧ ⟨-⟩Z)) |
| φ R ψ | νZ.(T(ψ) ∧ (T(φ) ∨ [-]Z)) |

One adjustment: the positions here are states, and the last state carries no step. Where
LTLf has no position at all, a negated proposition holds vacuously, which is what the
`[-]ff` in the ¬p row says.

**Systems of equations.** `equations NAME { mu X = φ; nu Y = ψ; … }` declares equations.
All the blocks together form one mutually recursive system, solved by `solve_equations`.
The variables are plain identifiers, and properties may use them:

```
equations game {
  nu Kept = { World.enemy_hp in [0, 30] && World.entities in [2, 4] } and [-] Kept;
  mu Rendered = <call Render.render> tt or (<-> tt and [-] Rendered);
}
property health_kept : Kept;
```

**From a formula to a graph.** `generate NAME traces N length [a, b];` builds the graph of a
property or a variable. The pipeline is Declare → LTLf → HML (T) → graph, as follows:

* **States.** Each state is the formula still to satisfy, after the steps taken so far.
* **Edges.** Edges are steps. A step is described by which of the formula's activities it
  is (one representative label per activity, plus one label matching none of them). It is
  also described by the atoms of the data conditions: each variable's values are split
  at the constants it is compared with, as in the atomisation of the paper. Every atom
  comes with a witness payload.
* **Accepting states.** A state is accepting when the trace may end there.
* **Pruning.** States from which no accepting state can be reached are removed.
* **The first configuration.** A formula with data conditions on the initial state starts
  with an `@start` step that carries that first configuration.

**Data correlations through the Galois connection.** Data conditions can relate several
variables and several events, for example
`Response(call A.f where { A.f.x in [1, 5] }, call B.g where { B.g.y == A.f.x + 1 })`.
They are handled by an abstract domain of convex polyhedra (`spec/polyhedra.hpp`): a
polyhedron is a conjunction of linear constraints over rationals, manipulated exactly by
Fourier–Motzkin elimination. The Galois connection is the usual one: α maps a set of stores
to the smallest polyhedron containing it, and γ maps a polyhedron to its points. Negations,
`!=`, disjunctions and the complement of an interval are split into convex pieces, so α∘γ is
exact on the graph's conditions.

* **Steps.** A step is a combination of truth values of the conditions describing it, one
  convex piece of that combination each.
* **What a step writes.** A step writes its own payload: for `call S.f`, the variables
  `S.f.*` that its conditions mention. The other variables in its conditions (another
  event's payload) are only read, which is what makes a correlation. A step of no activity
  writes the variables no activity owns (the global state).
* **The data in the graph.** Each graph state carries a polyhedron. A step's effect is
  `post(P, W, C) = (∃W. P) ∧ C`, and a step whose result is empty is not an edge.
  `pre(Q, W, C) = ∃W. (C ∧ Q)` is its adjoint: the states from which the step can choose its
  values and land in Q. It is checked in `spec_tests` (post(P) meets Q exactly when P meets
  pre(Q), on every combination tested), and code generation will use it.
* **Trace values.** Values are found once per trace, so they stay consistent: each write
  creates a fresh copy of the variable, and a point of the conjunction of the steps' pieces
  is chosen, preferring integers. A step shows what it writes and the values it is
  correlated with:

```
trace: τ⟨call:A.f⟩{A.f.x=1} · τ⟨call:B.g⟩{B.g.y=2}
trace: τ⟨call:Render.render⟩{Render.render.x=1, World.player_x=1}
```

A condition that is not linear stays free (either truth value, no constraint on the data).

Traces are then generated as in the paper: a bounded BFS builds a trie of distinct
prefixes; from its deepest prefixes, simple paths lead to accepting states; those paths are
padded with circuits, using min-coin change, up to the length range. For the ECS example
below:

```
use_cases: Succession(call Projectiles.fire, call Entities.spawn) and Response(call Movement.move, ...)
  9 states (4 accepting, 0 pruned), 96 edges over 12 steps
  trace: τ⟨call:Projectiles.fire⟩ · τ⟨call:Entities.spawn⟩ · τ⟨call:Render.render⟩{Render.render.x=0}
```

**Poly-DECLARE: concurrent steps.** The declaration `concurrency polyadic;` adds steps with
several constituents, after Poly-DECLARE (Bergami et al., ComSIS):

* **Polyadic steps.** In the runs, two steps of different threads that are enabled together
  and commute (each one, then the other, reaches the same configuration either way) also
  happen as one step, labelled by both constituents joined by ` ‖ `. An activity holds of a
  step when some constituent matches it, and `together(a, b)` names a step with a
  constituent for each.
* **Precedences.** As Poly-DECLARE prescribes, a precedence is not released by a target
  that happens together with the activation. For example, `Precedence(A, B)` is
  ¬B W (A ∧ ¬B) instead of ¬B W A, and likewise for `Succession` and `AltPrecedence`.
* **Generation.** Pairs of activities become steps too, unless their constituents write the
  same variable: such a pair could not happen together.
* **The report.** It lists which calls happen together, and the steps enabled together that
  do not commute and touch the same variable. Two calls of the same function compete: the
  component serves one at a time, so the race is on the order, not the data.

In the shooter, the enemy's shot happens together with the damage
(`possibly <together(call Damage.apply, call Projectiles.fire)> tt`). The check-then-act
counterexample is now a single step: `{World.shot_team:=2} ‖ τ⟨call:Damage.apply⟩`.

The ComSIS paper's `All` variants (every constituent satisfies the condition, not just
one) are not added. Data conditions here are on the configuration after the step, which
all constituents share, so "some constituent" and "every constituent" coincide.

**Checking a Declare clause on the orchestration.** A clause holds at a state when every run
from that state satisfies it. The clause's graph is built over the steps that actually
occur in the LTS: each step is classified by which activities it is and which data
conditions hold after it. That graph then becomes mutually recursive HML equations, two
per graph state d:

* **Safety (ν).** S_d = (⟨-⟩tt ∨ acc_d) ∧ ⋀ [a](¬v ∨ S_δ): the run never takes a violating
  step, and ends accepted.
* **Liveness (μ).** L_d = acc_d ∨ (⟨-⟩tt ∧ ⋀ [a](¬v ∨ L_δ)): every run eventually reaches
  an accepting state.

These equations are solved together with everything else. A failing clause comes with a
counterexample from the product of the LTS and the graph: the run up to the violating
step, or a run that ends with the clause unsatisfied.

`spec_tests` checks the graphs against the templates' definitions. For all 20 clauses
tested (the 19 templates, some with counts), it compares the graph with a direct
implementation of the clause on every word of length up to 6 over {a, b, other}.

### The TBox: the structure of the data (optional)

Declare and HML describe behaviour. They cannot say what the data is made of: which
constituents an entity has, multiplicities, ownership, keys. An optional
`tbox bound N { … }` section states this with description-logic axioms (a SROIQ-like
fragment) over the concepts and fields of the ontologies.

The ontologies stay flat: no classes are added to them. Their fields are the roles, and
they contribute implicit axioms:

* a field of type T restricts its values: `C sub only "f" . T`;
* a field that is not a `LIST` has at most one value.

The available axioms are:

* inclusion (`sub`) and equivalence (`equiv`);
* `disjoint` concepts;
* `functional` and `irreflexive` roles, `disjointroles`;
* role inclusions and chains: `"Manages" then "Children" subrole "Manages"`;
* `key`.

Concepts are built from `top`, `bottom`, names, `not`, `and`, `or`, `some`, `only`,
`atleast`, `atmost`, `exactly`, datatypes and literal sets, and roles can be `inverse`.
Two kinds of question can be asked: `entails C sub D` and `witness C`.

**How it reasons: finite model finding.** A program's data is finite, so the question is
whether some interpretation with at most N individuals satisfies the axioms. Each question
is encoded in propositional logic and solved with CaDiCaL:

* one variable per individual and atomic concept;
* one per pair of individuals and object role;
* one per individual, value and data role;
* Tseitin variables for subconcepts, and sequential counters for number restrictions.

Values are the literals plus fresh values of each type. A model found proves the TBox
finitely satisfiable; finding none up to the bound is reported as just that. Witnesses are
subset-minimal: no fact can be dropped while keeping the others.

The report gives:

* consistency;
* the concept names with no model;
* the entailments;
* the witnesses, which show an entity's constituents, for example
  `"ProjectileEntity": #0 Entity with Components #1…#5 (Sprite, Projectile, Faction, Velocity, Position), each with its own Id`.

An inconsistent TBox, or an entailment that does not hold, blocks certification.

**Example: an Entity-Component-System shooter** (`examples/specs/ecs_shooter.orch`). This
example is after the Gemserk Components Engine, with flat ontologies (no classes):

* Entities are identifiers.
* Components (Position, Health, Faction, …) are variables of the `World` location.
* Systems are services (Movement, Projectiles, Collision, Damage, Render, an entity
  manager), driven by a game loop and an enemy AI running concurrently.

The use cases are Declare clauses:

* *Fire Projectile* includes *Spawn Entity*: `Succession(call Projectiles.fire, call Entities.spawn)`;
* *Render Frame* shows the moved character:
  `Succession(call Movement.move, call Render.render where { Render.render.x == World.player_x })`.

Some requirements come from the engine's TBox, for example `Entity ⊑ (=1 hasId)` and
`Func(hasComponent⁻)`.

Where Declare is too strict, HML is used instead. *Resolve Projectile Hit* includes *Apply
Damage* only for a hit, so `Response(resolve, apply)` fails on the runs where the enemy's
shot is the one in flight. The inclusion becomes a data condition on the step:
`always [call Damage.apply] { Collision.hit == 1 }`.

The checks also find a check-then-act race. The property
`always [call Damage.apply] { World.shot_team == 1 }` fails: the enemy's shot sets
`shot_team := 2` between the Collision check and the damage, and the counterexample shows
it. The example as written is certified.

### Code generation: While from the requirements

A function declared without a body (`function f(…) -> T requires …;`) has a fixed API and a
body to generate. A function the requirements call (or an intent uses) that is not declared at
all is created, with its API derived from the requirements. The generator
(`include/spec/generate.hpp`) builds the bodies as abstract syntax of the While language
(`Statement`, `Expr`, `Cond`) and adds them to the services. The result is then deployed and
verified like hand-written code; `orchestrate` prints it in the language's own syntax. The
generator works after the TBox, the data correlations and Poly-DECLARE, because it relies on
all three.

How each part of the code is chosen:

* **Who calls whom.** An explicit link `<link A.f -> B.g>` decides first. Otherwise an
  inclusion decides (`Response`, `Succession`, … from `call A.f` to `call B.g`); the includer
  closest to the users wins.
* **The order of the calls.** A topological sort of the `Precedence`-family clauses.
* **The arguments.** Each comes from the polyhedron of the call's conditions (the `where` of
  an inclusion's target, and `always [call B.g] {…}`): an equality, else a constant point,
  else a bound, else a variable of the same name. If none of these exists, the parameter
  becomes an input of an open API; with a fixed API, the generation stops (`fixed_api`).
* **The guard.** The rest of the polyhedron, `∃params.P`, becomes the guard. On a call,
  `old(x)` is `x` as the caller saw it when it was called, captured atomically at the start.
  A guard on it is not racy, as the ECS example shows. A guard on the location's current
  state is tested atomically into a flag first.
* **The effect.** The conditions on the return (`always [return S.f] {…}`) become one atomic
  read-modify-write:
  * `old(x)` of a variable the function writes is captured inside the update;
  * the equalities become assignments, clamped into the variables' invariants;
  * the function's view of the result is stored in the `f_result` local.

  Each equality writes a variable whose `old` value the function keeps, otherwise a variable
  that no other function writes.
* **Preconditions.** A parameter of an open API that is passed on unchanged inherits the
  callee's `requires`.

Each choice is recorded as a `gen::Decision`, and each impossibility as a `gen::Failure`:

* no caller;
* a cyclic order;
* contradictory data;
* a guard that is not visible;
* a fixed API without an argument;
* an unknown function.

Both refer to the functions (`FunctionRef`), conditions, expressions and polyhedra involved. A
failure stops the deployment.

**How a condition on a call or a return is read.** It is read in one function's scope: on a
return, the function's own; on a call, its caller's, when one function makes that call.

| In the condition | What it reads |
|---|---|
| `old(X)` | The ghost that function keeps (shown as `old(X, S.f)`) |
| `T.h.result` | The local where that function keeps its own call's result |
| A location variable `X`, on a return | The snapshot of the function's atomic effect (`new(X, S.f)`) |

So a condition is checked against what the function itself saw and did, not against what a
concurrent step did since.

**Example** (`examples/specs/ecs_generated.orch`). This is the ECS shooter with the systems'
APIs only, and with no game loop or enemy AI. The use cases and the effects are given as
requirements. The generated code is certified, and the users get the same answers as with the
hand-written game (20 or 30, and 3 or 4). `tests/test_spec.cpp` prints the generated services,
puts them back in the source, and checks that the result parses, deploys and verifies as it is.

**Locations from the rules.** A target `X.v`, where `X` is neither a service nor a user, is a
variable of the location `X`. A location that is not declared is created, with its variables
taken from the rules:

* the initial value comes from a property that is a data condition (`{ X.v == k && … }`, which
  holds at the start);
* the invariant comes from a property `always { X.v in [a, b] && … }`.

Both properties are then also verified.

### Placement: activities aligned with the services

The rules may name activities instead of functions. Examples are `call fire_projectile`,
`fire_projectile.team`, `link resolve_hit -> apply_damage` and
`intent player : tick_game(1)`. An endpoint that is not a declared service is such an
activity. The placement (`include/spec/place.hpp`) chooses a service for each activity. The
activity then becomes the function `S.<verb>`, where the verb is the first word of the
activity's name (use cases are named verb_object). The rules are rewritten, and the generator
builds the code.

Each activity is a concept of the hub ontology. Its fields are the data its steps carry in the
rules: its own data, and the location variables its conditions mention. A candidate service is
scored by two costs:

* the bigram alignment of the activity's words with the service's name;
* the alignment of the activity's concept with the service's ontology (`onto::OntologyAlignment`,
  min-cost max-flow), or 1 if the service has no ontology.

The cost is the mean of the two. Candidates are filtered and ordered as follows:

1. **Logic, first.** An activity whose return conditions mention a location's variables can be
   placed only in a service at that location.
2. **The threshold.** An activity with no candidate within `threshold` (default 1) stops the
   placement.
3. **The order, after Chondamrongkul & Sun.** Placements are tried in this order:
   * fewest declared services left dead;
   * then fewest activities sharing a service;
   * then lowest cost.

   The first placement whose generated code is certified is chosen.

### Control test: the ECS shooter, derived

`test_control` in `tests/test_spec.cpp` compares the hand-written `ecs_shooter.orch` (R) with
two derived versions:

* **(D)** `ecs_declarative.orch`: the TBox and the rules only, with no ontology, location or
  service.
* **(S)** `ecs_placed.orch`: the ontologies and the services' names, with the same rules over
  activities.

| | functions in R's service | call graph (Jaccard) | APIs | answers | TBox | steps |
|---|---|---|---|---|---|---|
| D | 8/8 | 1.00 | 8/8 | R's | consistent, entailments hold | ×1.21 |
| S | 8/8 | 1.00 | 8/8 | R's | consistent, entailments hold | ×1.21 |

The extra steps come from the generated code's ghosts and snapshots. D also reconstructs R's
locations: the same variables, initial values and invariants.

**A second control: a house scene** (`house_scene.orch` R, `house_declarative.orch` D,
`house_placed.orch` S, `test_house` in `tests/test_spec.cpp`).
* **Entities and components:** the entities of a house are a flooring, a wall standing on it, a
  door in the wall and a flight of stairs. Their components (Position, Length, Floor, OnWall,
  Connects) are the variables of the location `Scene`, and the TBox describes them (a `Door` is an
  entity with an `OnWall` component, `Stairs` have at least 3 components).
* **Systems:** `Walls.move` (the door goes with its wall), `Doors.slide`, `Stairs.move` and
  `Stairs.connect`.
* **Checks at the boundaries:** every change goes through `Layout`, which checks it first.
  `shift`: the wall stays on its flooring. `slide`: the door stays on its wall, so adjacent to the
  flooring. `place`: the stairs stay on the flooring. `join`: the stairs connect two consecutive
  floors of the house. A failed check rejects the change: the system is not called, nothing is
  updated, and the agent gets the position as it was.
* **External agents:** a designer (`Editor.edit`: shift the wall, slide the door, redraw) and a
  builder (`Builder.build`: join floors, place the stairs).

The `outside` builder asks to join floors 2 and 3 of a three-floor house and is rejected. The two
builders race for the stairs, which the answers show (`60 70`, `50 60`): those accesses are
locked, so this is a choice of order, not a data race.

| | functions in R's service | call graph (Jaccard) | APIs | answers | TBox | steps |
|---|---|---|---|---|---|---|
| D | 11/11 | 1.00 | 11/11 | R's | consistent, entailments hold | ×1.20 |
| S | 11/11 | 1.00 | 11/11 | R's | consistent, entailments hold | ×1.20 |

In D the checks are guards on conditional calls (`always [call Walls.move] { … }` with
`possibly <link Layout.shift -> Walls.move> tt`), which the generator turns into an atomic test
into a flag and a guarded call. In S the activities are `shift_layout`, `move_wall`,
`slide_door`, `connect_stairs`, …, and the placement puts each in R's service.

Two observations follow from the test:

* **Names carry the alignment.** In S, `resolve_hit` does not align with `Collision` by name.
  It is placed there by minimal refactoring, since otherwise `Collision` would be dead. The hub
  concepts do not tell the World systems apart, because they share the flat "Components"
  ontology.
* **Certification does not check the architecture.** In the negative control, the activities
  have opaque names. Only 3 of the 8 activities land in R's service, yet the code is still
  certified: the generated code meets the rules wherever it is placed. Only the pathways
  constrain the architecture.

## The IDE and dashboard (tools/ide)

A browser IDE for the orchestration language, and a dashboard of what compiling a specification
produces. The server is in Python (FastAPI). It calls the C++ library itself through a Python
module built with nanobind (`python/formallogic_module.cpp`, over `include/spec/ide.hpp`).

```sh
pip install -r tools/ide/requirements.txt              # fastapi, uvicorn, pydantic, nanobind
cmake -S . -B build-py -DFORMALLOGIC_PYTHON=ON && cmake --build build-py --target formallogic
(cd tools/ide && npm install --ignore-scripts)          # Monaco, Cytoscape and layouts, the PlantUML jar
FORMALLOGIC_BUILD=build-py python3 tools/ide/server.py --root examples/specs
# then open http://127.0.0.1:8765  (?file=ecs_placed.orch&compile=1 opens and compiles a file)
```

The JavaScript libraries are installed by npm and served from `node_modules`, so the IDE works
offline. The PlantUML jar comes from the npm package `node-plantuml-latest`; set
`PLANTUML_JAR` to use another one. The server only reads and writes files under `--root`.

### `@inject "file"`

A specification can be split into files. `@inject "path"` (optionally followed by `;`) is
replaced by the content of the file, with the path relative to the injecting file, and
injected files can inject others. A file that injects itself, directly or through others, is
an error at the directive that closes the cycle; so is a file that cannot be read. Errors in
an injected file are reported at their own file, line and column. `orchestrate SPEC --expand`
prints the expanded text. `examples/specs/ecs_injected/` is `ecs_shooter.orch` split into
seven files.

### The editor

* Syntax highlighting for the language: keywords, Declare templates, native types, and
  `@inject`.
* Files can be created, saved, saved as, and opened from the root folder.
* Opening a file crawls its injections. The left bar shows them as a tree in inclusion order,
  marking the ones that are circular or cannot be read.
* Syntax errors get a red squiggle in the file they are in, including unsaved buffers and
  injected files, and are also listed below the editor.
* Hints come from the keywords and from the declarations of the specification:
  * after `call S.`: S's functions, inserted with their parameters;
  * after `S.f.`: the parameters and the result;
  * after `L.`: the location's variables, with their initial values and ranges;
  * inside `probe "`: the functions by name;
  * inside `@inject "`: the files.
* Hovering a name shows its declaration.
* Ctrl+click on `@inject "file"` opens the file; on a name, it opens the name's declaration.

### The dashboard (after ▶ Compile)

1. **Specification.** The specification as it is deployed, with every injection expanded and
   one block per declaration. For a declarative specification (D or S above) this is the
   specification generated from it:
   * the derived locations and variables;
   * the services with their functions' While code;
   * the rules rewritten over the placed functions.

   Each block lists where it comes from (its own declaration, or the rules it was generated
   from). Ctrl+click opens that place in the editor. The generated specification parses,
   deploys and certifies as it is: `orchestrate SPEC --deployed` prints it, and a test checks
   this for D and S.
2. **Alignments.**
   * First, the ontologies are drawn as a graph whose edges show the cost of aligning each
     pair, from green (low) to red (high).
   * Choosing A and then B (two clicks, or the two menus) draws the two ontologies side by
     side as knowledge graphs: concepts are circles, and fields are labelled edges. Dashed
     edges join the aligned concepts, coloured by cost.
   * Hovering an alignment edge shows the selected alignment, with its field correspondences.
   * The right pane lists every correspondence with its cost, the probes resolved by
     alignment, and the connections between services with the alignments they rest on.
   * Ctrl+click on a concept or field goes to its declaration in the Specification view.
3. **Ontologies.** An accordion with one entity-relationship diagram per ontology (for a fully
   declarative specification, which declares none, the ontology its TBox describes: its
   concepts, a field per role restriction, inverse roles on their fillers, `C ⊑ D` drawn as an
   "is a" arrow):
   * concepts are entities;
   * native fields are attributes, with a double border for lists;
   * fields typed by another concept are relationships, 1:1 or 1:N for lists.

   Clicking an element opens its declaration.
4. **Components.** A PlantUML component diagram, rendered by the jar:
   * users are stick figures;
   * services sit inside their locations;
   * calls are labelled by function, and a call resolved by a probe is coloured by its
     alignment cost;
   * forbidden connections are red and dashed.

   Clicking an element goes to its declaration in the Specification view. The PlantUML text is
   one click away.
5. **Runs.** The runs of the intents, as a hierarchical graph:
   * At the top are the users (stick figures) and the services, collapsed, with the calls
     between them. Each call is labelled by its activity, counted, and coloured by alignment
     cost when a probe chose it. A function's CerCo bound is shown on the function.
   * ⊞ / ⊟ (double-click, or the Hierarchy list) expand a service into its functions, and a
     function into its own computation: its distinct steps (calls, assignments, locks,
     returns) and which step follows which, with only other functions' steps in between.
   * Hovering a node lists the registers with their values at the current state, and the
     services it shares states with. Hovering a step shows the registers it reads and writes.
     Clicking a register name goes to where it is declared.
   * The right pane lists the conditions. Hovering a `require` highlights a shortest run to
     the connection. Hovering a `forbid` draws a thick, blinking red edge between the two
     services. Hovering a property highlights the states that satisfy it and the steps it is
     about.
   * **Replay.** Checkboxes activate users, and menus set their activation order. ⏯, ▶, ◀
     and ⏮ walk through a run of the LTS. You can choose the next step from those enabled;
     by default it is the earliest user's.
   * During the replay, a service expands when it is called and collapses when its calls have
     returned. The pane shows each user's open calls, the registers (changed ones highlighted),
     and the cost so far for each user (steps, fee) next to the certified bound.
6. **Christine.** The Christine functions called by each service, compiled into it (see
   [Christine](#christine-a-theorem-prover-in-the-orchestration-language)).
7. **Report.** The report of `orchestrate`.

`tools/ide/test_ide.py` drives Chromium through all of this with playwright.

### Generate CAF (C++)

The toolbar's **Generate CAF (C++)** button (or `orchestrate SPEC --caf DIR`) writes the
deployed architecture as a C++ project on the [C++ Actor Framework](https://www.actor-framework.org)
into a folder chosen in a dialog: an empty or new folder, or one holding an earlier generated
project (which is overwritten). Nothing else is ever overwritten. The project contains:

* `caf/`: the sources of CAF 1.2.0 (core, io), copied from formallogic's submodule
  `submodules/actor-framework`. `CMakeLists.txt` builds them with the project
  (`add_subdirectory`, static), so the project depends on nothing but a compiler and CMake;
  `-DNAME_SYSTEM_CAF=ON` uses an installed CAF instead. A `Makefile` wraps it: `make`
  (`JOBS=2` parallel compilations by default: CAF's take about 1 GB each), `make run`, `make
  check`.
* `cluster.ini`:
  * `[cluster] num_workers` sets the scheduler's threads.
  * `nodes = ["host:port", …]` lists the nodes. Empty means every location runs in this process
    as local actors.
  * `[placement] Location = i` puts a location on a node (round robin by default).
  * Each location is published (middleman) at its node's port plus its index. Run `NAME
    --node=i` on each node, then `NAME`, the terminal, which reaches them with `remote_actor`.
* `src/architecture.cpp` holds one class per location. Each class holds the location's
  variables and the state of its services. The While bodies are translated statement by
  statement, with:
  * the same safe mathematics (`runtime/mdf`, copied from this library);
  * the contracts and the location invariants checked at run time;
  * the probes resolved as at deployment, and records mapped by the alignment.
* `src/main.cpp` runs one blocking actor per location. A call to another location is a request
  to its actor; a call within the location is direct.
* `NAME_local` runs the same code without actors, so it needs no CAF.
* The control terminal is an interpreter of calls:
  * `S.f(1, 2)` calls a microservice function.
  * `alice` runs a client with its data. Clients are parametric: `alice(10, 3)` runs it on other
    arguments.
  * `list` shows the functions and clients; `check` runs every client against the simulation.
  * `lts S.f` (or `lts alice`) shows a function or client as a parametric automaton (below).
  * Each call prints its result, the predicted cost (the certified CerCo bound) against the
    actual steps, the services involved, and the runtime errors (each listed once, with a
    count). A call outside its contract is flagged, since the bound does not hold there.

The actual steps are counted with the certification's cost model (`ambient/architecture.cpp`), so
the two can be compared. In the examples they agree exactly, except where the bound is not tight
(loops with early exits, Christine). The test `tests/test_caf.sh` (ctest `caf_projects`, labelled
`slow`) covers every specification in `examples/specs`: it generates and builds the project,
checks that each client answers as `orchestrate`'s simulation does, and that it stays within its
bound. The ctest `caf_actors` does the same through the actors, with CAF built once from the
submodule (`CAF=submodule`; `CAF=subdir` builds each project's own `caf/`, `CAF_ROOT=prefix`
uses an installed CAF).  A Christine call is a C++ function of the project, written from its
private While function; it counts its blocks, so predicted and actual cost compare.

### Parametric automata (registers, transactions)

The clients are parametric functions, `alice(x1, x2)`, and every function is an automaton over
registers with no value, as in fresh-register automata (`spec::ParametricLts`,
`orchestrate --parametric`, the IDE's **Parametric** tab, `lts` in the CAF terminal):

* the registers are the parameters, the locals, the records and the location's variables;
* a transition is a transaction: a guard, the updates of a run of local steps, and at most one
  communication (a call, with the function a probe was resolved to);
* a branch is two transitions into one join, and a loop is a cycle: nothing is unrolled, and
  no number is instantiated;
* the automata compose by their calls, so no interleaving is expanded.

```
Till.checkout(items, each) at Front: 4 states, 4 transitions; registers items, each, i, got, total
  q0(start) -> q1: {i := 0; total := 0}
  q1 -> q2: [i < items] got := Warehouse.take(amount = each)
  q2 -> q1: {total := (total + got); i := (i + 1)}
  q1 -> q3(end): [¬i < items] {return total}
client alice(x1, x2): 2 states, 1 transitions; registers x1, x2, result
  q0(start) -> q1(end): result := Till.checkout(x1, x2)
```

Shop's four automata have 11 states in all; the runs of its two clients' data have 1636, and
the global symbolic semantics (`amb::symbolic_lts`, registers as classes but every interleaving
and every undecided test expanded) is larger still.

**The runs, reduced.** The LTS the logic is checked on is the Multi-CCS one, reduced by
partial order (`amb::Options::private_registers`, ample sets of one process):
* a process's own steps commute with every other step when they only touch registers private to
  it (a component serves one invocation at a time; a messenger's payload belongs to its one call)
  and raise no event a formula observes: its assignments, its input reads, its tests on private
  registers (all the alternatives of a choice, chosen among the enabled steps), and the `go#k`
  handshake of a reply with its one caller;
* such a step is the only one taken from a state; a synchronisation, a messenger's move, an
  abort, and every access to a location variable keep all their interleavings -- every race;
* the cycle proviso holds because every loop terminates (the reduction of tests is on only when
  every function's CerCo bound is finite).

`tests/test_christine_spec.cpp` (`reduction`) checks that answers, measured costs and every
property's verdict are the same with and without it (`RunOptions::reduce`):

| example | every interleaving | reduced |
|---|---|---|
| shop | 1636 states | 407 |
| data_mesh | 18443 | 2667 |
| ecs_shooter | 3320 | 2625 |
| ecs_placed | 5436 | 4526 |

The IDE's **Runs** draw this same LTS, with its chains of plain steps merged (a state with one
step in and one out, of one location, is not a choice point: merging it keeps the branching
structure); *every step* shows it unmerged.

**The compiled system in LaTeX.** The IDE's **LaTeX** tab renders (KaTeX) what the logic is
checked on: the global term -- the locations', clients' and messengers' ambients, in parallel --
every process definition (each component's server `Srv:C` with its functions' bodies and
continuations, the clients, the locks of the location variables, the openers of the messengers),
and the registers (owner, private to, initial value, payload).  Every action knows the statement it
was compiled from (`amb::Action::line`, `origin`, set by the compiler per statement): hovering it
shows the statement, clicking it opens the editor there -- the statement of that component, not a
process variable.  Clicking a definition's name selects its component (or client, or location) in
the Components diagram; clicking a reference to a definition scrolls to it.  *Copy LaTeX* gives an
`align*` block of all of it, without the IDE's links.

**Races refuse the orchestration.** Two processes (components of one location), the same location
variable, not both in a critical section (`atomic`, or the automatic locks), one access a write:
that suffices, and nothing is certified, deployed or generated (`Report::races`, `caf::generate`
refuses). When the runs reach a state where both accesses are enabled, the race comes with the
schedule that reaches it (`tests/specs/racy.orch`):

```
RACE -- race on Shelf.count: after the schedule
    1. client_alice: τ {read client_alice.arg1=2}
    …
    14. Shelf: τ⟨call:Remover.remove⟩ @link:bob->Remover.remove {Remover.remove.n:=1}
  both are enabled, in either order:
    Shelf: τ [!(Shelf.count>=Remover.remove.n)]
    Shelf: τ {Shelf.count:=2}
```

### For every value of the clients' parameters (parametric verification)

The clients are parametric use cases: an orchestration that is incorrect for some data in the
contracts is refused *before* any data is given, not only when the data written happen to show it
(`spec/symbolic.hpp`, `Report::parametric_*`):

* a client reads its arguments as parameters (`$client_alice.arg1`), with its contract as their
  constraints; every register holds a linear expression over the parameters, and a state carries a
  path condition (a conjunction, decided by Fourier–Motzkin on the rationals, tightened to the
  integers); a test splits a state only when the path condition does not decide it, `min`, `max`,
  `abs` by cases, a non-linear function (a Christine function included) by the values the
  contracts leave it (at most 64), else a fresh symbol (an over-approximation, noted);
* **the fold** (the registry kept compact): the live variables -- the backward, may instance of the
  monotone framework (`mdf::fixed`, the Matita dataflow library) on the flow graph of the compiled
  processes -- decide which registers some process may still read before overwriting them; the
  others leave the registry, and the constraints on the parameters no register holds any more are
  projected away (each edge keeps what was forgotten, so a counterexample's instance is the
  conjunction along its run);
* every state is split on the formulas' data conditions (Declare's `where` included), so each is
  decided in every state;
* **the quotient**: the properties and pathways are checked on the parametric runs modulo
  divergence-preserving branching bisimilarity (`spec/bisim.hpp`: τ-loops collapsed by Tarjan,
  then signature refinement bottom-up in the τ-topological order, as in Blom–Orzan and Boulgakov,
  Gibson-Robinson & Roscoe); a step is τ unless a formula names it, a state's label is the
  valuation of the atoms -- shop's 10663 parametric states are 119 classes;
* a failure gives an instance: shop with `requires items in [0, 10]` is refused with
  `client_alice.arg1 = 0, …` -- the till never reaches the warehouse for 0 items -- although the
  data written (4 and 2 items) pass;
* the exploration is bounded (`RunOptions::parametric_max_states`, `parametric_seconds`,
  `orchestrate --parametric-states N --parametric-seconds S`); past the bound an invariant broken on
  a state reached is still a counterexample, and the rest is verified for the data written only.

**Atomic blocks are transactions.** An `atomic` block with no call and no loop is one Multi-CCS
transaction (strong prefixes from its locks through its body): its intermediate states are nobody's.
The parametric runs found why it matters: `house_scene`'s `Walls.move` moved the wall, then the
door, and `door_on_wall` saw the state in between for any delta from 6 to 10 (the delta written, 5,
kept the door exactly on the wall's edge).

### Dead code, relative to the clients' API

The clients are the only entry points, so the code no client's chain of calls can run is removed
from the deployed specification -- and so from all that is generated from it: the code compiled,
run and verified, the CAF project, the component diagram, the LaTeX of the processes
(`amb::arch::dead_code`, `Report::dead_code`, `RunOptions::eliminate_dead`).  It is an abstract
interpretation on the intervals (the Galois connection of `mdf/interval.hpp`, the abstract stores
and tests of `mdf/contract.hpp`), forward and interprocedural:

* each function starts from its contract; a client's function from the client's contract;
* a call passes its abstract arguments, met with the callee's `requires`, to the callee's entry
  (a worklist to the least fixpoint, widened);
* a location variable is read as its invariant (other processes may change it), a call's result as
  the callee's `ensures`;
* a test whose abstract filter is empty on one side has a dead branch, for every instance; a loop
  false at its entry never runs; the functions, services and location variables no reached code
  uses are dead too.

`tests/specs/dead.orch`: `Stock.reserve` caps bulk orders (`n > 10`) -- live for its own contract
`[0, 20]`, dead for its only client, which orders 1 to 5 items; `Stock.restock`, the service
`Audit` and the variable `audits` are reached by nobody:

```
== dead code, relative to the clients' API (removed from the deployed specification)
  Stock.reserve, line 15: the test is false for every instance -- its then-branch removed
  Stock.restock: no client reaches it -- removed
  Audit.count: no client reaches it -- removed
  service Audit: none of its functions is reached -- removed
  variable Shop.audits: no reached code uses it -- removed
```

## Christine: a theorem prover in the orchestration language

`include/christine`, `src/christine`, `christine/` (the library and the tests),
`tools/christine.cpp`.  A C++ port of the whole of
[Christine](https://github.com/groupoid/christine) 0.3.11 (Groupoid Infinity, DHARMA License):
the lexer and layout, the parser of its Coq 6.3 syntax, the desugaring, the type checker of
its calculus of inductive constructions (CoC + CIC), the tactics, the module loader, and the
REPL.

```
christine                          the REPL: Theorem … tactics … Qed., Print, expressions, :trace e
christine test FILE…               checks modules, printing what `mix christine.test` prints
christine --original test FILE…    the same, desugaring as the original does
```

**Faithful, then corrected.** With `--original` (`christine::options().original_desugaring`) the
port prints, byte for byte, what the original prints on its library and tests (`christine/golden`,
captured from `mix christine.test`).  The original has bugs, which the default mode corrects
(`christine/expected` holds its outputs; `christine/corrected` the original's test proofs that
were only accepted because of them):

| the original | corrected |
|---|---|
| a recursive call `f … k …` becomes the induction hypothesis `ih_k`, computed with the outer call's other arguments: `beq_nat 3 3 = false`, `minus 5 2 = 5`, `max 3 7 = 10` | a recursive definition is a fixpoint whose recursive calls stay calls, unfolded when the decreasing argument is a constructor (Coq's guarded reduction) |
| for each constructor, the first branch naming it (`Succ Zero` hides `Succ (Succ k)`); no variable or `_` patterns | nested, numeric, variable and wildcard patterns compiled row by row into eliminators |
| `induction` substitutes the case into its own binders: the hypothesis `IHn` *is* the goal, so any step closes with `rewrite IHn` (three test proofs relied on it) | sound induction hypotheses |
| `rewrite` proves with a placeholder (`rewrite_H …`) | the first instance rewritten, all its occurrences replaced, proved by `eq_ind` (under the goal's ∀ binders) |
| no elimination principles | `I_ind`, `I_rect` generated from each inductive type's arity, as Matita and Coq do: `eq_ind : ∀A x. ∀P : A → Prop. P x → ∀y. eq A x y → P y` (Leibniz) |
| `intro y` on `∀x, P x` leaves `P x`; an eliminator drops its arguments | renamed; applied |

Also added: the tactics `change` (Matita's `change with`), `elim`, `unfold`; the kernel checks of
Asperti, Ricciotti, Sacerdoti Coen, Tassi, *A compact kernel for the calculus of inductive
constructions* (Sadhana 2009): strict positivity of the constructors (§6.2) and *guarded by
destructors* (§6.3: every recursive call on a variable taken apart from the same parameter).
With them a definition is total, and a proof computes: `plus_comm 2 3`, `mult_plus_distr_l 2 1 1`
reduce to `eq_refl`.  `christine/corrected/test/Matita/Tutorial.christine` checks the examples of
the Matita tutorial (Asperti, Ricciotti, Sacerdoti Coen, JFR 2014): `opposite`, `add_comm`,
`sym_eq`, `trans_eq`, `eq_f` by `eq_ind`, Leibniz's equality `∀P. P x → P y` equivalent to `eq`,
`not_eq_O_S` by strong elimination.

**COtt.** `christine::HeadReduction` (`include/christine/semantics.hpp`) is the head reduction
as a COtt small-step semantics (δ, ζ, β, μ, ι, ν, κ); `:trace e` in the REPL prints its steps.

### In the orchestration language (an optional extension)

```
christine { Module Stats. … }         a module, in Christine's syntax
christine "Stats.christine";          a module's file
@inject "Stats.christine";            the same: an injected .christine file is a module
… r := Stats.sum_upto(a) + Coq.minus(a, b); ok := Stats.plus_0_r(a); …
```

The modules are checked by Christine first: one that does not check stops everything, with the
error at its declaration in its file (in the IDE, a marker there).  Their functions and proven
theorems are called from the While bodies of the services' functions -- `M.f(…)`, or `f(…)`
when `f` is not a function of the language (`fact` is the language's: `Stats.fact` is
Christine's) -- and only there; Christine calls only Christine.  Each function is verified and
compiled once, outside the LTS, into a private While function of the calling service
(`spec/christine.hpp`): not in the service's API, not aligned, not callable by clients.  In the
LTS a call is **one step**, `x := Stats.sum_upto(a)`, which runs the verified machine to its
result (`mdf::Extern`: an external function of the While language, memoised).  The step's label
carries the blocks the machine ran (`{cost +95}`), which the measured runs add, and the
assignment carries the certified bound, which the CerCo certifier adds.  So the Christine
machine never enters the state space: the stats example went from about 9 s to 0.17 s.

* **Extraction.** The definition is lowered to a first-order functional program: types and
  proofs erased (parameters whose type is a sort or a proposition), non-recursive definitions
  inlined, fixpoints specialised for the functions they are given (`map f l`), eliminators as
  matches.  A theorem is a proposition: its proof is erased, and the call returns 1.
* **Data.** Every value is a natural number: a Peano type is its numeral, an enumeration
  (`bool`) its constructor's index, any other inductive type the pairing
  ⟨c, ⟨a1, ⟨…, ak⟩⟩⟩ with ⟨x, y⟩ = [K zeros][1][L in K bits][x in L bits][y] (L the bit length of
  x, K that of L): additive in its components up to 2·log log, so a list of n elements takes
  O(n) bits.  Arguments are taken as ⌊max(0, x)⌋.
* **Execution.** The program is compiled to blocks; a call pushes the registers live after it
  and its continuation on a stack (one number).  One step runs one block: the machine is a COtt
  small-step semantics (`spec::chr::BlockMachine`), and the While code is the same machine,
  `while (pc != 0) { if (pc <= m) … }`, one iteration per block.
* **Cost: CerCo on Christine, Θ.** A total function has a bound in its arguments that is
  **tight**: Θ of the worst case for the arguments' measures (`Certificate::tight`,
  `amb::cost::theta`).  Each value has four measures: its value (for a structure: the largest
  number it holds), its bit length, its **size** (the constructors along its recursive
  positions: the activations of a structural recursion over it) and its **height** (the
  longest such path: the levels).  A number has size and height 0.  Then, by the cases of the
  Master theorem:
  * *structural recursion, one call per activation* (lists, Peano numbers): size + 1
    activations, each charged its largest cost.  For a polynomial cost, Σ_{i≤n} F(i) and n·F(n)
    have the same order.
  * *divide and conquer on disjoint parts* (trees, Akra–Bazzi): when an activation's cost is
    linear in its calls' results, and these are affine in their parts' sizes, the sum over the
    activations of a part's size is a sum over the levels of at most the size, so it is at most
    (size + 1)·(height + 1).  That is size·log size for balanced trees and size² for a comb:
    tight either way (`size (full n)`: Θ(2ⁿ·n)).
  * *subtract and conquer, a ≥ 2 calls on the same part* (`full n`: `node (full k) n (full k)`):
    T(n) = a·T(n-1) + f(n) is Θ(aⁿ) when f does not grow with n (the cost language has 2^x).
    Results that add several calls grow by aⁿ; results that keep one (a height) grow linearly.

  The other arguments grow additively along the recursion (x' ≤ max(x + g, k)), and results are a
  base case plus a step per level.  The bit lengths alone (which only bound the values the
  machine handles) keep the logarithmic terms of the pairing, with the Master theorem's first
  case: S ≤ A + B·log₂(S + 1) ⇒ S ≤ 2A + 4B·log₂(4B + 2) + 2.  Where no polynomial or exponential
  form exists (`fact`: `fact k · k`) but the contract bounds the arguments, the worst case is
  certified by running the machine on every input of the contract (exact, so tight too).
  `tests/test_christine_spec.cpp` (`theta`) checks, for eight functions, that the bound is marked
  tight, has the expected order, is never below the blocks run, and that bound / blocks settles
  at a constant (1.2 for `double`, 1.6 for `len_rev`, 2.4 for `sum_upto`, 1.6 for `full`, about 9
  for `size (full n)` and `comb_size`, about 15 for `comb_sum`).

`examples/specs/christine.orch` (`christine_injected/` with the module injected):

```
== Christine, compiled into the services (private functions)
  Calc: Coq.minus : (n : nat) -> (m : nat) -> nat
      called from Calc.compute
      certified: at most 10·@0 + 12 blocks   Θ(@0)
  Calc: Stats.fact : (n : nat) -> nat
      note: certified by running the machine (COtt) on each of the 6 inputs of the contract: at most 950 blocks
  Calc: Stats.plus_0_r : (n : nat) -> eq nat (plus n Zero) n   (a theorem: returns 1)
  Calc: Stats.sum_upto : (n : nat) -> nat
      certified: at most 6·@0 + (@0 + 3)·(max(0, 6·(max(0, @0) + 1)) + 7) + 9 blocks   Θ(@0²)
  …
  user (Calc.compute) answers: 14
```

A bound is tight for the measures of its arguments, and it can lose that tightness only by
composition: a consumer is charged the worst case for the sizes it is given, whatever shape the
producer gives them.  In the IDE, the **Christine** tab shows, per service, the private While function of each
Christine function it calls, its type, the extracted program, its certified bound and its
notes; `.christine` files are edited with Christine's highlighting.


## Small-step semantics of the While language (on COtt)

`mdf::sos::WhileSemantics` is a COtt `small_step_semantics<Config, Step>`. It implements the
structural operational semantics of Nielson & Nielson (*Semantics with Applications*) for the
While language as extended above, with values from the numeric tower:

| Rule | Transition |
|---|---|
| `[ass]` | ⟨x := a, σ⟩ ⇒ σ[x ↦ A⟦a⟧σ] |
| `[skip]` | ⟨skip, σ⟩ ⇒ σ |
| `[comp¹]` | ⟨S₁; S₂, σ⟩ ⇒ ⟨S₁′; S₂, σ′⟩ if ⟨S₁, σ⟩ ⇒ ⟨S₁′, σ′⟩ |
| `[comp²]` | ⟨S₁; S₂, σ⟩ ⇒ ⟨S₂, σ′⟩ if ⟨S₁, σ⟩ ⇒ σ′ |
| `[if-tt]`, `[if-ff]` | ⟨if b then S₁ else S₂, σ⟩ ⇒ ⟨S₁, σ⟩ / ⟨S₂, σ⟩ by B⟦b⟧σ |
| `[while]` | ⟨while b do S, σ⟩ ⇒ ⟨if b then (S; while b do S) else skip, σ⟩ |

* **Configurations** (`Config`) are ⟨S, σ⟩ on labelled statements, or a final σ. The `if` and
  `skip` produced by unfolding a loop keep the loop's label.
* **Each transition is labelled** by a `Step`:
  * the axiom at the leaf of its derivation (`ass`, `skip`, `if-tt`, `if-ff`, `while`);
  * the action, as in program graphs (`x1:=sqrt(x1)`, `x2>=x1`, `!(x2>=x1)`, `skip`, `while`);
  * the label of the block, matching the labels of the dataflow analyses;
  * the **admissible** flag of the evaluation, with its reason.
* `derive(program, σ)` gives the derivation sequence γ₀ ⇒ γ₁ ⇒ …
* `configuration_lts(program, σ, max_configs)` explores the configurations with COtt's
  `visit` and returns them as an HML `LTS`. Inadmissible steps carry actions ending in
  ` [inadmissible]` (`inadmissible_actions(lts)`), so you can check, for example:

```cpp
auto g = sos::configuration_lts(program, sigma);
StringSet B = sos::inadmissible_actions(g.lts);
bool safe       = holds(g.lts, {inv(0, F::LBOX(B, F::FALSEHOOD()))}).count(g.initial);   // no bad step ever
bool terminates = holds(g.lts, {even(0, F::LBOX(Act(true), F::FALSEHOOD()))}).count(g.initial);
```

The semantics is checked against the interpreter (`tests/test_sos.cpp`). Over 15 programs
and 4 initial stores each, both give the same final store, admissibility and number of
inadmissible steps. They also execute the same number of blocks, once the `[while]` unfoldings
and loop-exit `skip`s, which only the small-step semantics has, are discounted. The textbook
factorial derivation is checked rule by rule.

`small_step_to_lts(sem, start, label_str, node_str, max_nodes)` (`operational_semantics/to_lts.h`)
does the same for any COtt semantics. `examples/finite_ccs.cpp` uses it to show that
`a.b.0 + b.a.0` and `a.0 | b.0` satisfy the same HML formulas.

## Theory of Concurrent Systems (CCS and HML)

* **CCS:** Regular CCS and its behavioural semantics (the generation of an LTS from a
  Regular CCS formula).
* **HML:** Hennessy–Milner Logic for finite LTSs, with recursion through systems of
  equations solved by least and greatest fixed points (`solve_system`, `inv`, `pos`, `even`,
  `safe`).

Suggested reading:

* R. Gorrieri, C. Versari. "[Introduction to Concurrency Theory. Transition Systems and CCS](https://link.springer.com/book/10.1007/978-3-319-21491-7)" Texts in Theoretical Computer Science. An EATCS Series, Springer 2015, ISBN 978-3-319-21490-0, pp. 1-321

### Changes made when merging

The HML code had bugs that made `solve_system` and the temporal patterns unusable. They are
fixed, each covered by `tests/test_hml.cpp`, which fails on the old code and passes now:

* `OR` returned only its left operand.
* `LBOX`/`LDIAM` built a plain box/diamond over an empty action name, so `[−]F`, `⟨−⟩F`
  and therefore `inv`, `pos`, `even`, `safe` were wrong.
* The fixed-point iteration captured `s` and `i` by reference after they went out of scope.
  It crashed with optimisations on and read freed memory otherwise.
* Every equation of a system was solved with the same index, so `REC(j)` could not refer to
  an earlier equation's solution.
* `hml_formula::operator==` ignored the variable index (`REC(0) == REC(1)`).
* `⟨∅⟩F` and `[∅]F` returned the current approximant instead of ∅ and Q.
* `Rel`'s `operator<<` printed the target twice.
* `std::hash<ccs>` always returned 0. This was correct but slow, and the generated graph is
  unchanged.

Additions: `inv`/`pos`/`even`/`safe` take an optional action set (default: all actions, as
before), and `build_graph` takes an optional log stream (default `std::cout`, as before).
Recursive CCS definitions are `shared_ptr` cycles and are not freed. LeakSanitizer reports
them, but they do not affect results.

![](COtt.png "COtt: Cooking with Symbols")

## COtt: cooking language semantics with C++

> In [Ferrara Dialect](https://en.wikipedia.org/wiki/Emilian%E2%80%93Romagnol) *(èsar) cott* means "to be cooked" (e.g., *l'è cott!*), but also "to be knackered/wasted" (e.g., *a't j'è pròpria còtt!*). This acronym 
> is a crasis for *C*, as this is a C++ library, and *[Ott](https://github.com/ott-lang/ott)*, the original tool
> from which I took inspiration for making this library.

Why on Earth would you need to use Rust for writing functional code, when the only thing you need is a proper way 
to better structuring your code? Fear not, as this library is what it needs for having both automatic memory
management à la Java (shared_pointers) with automated recursive view of your rules expressed in lambda notation through
[Yoneda's Lemma](https://en.wikipedia.org/wiki/Yoneda_lemma#Representable_functor).


Some examples given with this library include:

 * Implemeting [natural numbers arithmetics semantics](examples/uint_arithmetics.cpp) while directly evaluating to ```size_t```
 * Implementing [finite CCS small-step semantics](examples/finite_ccs.cpp) while generating the LTS.

### Changes made when merging COtt

* `small_step_semantics::visit(start, max_nodes)` takes an optional bound (default: none, as
  before) and returns whether the exploration was complete. Without it, a program whose state
  keeps changing would be explored forever.
* `CHECK::EqualExists` is now a requires-expression, with the same answers and no null-pointer
  dereference.
* In `uint_arithmetics`, division was labelled `MINUS`. `num_op::operator==` mixed `?:` and
  `&&`, so identical expressions compared unequal. It also read an uninitialised field. All three
  are fixed, and the example is now a test.
* COtt is compiled as C++20 with the rest of the project (it asked for C++23 but needs
  only C++20).

## Matita Dataflow Library (C++ port)

A C++20 / CMake port of the **Matita Dataflow Library** by Giacomo Bergami (2013),
which implements the four classic monotone dataflow frameworks of static analysis
for the *While* language:

| Analysis | Matita file | Direction | Join | C++ |
|---|---|---|---|---|
| Available Expressions | `AEan.ma` | forward | must (∩) | `AE`, `approx_AE`, `solve_AE` |
| Reaching Definitions | `RDan.ma` | forward | may (∪) | `RD`, `approx_RD`, `solve_RD` |
| Very Busy Expressions | `VBEan.ma` | backward | must (∩) | `VB`, `approx_VB`, `solve_VB` |
| Live Variables | `LVan.ma` | backward | may (∪) | `LV`, `approx_LV`, `solve_LV` |

The project offers two versions of the analyses, side by side:

* **`mdf::` – the faithful port.** For every program it computes exactly what the Matita
  definitions compute, including list order, duplicates and the quirks listed below.
  This is checked by a regression test against an independent transliteration of the
  `.ma` files (see *Verification*).
* **`mdf::fixed::` – the corrected analyses.** These are the textbook monotone frameworks
  (Nielson, Nielson & Hankin, *Principles of Program Analysis*, ch. 2) on the same syntax
  and programs. They use `std::set` lattices, real joins, structural equality and a proper
  ⊥/⊤, and they are solved with the naive or the worklist fixed-point algorithm (see
  *Corrected analyses*).

`compare` runs both versions on every example program and reports where they differ.

### Build

The dataflow parts are built by the top-level CMake project (targets `matita_dataflow`,
`all_lib`, `compare`, tests `unit_tests`, `all_lib_matches_reference`, `compare_runs`).

### Usage

```cpp
#include "mdf/mdf.hpp"
using namespace mdf;

constexpr nat aX = 1, aY = 2;
const Expr vX = Var(aX), vY = Var(aY);

// Matita: aX <- vX + vY \jj (While (vX ≥ vY) do aY <- vY - Nat 1 done)
Stm s = assign(aX, vX + vY) >> While(vX >= vY, assign(aY, vY - Nat(1)));

Program p(s);                        // caches stmc, blocks, flow, FV, AExp, …
std::cout << p.labelled() << '\n';   // stmc s
std::cout << p.flow() << '\n';       // flow s
print_approx(std::cout, approx_LV(5, p));    // the Matita query `approx_LV 5 s`
auto r = solve_LV(p);                // iterate to the fixed point (addition)
print_state(std::cout, r.state);
```

#### Notation

| Matita | C++ |
|---|---|
| `Var n`, `Nat n` | `Var(n)`, `Nat(n)` |
| `a + b`, `a - b`, `a * b` | `a + b`, `a - b`, `a * b` |
| `a ≥ b`, `a ≤ b` | `a >= b`, `a <= b` |
| `¬b`, `a ∧ b`, `a ∨ b`, `⊤`, `⊥` | `!b`, `a && b`, `a \|\| b`, `tt()`, `ff()` |
| `x <- e` | `assign(x, e)` |
| `c1 \jj c2` (left assoc.) | `c1 >> c2` (left assoc.) or `concat(c1, c2)` |
| `se b allora s1 altri s2` | `se(b, s1, s2)` / `ifte(b, s1, s2)` |
| `While b do s done` | `While(b, s)` / `while_(b, s)` |

C++ precedences agree with Matita's (`*` above `+ -` above `≥ ≤`), and `>>`, like
`\jj`, is left associative. That matters because association changes the order of
the flow list, which the original algorithm is sensitive to.

### From Matita to C++

| Matita | C++ |
|---|---|
| `nat` | `mdf::nat` (`std::uint64_t`; subtraction truncated with `minus`) |
| `list A` | `mdf::List<A>` = `std::vector<A>` |
| `rop`, `aop`, `bop` | `enum class Rop/Aop/Bop` |
| `expr`, `bexpr`, `stm`, `idxstm` | immutable trees `Expr`, `BExpr`, `Stm`, `IdxStm` over `std::variant`, shared sub-terms |
| `asset` | `Block = std::variant<AAssign, ABVal, ASkip>` |
| `LabelExt` | `LabelExt` (`lnat(n)` / `wat()`, printed `?`) |
| `ℕ×ℕ`, `ℕ×LabelExt` | `Flow`, `RDef` (`std::pair`) |
| `(list A)×(list A)` per label | `Entry<A>`, `State<A> = List<Entry<A>>` |
| `record MonotonicFramework` | `struct MonotonicFramework<A>` |
| `final` | `final_` (`final` is a C++ contextual keyword) |
| `union` | `union_` (`union` is a C++ keyword) |

Every function in the `.ma` files keeps its name and argument order (`stmc`, `blocks`,
`fflow`, `FV`, `AExp_a`, `group_of_l`, `from_of_l`, `mk_framework`, `state_update`,
`compute_soft_F`, `approx_F`, `killAE`, `genRD`, …). `CPan.ma` (which only includes
the chain) corresponds to the umbrella header `mdf/mdf.hpp`.

**Containers.** All syntax types have structural `==`, `<=>` and `std::hash`, so
they can go into `std::set` / `std::unordered_set` (`to_set(list)` gives an ordered
set view of any result). The analyses themselves keep Matita's lists and the
original equality functions, since sets would change their output. Hash-based
containers are used where they cannot change a result:

* `Program` looks up a block by label with an `unordered_map` (`get_lth`), and
  caches `stmc`, `blocks`, `flow`, `FV`, `AExp`, which Matita recomputes at every step;
* `MonotonicFramework` keeps the extremal labels in an `unordered_set` and the
  predecessors of every label (`preceed_flows`) in an `unordered_map`, in their original order;
* `approx_F` computes the iterates once, instead of recomputing each prefix.

### Additions

* `fixpoint_F` and `solve_AE/RD/VB/LV`: the **naive fixed-point algorithm**
  (every label recomputed from the previous iterate, as in `approx_F`), repeated until a
  step changes nothing. Matita, being a total language, could only express *n* iterations
  (`approx_XY n`); these run the same iteration to convergence. They stop after
  `max_steps` (default 10000) and report `converged`, because with the quirks below
  convergence is not guaranteed.
  No worklist / chaotic-iteration variant is provided on purpose: the original join is not
  a lattice join, so a different evaluation order could give results different from Matita.
* Pretty printing (`operator<<`, `print_state`, `print_approx`) close to the notation in `dataflow.ma`.

### Corrected analyses (`mdf::fixed`)

```cpp
#include "mdf/mdf.hpp"
using namespace mdf;

Program p(s);
auto fw = fixed::LV(p);                       // or fixed::AE / RD / VB
auto r  = fixed::solve_worklist(fw);          // or fixed::solve_naive(fw), fixed::approx(fw, n)
print_solution(std::cout, r.solution);        // l: entry={…} exit={…}
const fixed::Set<nat>& live_out = r.solution[3].exit;   // a std::set
```

For each label `l`, in the direction of the analysis:

    in(l)  = ι_E(l) ⊔ ⨆ { out(l') | (l', l) ∈ F }        ι_E(l) = ι if l ∈ E, ⊥ otherwise
    out(l) = (in(l) \ kill(l)) ∪ gen(l)

| | AE | RD | VB | LV |
|---|---|---|---|---|
| direction, E | forward, {init} | forward, {init} | backward, final | backward, final |
| lattice | (P(AExp∗), ⊇), ⊔ = ∩ | (P(Var∗ × Lab?), ⊆), ⊔ = ∪ | (P(AExp∗), ⊇), ⊔ = ∩ | (P(Var∗), ⊆), ⊔ = ∪ |
| ι | ∅ | {(x,?) \| x ∈ Var∗} | ∅ | ∅ |

`fixed::Framework<A>` holds these ingredients (`kill`/`gen` precomputed per label), so you can
build your own analyses too. `solve_naive` is the Kleene/Jacobi iteration of Matita's `approx_F`
started from ⊥. `solve_worklist` is the MFP worklist algorithm. On a finite-height lattice with
monotone transfer functions both terminate with the same least fixed point; the tests check this
on every example.

What the corrected version changes, relative to the quirks listed below:

| Quirk in the original | Corrected version |
|---|---|
| `Union`/`Intersect` wrong with ≥ 3 operands or an empty operand | real ∪ / ∩ over any number of operands |
| `expr_e`: `Nat n = Var n`, `Nat n ≠ Nat n` | structural equality |
| `killRD` uses every assignment label | only the assignments to the same variable |
| `AE_top`/`VB_top` one entry short | iteration starts from ⊥ of the lattice at every label |
| AE and VB never join ι (`init = false`) | ι joined at the extremal labels (matters when they have predecessors / successors, e.g. a `While` at the start or end) |
| LV with ι = Var∗ | ι = ∅ |
| `AExp_b` ignores sub-expressions under `¬` | included |
| results are lists (order, duplicates) | `std::set` (ordered, no duplicates) |

The corrected analyses are verified against the four worked examples of Nielson, Nielson & Hankin
(§2.1: AE, RD, VB, LV). Two of these are the `profe_1` and `profe_2` programs of the original library.

#### What `compare` shows

On the example programs, the faithful version (iterated to a fixed point and read as sets)
agrees with the corrected one in 22 of the 44 program/analysis pairs. It differs in 17. In the
remaining 5 it never reaches a fixed point. There are three distinct causes:

* **VB on `software`, `software2`, `luglio1_2011`:** these programs contain constants, and
  since `Nat n ≠ Nat n`, `union` never recognises an expression like `Nat 2 * Var 4` as
  already present. The lists grow by a constant amount at every step, without bound.
* **VB on `e5_luglio_2012`:** the shortened `VB_top` starts the last label at `[]` instead of ⊤.
  From iteration 5 the state cycles with period 4. With a full-length ⊤ it converges in 5 steps.
* **RD on `maggio24_2012`:** the loop head joins three operands (ι and two branches), which
  hits the `meta_funb` quirk. With a true union it converges in 6 steps.

### Quirks of the original, preserved

These are reproduced on purpose and covered by tests. They are worth knowing when
reading the results.

1. **`Union` / `Intersect` (`meta_funb`)** with three or more operands intersect all but
   the last operand, and they stop at the first empty operand: `Union [[1;2];[2;3];[3;4]] = [2;3;4]`.
   With one or two operands they behave as expected.
2. **`expr_e`**: `Nat n` equals `Var n`, and `Nat n` does not equal `Nat n`. This is why
   expressions containing constants (e.g. `Nat 2 * Var 4`) can appear twice in `AExp`.
3. **`killRD`** pairs the assigned variable with *every* assignment label, not only the
   assignments to that variable.
4. **`AE_top` / `VB_top`** contain `|blocks| − 1` pairs (`make_bot` has `|blocks|`), so the
   last label starts from `[]` instead of ⊤. Because of this, VB on `e5_luglio_2012`
   never converges: from iteration 5 it cycles with period 4 (`solve_VB` reports
   `NOT converged`). With a full-length ⊤ it converges in 5 steps.
5. **`LV`** joins ι = FV(S) at the final labels (textbook LV uses ∅), and `AExp_b` does not
   look under `¬`.
6. **AE and VB** are built with `init = false`, so ι is never joined at the extremal labels.
   This matters when an extremal label has a predecessor (AE) or successor (VB), e.g. a `While` at the
   start or end of the program.
7. **Non-convergence.** Because of quirks 1, 2 and 4, iterating the faithful analyses does not
   always reach a fixed point (5 of the 44 pairs in `compare`; see above). `solve_*` stops
   after `max_steps` and reports `converged = false`.
8. In `all_lib.ma`, `aV` and `aU` are both `11`. Both example programs keep that, since it is part
   of the example data rather than of the library.

### Examples

The example programs are defined once in `examples/programs.hpp`.
`examples/all_lib.cpp` reproduces every `example … =?. normalize` query in `all_lib.ma`
(`t_66` ×2, `t_5lu`, `f_5lu`, `c_5lu`). It also runs the examples that are commented
out in `dataflow.ma`, `AEan.ma`, `RDan.ma`, `VBEan.ma`, `LVan.ma` and `all_lib.ma`, plus
`approx_AE` on the AE example programs and fixed points for the example programs.

### Verification

* **Checked with Matita itself.** `tests/matita/check_port.ma` asserts, as 42 Matita examples
  closed by `normalize @refl`, every value `all_lib` prints. That covers the labelled programs
  (defined from the original Matita text), blocks, flow, all `approx_*` queries, the fixed points,
  and the non-convergence cycle of VB on `e5_luglio_2012`. It compiles with `matitac` 0.99.1 (the
  Ubuntu package, with its own bundled standard library), and a one-number mutation of it is
  rejected. See `tests/matita/README.md` for how to rerun it.
* `tests/reference/matita_reference.py` is a literal Python transliteration of the
  `.ma` files: plain recursion on lists, no caches, everything recomputed from the
  program at every step. It was written separately from the C++ code.
  `tests/reference/all_lib.expected` is its output, and the `all_lib_matches_reference`
  ctest requires the C++ output to be identical byte for byte.
* `tests/test_main.cpp` checks values worked out by hand from the Matita definitions.
* The Matita standard-library functions used (`make_list`, `nth_opt`, `filter`, `hd`,
  `tail`, `minus`, operator precedences) have the same definitions in the 0.99.1 library
  and in the current Matita sources.
* `mdf::fixed` is checked against the textbook solutions of Nielson, Nielson & Hankin §2.1,
  and on every example program the naive and worklist algorithms must agree
  (`compare_runs` ctest).
* The whole test suite runs clean under AddressSanitizer and UndefinedBehaviorSanitizer.

## License

GNU General Public License v3 or later (`COPYING`). The CCS and HML files
(`include/ccs`, `include/hml`, `src/ccs`, `src/hml`, `examples/main_*.cpp`, `antlr4/`)
came from `theory_of_concurrent_systems`, and the COtt files (`include/operational_semantics*`,
`examples/finite_ccs.cpp`, `examples/uint_arithmetics.cpp`, `main.cpp`, `COtt.png`) from
`LogDS/COtt`. Both are licensed "GPL version 2 or (at your option) any later version"
(`LICENSE`), which allows distributing them as part of this GPLv3 project.
Original Matita code and CCS/HML code © Giacomo Bergami.
The Christine port (`include/christine`, `src/christine`, `tools/christine.cpp`) follows
[groupoid/christine](https://github.com/groupoid/christine), © 2015–2026 Groupoid Infinity,
DHARMA License (`christine/LICENSE`); its library and test files (`christine/lib`,
`christine/test`) are the original's, under that license.
