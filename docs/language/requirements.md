# Requirements: HML, pathways, Declare

[← the guide](README.md) · previous: [Ontologies](ontologies.md) · next: [The TBox](tbox.md)

**In short.** You state what must always, never, or eventually happen ("a payment is always authorised first", "no transfer above 500", "the agent never reaches the console"), in plain forms such as `never call Payments.send where { amount > 500 }` or `must_precede(call Auth.verify, call Payments.send)`. Each requirement is checked on every possible run; when one fails, you get the run that breaks it. Before any run, the requirements are also checked together, for contradictions.

## Requirements in plain words

Most requirements fit one of these forms; each stands for a formula of the logic below, and is
checked and reported as you wrote it.

| You write | It means | It stands for |
|---|---|---|
| `never call Damage.apply where { World.shot_team != 1 }` | that step, with that data, never happens | `always [call Damage.apply] { !(World.shot_team != 1) }` |
| `never call Admin.reset` | that step never happens | `always [call Admin.reset] ff` |
| `never { World.enemy_hp < 0 }` | that state is never reached | `always { !(World.enemy_hp < 0) }` |
| `must_precede(A, B)` | no B before an A | `Precedence(A, B)` |
| `must_follow(A, B)` | every A is followed, later, by a B | `Response(A, B)` |
| `mutually_exclusive(A, B)` | not both A and B in one run | `NotCoExistence(A, B)` |
| `must_happen(A)` | A happens in every run | `Existence(A)` |
| `within_steps(N, { c })` | on every path, `c` holds within N steps | `c or (<-> tt and [-] (c or …))`, N times |

A and B are steps (`call S.f`, `return S.f`, `event "…"`, …), each with an optional
`where { condition }` on its data. [`examples/guide/plain.orch`](../../examples/guide/plain.orch)
uses them all. The rest of this page is the logic they stand for, for what the forms do not
cover.

## The logic underneath

Requirements are checked on the runs of the clients: the labelled transition system of the
deployed system, every interleaving included. They are written in Hennessy–Milner Logic with
recursion, extended with conditions on the data; pathways and Declare clauses are HML formulas
too. A failing requirement comes with a counterexample run.

## Properties

```
property no_deadlock : deadlockfree;
property alice_served : eventually <event "alice.done"> tt;
property solvent : always { Bank.balance in [0, inf) };
property capped : always [call Payments.send_payment] { Payments.send_payment.amount in [0, 500] };
```

Formulas are built from `tt`, `ff`, `<acts> φ` (some step in `acts` leads to φ), `<-> φ` (some
step), `[acts] φ` (every step in `acts` leads to φ), `and`, `or`, and three path modalities:

| Modality | Meaning | Fixpoint |
|---|---|---|
| `always φ` | φ in every state of every run | νX. φ ∧ [-]X |
| `possibly φ` | φ in some state of some run | μX. φ ∨ ⟨-⟩X |
| `eventually φ` | every run reaches φ | μX. φ ∨ (⟨-⟩tt ∧ [-]X) |

They nest: `always [call S.f] eventually <call T.g> tt`.

**Actions.** An action set is `-` (any) or a list of:

* `call S` or `call S.f`, `return S` or `return S.f`;
* `link A -> B`: a call from a caller (a service, a function, or a user) to a callee;
* `event "u.done"`: a client got its answer;
* `action "text"`: any step whose label contains the text (`action "abort:"`: an abort).

**Data conditions.** `{ c }` holds in a state when the condition holds in the configuration
that state stands for:

| In a condition | Reads |
|---|---|
| `Location.x` | a variable of a location |
| `Service.x` | a local of a service |
| `Service.f.p` | a parameter of a function (on a `[call S.f]` step: the value passed) |
| `Service.record.Field`, `Service.f.p.Field` | a field of a record |
| `user.result`, `user.p` | a client's answer and data |

A variable with no value yet makes the condition false. Every intermediate state is visible:
`always { Back.stock + Back.sold == 100 }` fails between two updates of one function, unless
they are in one `atomic` region (see [Verification](verification.md#atomic-blocks-are-transactions)).

## Pathways

Pathways state the connections an architecture must, or must not, have (after Chondamrongkul &
Sun [[10](#ref-chondamrongkul2023)]). Each is an HML formula checked like a property:

```
pathways {
  require Till -> Warehouse;           // eventually <link Till -> Warehouse> tt
  forbid Agent -> Admin;               // always [link Agent -> Admin] ff
  disable Legacy;                      // always [call Legacy] ff
  leadsto Social.post_review -> Learning.learn;   // always [call S] eventually <call T> tt
}
```

`forbid` and `disable` also **prune** connections before deployment: discovery does not choose a
pruned connection, and a direct call over one refuses the composition.

## Declare clauses

A Declare clause is an HML formula, so it can appear wherever a formula can. The 19 templates
of Table 1 of Bergami [[1](#ref-bergami2023)] are available, each activity with an optional data
condition:

> `Init`, `End`, `Existence`, `Absence`, `Exactly`, `Precedence`, `ChainPrecedence`,
> `Response`, `ChainResponse`, `RespExistence`, `CoExistence`, `Succession`,
> `ChainSuccession`, `AltResponse`, `AltPrecedence`, `Choice`, `ExclChoice`,
> `NotCoExistence`, `NotSuccession`

```
property checked_first : Precedence(call Allergies.check, call Pharmacy.dispense);
property orders_put : Response(call Shop.order, call Store.put
    where { Store.put.item.Qty == Shop.order.qty });
```

Each template is written in LTLf and translated into HML; a clause holds at a state when every
run from it satisfies it. It is checked through its graph: the clause's automaton over the
steps that actually occur, turned into mutually recursive HML equations (safety as ν, liveness
as μ). Data conditions may relate several events (`B.g.y == A.f.x + 1`): they are handled by
convex polyhedra, the Galois connection α (the smallest polyhedron containing a set of stores)
and γ (its points).

## Are the requirements consistent? (the Reducer)

Before any run, the report checks the requirements together, in polynomial time: some clauses,
taken together, force an activity never to happen, or contradict each other. This is the Reducer
of DECLAREd [[2](#ref-bergami2024declared)], extended to data conditions, to Poly-DECLARE and to HML.

```
property checked : Existence(call Pharmacy.dispense);
property chain_a : ChainResponse(call Pharmacy.dispense, call Log.write where { Log.level > 5 });
property chain_b : ChainResponse(call Pharmacy.dispense, call Log.write where { Log.level < 3 });
```

```
== the requirements together (Reducer)
  unsatisfiable together (3 requirements over 3 atoms, 1 question to the theory):
    ...
    after call Pharmacy.dispense the next step must be both call Log.write where { Log.level > 5 }
    and call Log.write where { Log.level < 3 }, which cannot share a step, so call Pharmacy.dispense
    never happens; but it must happen: the requirements cannot hold together
```

When it finds nothing it says so; when it simplifies, it lists what the requirements reduce to.

**How it reads what you write.** You write HML and Declare clauses, as everywhere else. On a run
(a finite trace) the reducer reads them as LTLf: `always` is G, `[a] φ` is "if the step is a, φ
after it", `{ c }` is a condition on the configuration, `where { c }` a condition on the one a step
leads to. Only what holds on every run can be read this way: `always`, `[a]`, `{ c }`, Declare
clauses, and `eventually` over those. A diamond (`<a> φ`, `possibly`) needs *some* run: each is
checked with the others, one at a time. Some formulas are about branching, not runs, and are left
alone: `[a] <b> tt` says that after an `a`, a `b` *could* happen, not that it does, and
`eventually <a> tt` that every run passes a state where an `a` could happen. To require that `a`
happens, write `Existence(a)`.

**Modulo the data.** DECLAREd assumes that two different activities never happen in the same step.
Here the rules ask instead whether two atoms can hold at the same position (`b where { x > 5 }`
and `b where { x < 3 }` cannot), and whether one implies the other (every `b where { x > 5 }` is a
`b where { x > 0 }`). Linear conditions are decided exactly by convex polyhedra, within the
variables' ranges; the interval abstraction (a box per condition) is the cheaper, sound
alternative.

**In Poly-DECLARE** (`concurrency polyadic;`) a step may have several constituents, each with its
own data, so **no short-circuit rule applies**: each of DECLAREd's rests on two activities never
sharing a step, and here any two may, whatever their data say. The Reducer then derives nothing
and reports only the blatant contradictions, a requirement and its negation —
`Existence(a)` with `Absence(a)` (A and ¬A) — and says so (`no blatant contradiction (…;
Poly-DECLARE: no short-circuit rule applies, only A and ¬A is checked)`); everything else is left
to the requirements' graph. In the monadic reading (the default) it applies DECLAREd's rules, modulo
the data:

| Rule | Monadic | Poly-DECLARE |
|---|---|---|
| `ChainResponse(a, b)`, `ChainResponse(a, c)`: `a` never happens | if `b`, `c` cannot share a step | no |
| a cycle of `Response`s: its activities never happen | if two consecutive ones cannot share a step | no |
| `Precedence(a, b)` holds when every `b` is an `a` | yes | no |
| `Init(a)`, `Init(b)`: contradiction | if `a`, `b` cannot share a step | no |
| a cycle of `Precedence`s: its activities never happen | if two consecutive ones cannot share a step | no |
| absences and presences propagated through the templates, chain cycles, `Choice`, `NotCoExistence` | yes | no |
| `Existence(a)` and `Absence(a)` | yes | yes |

**What it does not decide.** The rules are sound, not complete: what they leave, `decide`
(`spec/reducer.hpp`) settles by the requirements' graph, and a run whose data is consistent along
it. When every step's condition is on the data it writes, that is exact. When a condition reads a
value kept from an earlier step, LTLf modulo theories is only semi-decidable in general
[[12](#ref-geatti2022)]: two variables over an infinite domain can encode a counter machine. The graph is
finite; what is not is the data a run may carry through it, because the language computes with
exact rationals and unbounded integers. Over finite domains (bounded integers, and the machine's
own integers and floating-point numbers, at most 2⁶⁴ values each) the product of the graph and the
data is finite, and the question is decidable, though PSPACE-hard in the number of bits: the way to
it is bit-precise (bounded model checking, k-induction, IC3), not enumerating values. That is what
the machine mode does.

**With machine data** — the default (`orchestrate SPEC --requirements`; `--machine BITS` for another word, `--exact` or `arithmetic exact;` for the exact tower) —, an `INTEGER` is a
two's-complement word, and `∞` in a range is the word's maximum (`-∞` its minimum). The
requirements' graph and the data become one transition system, in the AIGER format of the
hardware model-checking competitions: the graph's state and the data are its registers, the step
taken and the values it writes are its inputs, and "the step is allowed and its data fits" is an
invariant constraint. Three engines read it:

* *bounded model checking* [[4](#ref-biere1999)] looks for an accepted run of k steps, k = 0, 1, 2, …, and
  returns it with its values;
* *k-induction* [[17](#ref-sheeran2000)] proves there is none: none within k steps of the start, and no k + 1
  distinct configurations whose last alone is accepting. On a finite system this is complete,
  though the k it needs can be as large as the system's longest loop-free path. Both are unrolled
  into SAT problems on CaDiCaL [[5](#ref-biere2024)];
* *IC3* [[6](#ref-bradley2011)] proves there is none without unrolling: it builds, frame by frame, an inductive
  invariant that excludes every accepting configuration, so it does not need that k. It is
  Bradley's reference implementation, IC3ref, on minisat, run in a child process (`--no-ic3` turns it
  off; `--threads 0` runs it alone). When it finds an accepting configuration reachable, the run
  itself still comes from bounded model checking.

Two details, for the reader who checks. A run may end in a state with no way out, but an
invariant constraint must hold at every step, so the system can also stand still for a step (a
stutter); bounded model checking at k then finds runs of at most k steps. IC3ref's generalisation of
a predecessor ignores invariant constraints, so for IC3 they are folded into the circuit, as the
AIGER tool `aigunconstraint` does: a register remembers that every step so far met them. And
IC3ref's own AIGER reader passes three running offsets as arguments of one call, whose order C++
leaves unspecified; compiled by GCC it misplaces inputs, registers and gates, so the bridge reads
the AIGER itself.

A step's conditions are evaluated exactly, in a word wide enough that no sum overflows; so `x + y >
65534` has no solution with 16-bit `x` and `y`, and no wrap-around can fake one. The values are the
machine's; the conditions are mathematics on them.

A `DOUBLE` is a binary64 word (`--float 32`: binary32), finite: a range's `∞` is the largest finite
value, and `NaN` is not a value a condition can speak of. SymFPU [[7](#ref-brain2019)], which writes IEEE-754
once over any bit-vector back-end, is instantiated over the same circuits, and unpacks each
float to its exact value times 2¹¹²⁶ (every finite binary64 value times that is an integer). So:

* `x == 0.1` has no solution, 0.1 being no binary64 value, though it has one over the rationals;
* `1 < x < 1 + 2⁻⁵²` has none, as 1 and 1 + 2⁻⁵² are neighbours; `1 < x < 1 + 2⁻⁵¹` has one;
* a `DOUBLE` and an `INTEGER` in one condition are compared exactly.

The circuits are checked against the processor: `tests/test_fpu.cpp` builds SymFPU's addition,
subtraction, multiplication, division, square root, fused multiply-add and comparisons as circuits,
simulates them on special and random operands in every rounding mode the processor has, binary32
and binary64, and finds them equal to the processor's results bit for bit (94,240 operations);
and the unpacking equal to each value's exact rational (6,000 values). Conditions do not use
these operations (they are exact); the operations are the reference that Christine's `Data.Float`
is checked against. The SMT-LIB theory of floating point [[8](#ref-brain2015)] is the reference. BLACK
[[13](#ref-geatti2024)] decides LTLf by the same kind of SAT encoding, of a tableau rather than of an automaton.

**Are the solvers' answers trusted?** No: every answer is checked by code independent of the
solver that gave it, and an answer that does not check is reported as *unknown*, with the reason.

* *A contradiction* (a run that reaches an accepting configuration) is replayed on the requirements'
  graph with exact rationals: the run must be accepted, step by step.
* *k-induction's "no run"*: the base (no accepting run up to depth k) and the step (k safe steps
  are followed by a safe one) are solved again by a fresh CaDiCaL that writes an LRAT proof
  [[11](#ref-cruzfilipe2017)], and each proof is checked by `src/spec/lrat.cpp`, which replays
  every derived clause by unit propagation over the clauses it names.
* *IC3's "no run"*: IC3ref is made to give its inductive invariant (the property and the clauses
  of its converged frame), and three LRAT proofs are checked: the invariant holds initially, every
  step keeps it, and it excludes the accepting configurations. IC3's answer is then not needed.

The report says which: `certified: LRAT proofs checked: the base at 3 (41 lemmas), the step (12
lemmas)`, or `certified: the run replayed`. What is left to trust is the translation of the
requirements into the circuit, the circuits of SymFPU (checked against the processor, above), and
the checker, a hundred lines; not CaDiCaL, minisat or IC3ref. A proof with RAT steps is refused,
not trusted: CaDiCaL writes none for these problems.

**Is it parallel?** Yes, in three ways, all used in practice:

* *the engines*: bounded model checking, k-induction and IC3 run at the same time (`--threads 2`,
  the default, plus IC3's process), each on its own solver, and the first answer stops the others.
  IC3 cannot be stopped from inside, so its process is killed; once the other engines have given
  up, it has five more seconds;
* *a portfolio*: more threads run bounded model checking with differently configured solvers, as
  ManySAT does [[14](#ref-hamadi2009)] (`--threads N`). Lemma-sharing portfolios of 20 IC3s showed speed-ups of
  over 300 against one IC3 on hardware model-checking benchmarks [[9](#ref-chaki2016)]; here there is one;
* *the SAT problem itself*: cube-and-conquer splits it into many independent cubes
  [[15](#ref-heule2011)], and distributed solvers such as Mallob scale to about two thousand cores
  [[16](#ref-schreiber2021)]. These are not built in here; a large instance can be handed to them.

`tests/test_reducer.cpp` checks the machine mode at the word's limits with 1, 2 and 4 threads and
with IC3 alone, checks that IC3 proves what k-induction cannot within its depth, and compares the
machine mode, and IC3 alone, with the exact decision on the random requirement sets.

**How far you can trust it.** `tests/test_reducer.cpp` checks every rule, and compares the reducer
with the automaton on 400 random requirement sets (monadic and Poly-DECLARE, with and without
data): every contradiction it reports is confirmed by the graph, and every reduction is checked
equivalent to its input on runs. That comparison found that the table had `AltPrecedence` wrong
(its arguments swapped in the second half), now `(¬b W a) ∧ G(b → X̃(¬b W a))`.

## Equations

Systems of mutually recursive equations are the modal μ-calculus written as equations; the
order is the priority of their fixpoints, the first outermost:

```
equations game {
  nu Kept = { World.enemy_hp in [0, 30] && World.entities in [2, 4] } and [-] Kept;
  mu Rendered = <call Render.render> tt or (<-> tt and [-] Rendered);
}
property health_kept : Kept;
```

## Traces from a formula

`generate NAME traces N length [a, b];` builds the graph of a property or an equation variable
(Declare → LTLf → HML → graph, with the data atomised at the constants it is compared with) and
generates N traces whose lengths lie in [a, b], with values consistent along each trace:

```
use_cases: Succession(call Projectiles.fire, call Entities.spawn) and Response(call Movement.move, ...)
  9 states (4 accepting, 0 pruned), 96 edges over 12 steps
  trace: τ⟨call:Projectiles.fire⟩ · τ⟨call:Entities.spawn⟩ · τ⟨call:Render.render⟩{Render.render.x=0}
```

## Poly-DECLARE: steps that happen together

`concurrency polyadic;` adds steps with several constituents, after Poly-DECLARE (Bergami et al.
[[3](#ref-bergami2026)]): two steps of different threads that are enabled together and commute also happen as
one step, labelled by both (`a ‖ b`). `together(a, b)` names such a step. A precedence is not
released by a target that happens together with its activation. The report lists the calls that
happen together, and the steps enabled together that do not commute and touch the same
variable.

## Use case: AI agents under guardrails

[`examples/guide/agent.orch`](../../examples/guide/agent.orch): an agent asks for its payment
tool by meaning, and the policies are requirements proven on every interleaving before anything
runs:

```
pathways {
  forbid Agent -> Admin;          // the agent can never reach the console (pruned before deployment)
}
property authorised_first : Precedence(call Auth.verify, call Payments.send_payment);
property capped : always [call Payments.send_payment] { Payments.send_payment.amount in [0, 500] };
property console_untouched : always { Ops.flags == 0 };
property can_pay : possibly <link Agent -> Payments> tt;
```

The tool is matched by alignment within `threshold 2`, and every request has a certified step
budget and fee. The example also shows what checking every value of the parameters buys:
`require Agent -> Payments` (every run pays) is refused, because for any client asking more than
500 the authorisation fails, although the data written (120) would pass:

```
error: for every value of the parameters: pathway require Agent -> Payments fails for some data
in the contracts -- for instance with client_large.arg1 = 1, client_large.arg2 = 501, …
```

## Use case: game engines (Entity-Component-System)

[`examples/specs/ecs_shooter.orch`](../../examples/specs/ecs_shooter.orch), after the Gemserk
Components Engine: entities are identifiers, components (Position, Health, Faction, …) are
variables of the `World` location, systems are services (Movement, Projectiles, Collision,
Damage, Render, an entity manager), driven by a game loop and an enemy AI running concurrently.

* The use cases are Declare clauses: *Fire Projectile* includes *Spawn Entity*,
  `Succession(call Projectiles.fire, call Entities.spawn)`; *Render Frame* shows the moved
  character, `Succession(call Movement.move, call Render.render where { Render.render.x == World.player_x })`.
* Where Declare is too strict, HML: *Resolve Hit* includes *Apply Damage* only for a hit,
  `always [call Damage.apply] { Collision.hit == 1 }`.
* **A check-then-act race is found**: `always [call Damage.apply] { World.shot_team == 1 }` fails,
  because the enemy's shot sets `shot_team := 2` between the Collision check and the damage. With
  `concurrency polyadic;` the counterexample is one step,
  `{World.shot_team:=2} ‖ τ⟨call:Damage.apply⟩`.
* Frame invariants hold across every interleaving: `always { World.enemy_hp in [0, 30] }`.

The structure of the entities is a [TBox](tbox.md); the same game is derived from its rules
alone in [Declarative](declarative.md).

## How formulas are solved

Each formula becomes a system of HML equations solved by the [hml library](../libraries/hml.md)
(`solve_equations`: strongly connected components depended-upon first, each by a simultaneous
fixpoint or nested iteration). On a finite LTS the solution always exists, so model checking is
decidable. The properties are also checked on the parametric runs, modulo divergence-preserving
branching bisimilarity (see [Verification](verification.md)).

## References

<a id="ref-bergami2023"></a>\[1\] Giacomo Bergami. 2023. Fast Synthetic Data-Aware Log Generation for Temporal Declarative Models. In *Proceedings of the 6th Joint Workshop on Graph Data Management Experiences & Systems (GRADES) and Network Data Analytics (NDA)* (GRADES-NDA '23). ACM, New York, NY, USA. https://doi.org/10.1145/3594778.3594881

<a id="ref-bergami2024declared"></a>\[2\] Giacomo Bergami. 2024. DECLAREd: A Polytime LTLf Fragment. *Logics* 2, 2 (2024), 79–111. https://doi.org/10.3390/logics2020004

<a id="ref-bergami2026"></a>\[3\] Giacomo Bergami, Emma Packer, Kirsty Scott, and Silvia Del Din. 2026. Towards Explainable Sequential Learning. *Computer Science and Information Systems* 23, 1 (2026).

<a id="ref-biere1999"></a>\[4\] Armin Biere, Alessandro Cimatti, Edmund M. Clarke, and Yunshan Zhu. 1999. Symbolic Model Checking without BDDs. In *Tools and Algorithms for the Construction and Analysis of Systems (TACAS '99)* (Lecture Notes in Computer Science, Vol. 1579). Springer, Berlin, Heidelberg, 193–207. https://doi.org/10.1007/3-540-49059-0_14

<a id="ref-biere2024"></a>\[5\] Armin Biere, Tobias Faller, Katalin Fazekas, Mathias Fleury, Nils Froleyks, and Florian Pollitt. 2024. CaDiCaL 2.0. In *Computer Aided Verification (CAV 2024)* (Lecture Notes in Computer Science, Vol. 14681). Springer, Cham, 133–152. https://doi.org/10.1007/978-3-031-65627-9_7

<a id="ref-bradley2011"></a>\[6\] Aaron R. Bradley. 2011. SAT-Based Model Checking without Unrolling. In *Verification, Model Checking, and Abstract Interpretation (VMCAI 2011)* (Lecture Notes in Computer Science, Vol. 6538). Springer, Berlin, Heidelberg, 70–87. https://doi.org/10.1007/978-3-642-18275-4_7

<a id="ref-brain2019"></a>\[7\] Martin Brain, Florian Schanda, and Youcheng Sun. 2019. Building Better Bit-Blasting for Floating-Point Problems. In *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2019)* (Lecture Notes in Computer Science, Vol. 11427). Springer, Cham, 79–98. https://doi.org/10.1007/978-3-030-17462-0_5

<a id="ref-brain2015"></a>\[8\] Martin Brain, Cesare Tinelli, Philipp Rümmer, and Thomas Wahl. 2015. An Automatable Formal Semantics for IEEE-754 Floating-Point Arithmetic. In *2015 IEEE 22nd Symposium on Computer Arithmetic (ARITH)*. IEEE, 160–167. https://doi.org/10.1109/ARITH.2015.26

<a id="ref-chaki2016"></a>\[9\] Sagar Chaki and Derrick Karimi. 2016. Model Checking with Multi-threaded IC3 Portfolios. In *Verification, Model Checking, and Abstract Interpretation (VMCAI 2016)* (Lecture Notes in Computer Science, Vol. 9583). Springer, Berlin, Heidelberg, 517–535. https://doi.org/10.1007/978-3-662-49122-5_25

<a id="ref-chondamrongkul2023"></a>\[10\] Nacha Chondamrongkul and Jing Sun. 2023. Software evolutionary architecture: Automated planning for functional changes. *Science of Computer Programming* 230 (2023), 102978. https://doi.org/10.1016/j.scico.2023.102978

<a id="ref-cruzfilipe2017"></a>\[11\] Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann, and Peter Schneider-Kamp. 2017. Efficient Certified RAT Verification. In *Automated Deduction – CADE 26* (Lecture Notes in Computer Science, Vol. 10395). Springer, Cham, 220–236. https://doi.org/10.1007/978-3-319-63046-5_14

<a id="ref-geatti2022"></a>\[12\] Luca Geatti, Alessandro Gianola, and Nicola Gigante. 2022. Linear Temporal Logic Modulo Theories over Finite Traces. In *Proceedings of the Thirty-First International Joint Conference on Artificial Intelligence* (IJCAI-22). 2641–2647. https://doi.org/10.24963/ijcai.2022/366

<a id="ref-geatti2024"></a>\[13\] Luca Geatti, Nicola Gigante, Angelo Montanari, and Gabriele Venturato. 2024. SAT Meets Tableaux for Linear Temporal Logic Satisfiability. *Journal of Automated Reasoning* 68, 2 (2024). https://doi.org/10.1007/s10817-023-09691-1

<a id="ref-hamadi2009"></a>\[14\] Youssef Hamadi, Saïd Jabbour, and Lakhdar Sais. 2009. ManySAT: a Parallel SAT Solver. *Journal on Satisfiability, Boolean Modeling and Computation* 6, 4 (2009), 245–262. https://doi.org/10.3233/SAT190070

<a id="ref-heule2011"></a>\[15\] Marijn J. H. Heule, Oliver Kullmann, Siert Wieringa, and Armin Biere. 2011. Cube and Conquer: Guiding CDCL SAT Solvers by Lookaheads. In *Hardware and Software: Verification and Testing (HVC 2011)* (Lecture Notes in Computer Science, Vol. 7261). Springer, Berlin, Heidelberg, 50–65. https://doi.org/10.1007/978-3-642-34188-5_8

<a id="ref-schreiber2021"></a>\[16\] Dominik Schreiber and Peter Sanders. 2021. Scalable SAT Solving in the Cloud. In *Theory and Applications of Satisfiability Testing (SAT 2021)*. Springer, Cham, 518–534. https://doi.org/10.1007/978-3-030-80223-3_35

<a id="ref-sheeran2000"></a>\[17\] Mary Sheeran, Satnam Singh, and Gunnar Stålmarck. 2000. Checking Safety Properties Using Induction and a SAT-Solver. In *Formal Methods in Computer-Aided Design (FMCAD 2000)* (Lecture Notes in Computer Science, Vol. 1954). Springer, Berlin, Heidelberg, 108–125. https://doi.org/10.1007/3-540-40922-X_8
