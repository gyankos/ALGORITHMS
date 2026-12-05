# Verification: what "certified" means

[← the guide](README.md) · previous: [Costs](costs.md)

**In short.** "Certified" means: no race, no deadlock, no input within the contracts that breaks a requirement, and a proven cost bound. This chapter says how each of these is established, and, in [How far you can trust it](#how-far-you-can-trust-it), exactly where a check is bounded or approximated, and what each part is tested against.

A specification is **correct** when all of these hold:

* the probes resolve and nothing pruned is used;
* every contract and invariant is proven;
* there is no race, and no deadlock, either at deployment or in the runs;
* no run of the clients aborts (which would mean a client's data lies outside a contract);
* every property and every pathway holds, on the runs of the data written **and for every value
  of the clients' parameters**;
* the TBox, if any, is consistent and its entailments hold.

Only then is the cost certified. A failure comes with a counterexample. (A C++ project can be
generated from any deployment with no race, certified or not; it says which.)

## The runs

Each client is an ambient of its own; all run together. The LTS holds every interleaving of
their runs: it simulates them, it does not execute them. The moves of the RPC messengers are
invisible and confluent, so they are taken alone (confluence reduction), and every observable
behaviour stays.

### Partial-order reduction

The LTS the logic is checked on is the Multi-CCS one, reduced by partial order (`amb::Options::private_registers`, ample sets of one process):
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
property's verdict are the same with and without it (`RunOptions::reduce`), and prints the sizes:

| example | every interleaving | reduced |
|---|---|---|
| shop | 1636 states | 407 |
| records | 31 | 31 |
| data_mesh | 18443 | 2667 |
| christine_injected/stats | 25 | 25 |

The IDE's **Runs** tab draws this same LTS, with its chains of plain steps merged (a state with one
step in and one out, of one location, is not a choice point: merging it keeps the branching
structure); *every step* shows it unmerged.


## Races

Two processes (components of one location), the same location variable, not both in a critical section (`atomic`, or the automatic locks), one access a write:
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

With `synchronisation automatic;` (the default) races are prevented instead: every maximal
call-free run that touches a racy variable becomes an atomic region, whose locks are taken in one
Multi-CCS transaction, so lock order cannot cause a deadlock.

## Atomic blocks are transactions

 An `atomic` block with no call and no loop is one Multi-CCS
transaction (strong prefixes from its locks through its body): its intermediate states are nobody's.
The parametric runs found why it matters: `house_scene`'s `Walls.move` moved the wall, then the
door, and `door_on_wall` saw the state in between for any delta from 6 to 10 (the delta written, 5,
kept the door exactly on the wall's edge).

## Deadlocks

A service serves one invocation at a time and no lock is held across a call, so a deadlock needs
a circular wait between services. Deployment checks for it: when a client's chain of calls
re-enters a busy service the deadlock is certain, and the deployment is refused at once; when a
cycle among services is fed by at least two clients it is only possible, and the runs are
explored (a reachable deadlock refuses the deployment, with the shortest trace to it); with
neither, the system is deadlock-free by construction.

## For every value of the clients' parameters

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
  then signature refinement bottom-up in the τ-topological order, as in Blom–Orzan [[6](#ref-blom2003)] and Boulgakov,
  Gibson-Robinson & Roscoe [[7](#ref-boulgakov2016)]); a step is τ unless a formula names it, a state's label is the
  valuation of the atoms -- shop's 10663 parametric states are 119 classes;
* a failure gives an instance: shop with `requires items in [0, 10]` is refused with
  `client_alice.arg1 = 0, …` -- the till never reaches the warehouse for 0 items -- although the
  data written (4 and 2 items) pass;
* the exploration is bounded (`RunOptions::parametric_max_states`, `parametric_seconds`,
  `orchestrate --parametric-states N --parametric-seconds S`); past the bound an invariant broken on
  a state reached is still a counterexample, and the rest is verified for the data written only.

Over-approximation has a price: a real-valued result, or a non-linear function of more than 64
possible arguments, is a fresh symbol, so a property about it can only be verified for the data
written (see the [robotics example](data.md#use-case-robotics), whose real-valued limits are
proven by the interval analysis instead).

## Parametric automata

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

Shop's four automata have 11 states in all; the runs of its two clients' data have 1636 (407 after the partial-order reduction), and
the global symbolic semantics (`amb::symbolic_lts`, registers as classes but every interleaving
and every undecided test expanded) is larger still.

## Dead code, relative to the clients' API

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

## How far you can trust it

This section is for the reader who wants to know exactly what a certificate means. In short:
everything a certificate states is checked by a sound method, and the report says, line by line,
where a check was bounded or approximated. The implementation itself is not formally verified;
the parts that matter most are cross-checked against independent references.

### What is proven, and how

| Claim | Method | Soundness rests on |
|---|---|---|
| Contracts and invariants hold | abstract interpretation on intervals (widening, then narrowing), modular and assume-guarantee | the Galois connection α(S) = [min S, max S], γ(I) = U ∩ I ([lattice](../libraries/lattice.md)); abstract transfer functions that over-approximate every safe function, inexact results rounded outward |
| Properties, pathways, Declare clauses hold | model checking the LTS of the deployed system (HML with recursion, as equation systems) | the operational semantics of mobile ambients with Multi-CCS; the fixpoint solvers ([hml](../libraries/hml.md)); Declare's LTLf → HML translation |
| … for every value of the clients' parameters | symbolic execution with linear path conditions (Fourier–Motzkin on the rationals, tightened to the integers); checked modulo divergence-preserving branching bisimilarity | the over-approximation of what is not linear by fresh symbols; branching bisimilarity preserving the HML properties checked (with the steps a formula names kept visible) |
| No race | a syntactic condition on the compiled processes, plus the reachable schedules | two processes, one location variable, not both in a critical section, one write |
| No deadlock | the call graph (a busy component re-entered, or a cycle fed by two clients), then the runs | a component serving one invocation at a time; no lock held across a call |
| The partial-order reduction keeps the verdicts | ample sets of one process, of steps on private registers raising no observed event; the cycle proviso by termination | every loop having a finite certified bound when the reduction of tests is on |
| The cost bound | CerCo's labelling approach [[2](#ref-amadio2014)]: each construct's steps in the compiled system, lifted to the source | counter loops only; any other loop has no bound, and its function none |
| The requirements together (Reducer) | DECLAREd's short-circuits modulo the data (polyhedra or intervals), none in Poly-DECLARE (only A and ¬A); HML read on runs as LTLf | sound, not complete: 400 random sets compared with the automaton in tests/test_reducer.cpp |
| An obligation the intervals leave open (an INTEGER function's: a bound, an overflow) | the function's program as a transition system of 64-bit words (its control one-hot, a block per step, exact arithmetic in wide words), asked to the same engines as the requirements: BMC, k-induction, IC3 | the encoding of the supported operations (+, −, ·, negation, abs, min, max, int64's saturation, the comparisons; anything else leaves the obligation open, with the reason). A proof is certified by LRAT proofs, a violation by a run replayed by mdf's interpreter from its inputs; the report gives the certificate or the counterexample |
| … with machine data | the requirements' graph and the data as one AIGER transition system: bounded model checking [[4](#ref-biere1999)] and k-induction [[11](#ref-sheeran2000)] on CaDiCaL, IC3 [[8](#ref-bradley2011)] as IC3ref on minisat | the bit-level encoding of the step's conditions (exact, in a wide word). Not the solvers: a run is replayed on the graph with exact rationals; "no run" rests on LRAT proofs [[9](#ref-cruzfilipe2017)] checked by `src/spec/lrat.cpp` -- k-induction's base and step as the solvers derive them (a proof tracer, in memory, each clause checked when it is derived: no proof file, no second solve), IC3's invariant by three proofs (initiation, consecution, safety); an answer that does not check is *unknown*. One time budget covers every engine and its certificate (`--timeout`, 60 s) |
| The message bound | the same lifting, a remote call costing two messages (request, reply); checked against the arrivals of messengers on each client's runs | the network delivers every message; distributed time counted in message delays, not seconds |
| A Christine function is total, its bound tight | each definition translated into CIC and checked by the C++ port of Matita's kernel (typing, conversion, universes, strict positivity, guardedness [[3](#ref-asperti2009)]); the cases of the Master theorem and Akra–Bazzi [[1](#ref-akra1998)] | the port of the kernel (checked on Matita's own library), with one added guard rule (a match applied to smaller arguments, as Coq has); the translation from Christine (a definition it cannot express is reported as not checked); the extraction preserving the computation (types and proofs erased) |
| The TBox is consistent, its entailments hold | finite model finding with CaDiCaL [[5](#ref-biere2024)], up to N individuals | the propositional encoding; a model is read off the solver's assignment, and every "no model of n individuals" rests on the solver's LRAT proof, checked by `src/spec/lrat.cpp` as it is derived (the report counts them); a proof that does not check is an error, not an answer |

### Where the report tells you it stopped short

* **Bounded explorations.** The runs of the data written must be explored completely, or nothing is
  certified. The exploration for every value of the parameters is bounded
  (`--parametric-states`, `--parametric-seconds`): past the bound, the report says *not complete*,
  an invariant broken on a state reached is still a counterexample, and the rest is verified for the
  data written only. The data mesh and the placed ECS are in that case.
* **Over-approximations.** A real-valued result, and a non-linear function of more than 64 possible
  arguments, are fresh symbols in the parametric runs (noted in the report): a property about them is
  decided for the data written only. Intervals are not relational. Both can only make the tool
  refuse a correct specification, never certify a wrong one.
* **The TBox's bound.** No model up to N individuals is reported as just that, not as
  unsatisfiability.
* **The cost model.** Bounds count steps of the compiled system, not time; in the generated C++ the
  same steps are counted, so a bound can be compared with each run, but not with seconds.

### What is cross-checked

| Part | Checked against |
|---|---|
| Exact numbers (`BigInt`, `Rational`) | 5,000 vectors from Python's `int` and `Fraction` |
| Safe mathematics | the real parts of Python's `cmath` principal values, on 250 inputs |
| The While small-step semantics | the interpreter: same final stores, admissibility, blocks, on 15 programs × 4 stores |
| The dataflow analyses (faithful port) | the Matita originals: 42 examples checked by `matitac` itself, and a separate Python transliteration, byte for byte |
| The corrected analyses | the worked examples of Nielson, Nielson & Hankin [[10](#ref-nielson1999)]; naive and worklist solvers agree |
| The LRAT checker | valid CaDiCaL proofs accepted; tampered ones (a hint removed, a lemma changed) refused; input and lemma identifiers interleaved |
| The HML solvers | each other, on 400 random systems each (hierarchical and mutually recursive) |
| The Declare graphs | a direct implementation of each of the 19 templates, on every word of length ≤ 6 |
| The polyhedra | post and pre are adjoint on every combination tested |
| Fresh-register automata | the paper's examples, and brute force |
| The symbolic registers | they simulate the concrete runs |
| The alignment | the Java original (OpenJDK 21): 8 hand-written and 60 random pairs, line by line and cost by cost |
| Christine | the original's outputs on its library and tests, byte for byte (`--original`); the Matita tutorial's examples; every module of the library and tests checked by the kernel |
| Matita's kernel | Matita's `basics`, `arithmetics` and `dataflow` (1,285 objects) accepted; 9 ill-typed objects refused, each for its reason |
| The partial-order reduction | the full interleaving: the same answers, costs and verdicts |
| Code generation and placement | the hand-written controls (ECS shooter, house, orders): the same call graph, APIs and answers |
| The generated C++ | the simulation: every example's clients answer the same, within their bounds |

The tests are run by `ctest` ([the libraries](../libraries/README.md) and [spec](../libraries/spec.md#tests) list them).

## References

<a id="ref-akra1998"></a>\[1\] Mohamad Akra and Louay Bazzi. 1998. On the solution of linear recurrence equations. *Computational Optimization and Applications* 10, 2 (1998), 195–210. https://doi.org/10.1023/A:1018373005182

<a id="ref-amadio2014"></a>\[2\] Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1

<a id="ref-asperti2009"></a>\[3\] Andrea Asperti, Wilmer Ricciotti, Claudio Sacerdoti Coen, and Enrico Tassi. 2009. A compact kernel for the calculus of inductive constructions. *Sadhana* 34, 1 (2009), 71–144. https://doi.org/10.1007/s12046-009-0003-3

<a id="ref-biere1999"></a>\[4\] Armin Biere, Alessandro Cimatti, Edmund M. Clarke, and Yunshan Zhu. 1999. Symbolic Model Checking without BDDs. In *Tools and Algorithms for the Construction and Analysis of Systems (TACAS '99)* (Lecture Notes in Computer Science, Vol. 1579). Springer, Berlin, Heidelberg, 193–207. https://doi.org/10.1007/3-540-49059-0_14

<a id="ref-biere2024"></a>\[5\] Armin Biere, Tobias Faller, Katalin Fazekas, Mathias Fleury, Nils Froleyks, and Florian Pollitt. 2024. CaDiCaL 2.0. In *Computer Aided Verification (CAV 2024)* (Lecture Notes in Computer Science, Vol. 14681). Springer, Cham, 133–152. https://doi.org/10.1007/978-3-031-65627-9_7

<a id="ref-blom2003"></a>\[6\] Stefan Blom and Simona Orzan. 2003. Distributed Branching Bisimulation Reduction of State Spaces. *Electronic Notes in Theoretical Computer Science* 89, 1 (2003). https://doi.org/10.1016/S1571-0661(05)80099-4

<a id="ref-boulgakov2016"></a>\[7\] Alexandre Boulgakov, Thomas Gibson-Robinson, and A. W. Roscoe. 2016. Computing maximal weak and other bisimulations. *Formal Aspects of Computing* 28, 3 (2016), 381–407.

<a id="ref-bradley2011"></a>\[8\] Aaron R. Bradley. 2011. SAT-Based Model Checking without Unrolling. In *Verification, Model Checking, and Abstract Interpretation (VMCAI 2011)* (Lecture Notes in Computer Science, Vol. 6538). Springer, Berlin, Heidelberg, 70–87. https://doi.org/10.1007/978-3-642-18275-4_7

<a id="ref-cruzfilipe2017"></a>\[9\] Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann, and Peter Schneider-Kamp. 2017. Efficient Certified RAT Verification. In *Automated Deduction – CADE 26* (Lecture Notes in Computer Science, Vol. 10395). Springer, Cham, 220–236. https://doi.org/10.1007/978-3-319-63046-5_14

<a id="ref-nielson1999"></a>\[10\] Flemming Nielson, Hanne Riis Nielson, and Chris Hankin. 1999. *Principles of Program Analysis*. Springer, Berlin, Heidelberg.

<a id="ref-sheeran2000"></a>\[11\] Mary Sheeran, Satnam Singh, and Gunnar Stålmarck. 2000. Checking Safety Properties Using Induction and a SAT-Solver. In *Formal Methods in Computer-Aided Design (FMCAD 2000)* (Lecture Notes in Computer Science, Vol. 1954). Springer, Berlin, Heidelberg, 108–125. https://doi.org/10.1007/3-540-40922-X_8
