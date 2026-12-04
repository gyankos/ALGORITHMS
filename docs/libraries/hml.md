# HML: Hennessy–Milner Logic with recursion

Hennessy–Milner Logic on finite labelled transition systems: formulas, their semantics, recursion by systems of equations (least and greatest fixpoints), the temporal patterns `inv`, `pos`, `even`, `safe`, and mutually recursive equations (the modal μ-calculus written as equations). It is the model checker of everything else: program graphs, CCS, the ambients of the orchestration language and its Declare clauses all become an `LTS` it checks.

| | |
|---|---|
| CMake target | `hmllib` |
| Headers | `include/hml/` (`LTS.h`, `Rel.h`, `basic.h`, `hml_formula.h`, `semantics.h`, `system.h`) |
| Depends on | — |

[← all libraries](README.md) · [the language guide](../language/README.md)

## What it provides

* **Formulas** (`hml_formula.h`): `tt`, `ff`, `⟨a⟩φ`, `[a]φ`, `∧`, `∨`, variables `REC(j)`; action sets, *activities* (`basic.h`: the set of actions that have some property, a named test on labels) and *conditions* (`ATOM(Condition)`: a named test on states, for HML modulo the data).
* **Systems of equations** (`system.h`): `solve_system` (Kleene iteration, hierarchical systems), `solve_system_local` (a worklist solver giving the same fixpoints, re-evaluating a state only when a successor changed), and the patterns `inv`, `pos`, `even`, `safe`, which take an optional action set to range over.
* **Mutually recursive equations** (`semantics.h`): `solve_equations`, where any equation may refer to any other. The order of the equations is the priority of their fixpoints, the first outermost, as in Mader's hierarchical equation systems; strongly connected components are solved depended-upon first, a component of one fixpoint type as one simultaneous fixpoint (Bekić), a mixed one by nested iteration. `solve_equations_naive` is the nested iteration that defines the solution.

`hml_tests` checks the solvers against each other on 400 random systems each: `solve_system_local` against `solve_system`, and `solve_equations` against `solve_system` on hierarchical systems and against `solve_equations_naive` on mutually recursive ones.

How the orchestration language uses it is in [Requirements](../language/requirements.md).

## Origins: theory_of_concurrent_systems

* **CCS:** Regular CCS and its behavioural semantics (the generation of an LTS from a
  Regular CCS formula).
* **HML:** Hennessy–Milner Logic for finite LTSs, with recursion through systems of
  equations solved by least and greatest fixed points (`solve_system`, `inv`, `pos`, `even`,
  `safe`).

Suggested reading: Gorrieri and Versari's *Introduction to Concurrency Theory* [[1](#ref-gorrieri2015)].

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

## References

<a id="ref-gorrieri2015"></a>\[1\] Roberto Gorrieri and Cristian Versari. 2015. *Introduction to Concurrency Theory: Transition Systems and CCS*. Springer, Cham. https://doi.org/10.1007/978-3-319-21491-7
