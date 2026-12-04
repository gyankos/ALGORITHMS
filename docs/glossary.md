# Glossary

[README](../README.md) · [The language guide](language/README.md)

Each term in plain words first, then what it is precisely, and where it is treated.

**Abstract interpretation.** Running a program on *ranges* of values instead of values, so one run
covers every input. Here the ranges are intervals; the method is sound by a Galois connection (see
below). [Data](language/data.md#contracts-and-invariants), [mdf](libraries/mdf.md#interval-contracts).

**Alignment (of ontologies).** Matching two schemas that name things differently: which concept and
which field of one corresponds to which of the other, with a cost. Computed by minimum-cost maximum
flow over the pairs of fields, costed by the distance between their names.
[Ontologies](language/ontologies.md#alignment), [onto](libraries/onto.md).

**Ambient (mobile).** A named place that contains processes and other ambients, and can move or be
opened. Here a location, a client and the messenger of a call are each an ambient (Cardelli and
Gordon's calculus [[2](#ref-cardelli1998)], in a finite-control fragment [[3](#ref-charatonik2002)]). [ambient](libraries/ambient.md).

**Atomic region, transaction.** Steps that happen as one: nobody sees the state in between. Here an
`atomic` block, or a region of locks the tool adds against a race, becomes one Multi-CCS transaction.
[Verification](language/verification.md#atomic-blocks-are-transactions).

**Branching bisimilarity.** Two systems are branching bisimilar when each can match the other's
visible steps, possibly after invisible ones that change nothing visible. Checking a property on the
smaller of two such systems gives the same answer. Here: divergence-preserving, by signature
refinement. [Verification](language/verification.md#for-every-value-of-the-clients-parameters).

**CerCo.** *Certified Complexity* [[1](#ref-amadio2014)]: costs measured on the compiled code and lifted back to the source,
so the source gets a bound proven to hold for the program that actually runs.
[Costs](language/costs.md).

**Certified.** Here: composed, every contract proven, no race, no deadlock, no run aborting, every
property and pathway holding (on the runs of the data written, and for every value of the parameters
as far as explored), the TBox consistent; then each computation gets its cost bound.
[Verification](language/verification.md).

**CIC (calculus of inductive constructions).** The type theory of Coq and Matita: programs and
proofs are the same kind of term, and inductive types (numbers, lists, trees) come with recursion
principles. Christine implements it. [Christine](language/christine.md).

**Contract.** What a function requires of its inputs and guarantees of its result, as intervals.
[Data](language/data.md#contracts-and-invariants).

**Curry–Howard.** Proofs are programs: a proof by induction is a recursive function, a case analysis
is a `match`. The IDE shows a proof in progress as such a program.
[Christine](language/christine.md#proving-in-the-ide-as-in-matita).

**Declare.** A set of templates for requirements on the order of activities (`Response(a, b)`: every
`a` is followed by a `b`), defined in LTLf. [Requirements](language/requirements.md#declare-clauses).

**Fixpoint (least μ, greatest ν).** A recursive definition's solution. "Eventually" is a least
fixpoint (it must be reached in finitely many steps), "always" a greatest one (it may hold forever).
[hml](libraries/hml.md).

**Fresh-register automata.** Automata that read values from an infinite set but only remember a few,
in registers, and compare them for equality; so their state space stays finite. Here the data of a
run is kept the same way. [fra](libraries/fra.md).

**Galois connection.** A pair of maps between concrete values and their abstractions (here: sets of
numbers and intervals) such that abstracting loses information only in the safe direction. It is what
makes interval reasoning sound. [lattice](libraries/lattice.md).

**HML (Hennessy–Milner Logic).** A logic of what steps a system can or must take: `<call S.f> tt`
(some step calls `S.f`), `[call S.f] φ` (every such step leads to φ); with recursion it expresses
"always", "eventually", and the modal μ-calculus. Here extended with conditions on the data.
[Requirements](language/requirements.md).

**Interleaving.** One order in which the steps of concurrent clients happen. The verification covers
all of them. [Verification](language/verification.md#the-runs).

**Intent.** A client: a request with its own data, waiting for its answer.
[Architecture](language/architecture.md#clients-intents).

**LTLf.** Linear temporal logic on finite traces: "next", "until", "eventually", "always" over one
run that ends. [Requirements](language/requirements.md#declare-clauses).

**LTS (labelled transition system).** The states a system can be in, and its steps between them,
each labelled by what it does. What the logic is checked on. [hml](libraries/hml.md).

**Multi-CCS.** A process calculus (Gorrieri and Versari [[4](#ref-gorrieri2015)]) where a sequence of actions can be made one
atomic transaction (a *strong prefix*). [ambient](libraries/ambient.md).

**Ontology.** A schema: concepts with typed fields. [Ontologies](language/ontologies.md).

**Parametric verification.** Checking the system for every value the clients' contracts allow, not
only the values written: the values are symbols, and the states carry conditions on them.
[Verification](language/verification.md#for-every-value-of-the-clients-parameters).

**Partial-order reduction.** Not exploring orders of steps that cannot make a difference (steps on
data no one else touches), while keeping every verdict.
[Verification](language/verification.md#partial-order-reduction).

**Probe.** A call by meaning, `probe "send payment"(…)`, resolved at deployment to the function
whose header aligns best. [Ontologies](language/ontologies.md#probes-asking-by-meaning).

**Race.** Two services of one location access the same variable, one writing, with nothing ordering
them. [Verification](language/verification.md#races).

**Safe mathematics.** Every function is defined everywhere: where it is undefined mathematically it
returns a fixed safe value (as Lean's Mathlib does) and flags the step.
[Data](language/data.md#numbers-and-safe-mathematics).

**Small-step semantics.** The meaning of a program as the individual steps it takes; written here
with COtt. [operational_semantics](libraries/operational_semantics.md).

**TBox.** Description-logic axioms on what the data is made of: an entity has exactly one identifier,
a door is on a wall. [The TBox](language/tbox.md).

**Θ (tight bound).** A bound that is reached up to a constant factor: the worst case grows exactly
that fast. [Christine](language/christine.md#certified-cost-cerco-on-christine-θ).

**While.** The small imperative language of the services' code: assignments, `if`, `while`, calls.
[Architecture](language/architecture.md#the-while-language).

## References

<a id="ref-amadio2014"></a>\[1\] Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1

<a id="ref-cardelli1998"></a>\[2\] Luca Cardelli and Andrew D. Gordon. 1998. Mobile Ambients. In *Foundations of Software Science and Computation Structures (FoSSaCS '98)* (Lecture Notes in Computer Science, Vol. 1378). Springer, Berlin, Heidelberg, 140–155.

<a id="ref-charatonik2002"></a>\[3\] Witold Charatonik, Andrew D. Gordon, and Jean-Marc Talbot. 2002. Finite-Control Mobile Ambients. In *Programming Languages and Systems (ESOP 2002)* (Lecture Notes in Computer Science, Vol. 2305). Springer, Berlin, Heidelberg, 295–313. https://doi.org/10.1007/3-540-45927-8_21

<a id="ref-gorrieri2015"></a>\[4\] Roberto Gorrieri and Cristian Versari. 2015. *Introduction to Concurrency Theory: Transition Systems and CCS*. Springer, Cham. https://doi.org/10.1007/978-3-319-21491-7
