# Christine: proofs and certified functions in the services

[← the guide](README.md) · previous: [Declarative](declarative.md) · next: [Costs](costs.md)

**In short.** For functions whose correctness or cost matters most, you can write them in a proof assistant, prove properties about them, and call them from your services. Each comes with a guaranteed bound on its cost that is also tight: the worst case really grows that fast.

An optional extension: modules of the [Christine](../libraries/christine.md) theorem prover
(CoC + CIC, in Coq 6.3 syntax) inside a specification. Their functions and proven theorems are
called from the services' While code; each is verified, compiled into a private function of the
calling service, and given a certified, tight Θ bound. Their inductive types are data types of
the services, and their records are concepts of ontologies.

```
christine { Module Stats. … }         a module, in Christine's syntax
christine "Stats.christine";          a module's file
@inject "Stats.christine";            the same: an injected .christine file is a module
… r := Stats.sum_upto(a) + Coq.minus(a, b); ok := Stats.plus_0_r(a); …
```

## Calling Christine

The modules are checked by Christine first: one that does not check stops everything, with the
error at its declaration. Their functions and theorems are called from the While bodies, `M.f(…)`
(or `f(…)` when `f` is not a function of the language: `fact` is the language's, `Stats.fact`
Christine's), and only there; Christine calls only Christine.

Each function is verified and compiled once, outside the state space, into a **private function**
of the calling service: not in its API, not aligned, not callable by clients. In the LTS a call is
**one step**, which runs the verified machine to its result; the step carries the blocks the
machine ran (which the measured runs add) and the certified bound (which the certifier adds). So
Christine never enters the state space.

* **Extraction.** A definition is lowered to a first-order functional program: types and proofs
  erased, fixpoints specialised for the functions they are given (`map f l`), eliminators as
  matches. A definition taking values is compiled once and called, like a fixpoint that does not
  recur, and a computed argument is bound once (`let`) and shared by its uses — values are
  immutable; inlining both at every use repeated their code, exponentially in the depth of the
  calls. Only constants and definitions taking functions are inlined. A theorem is a proposition: its proof is erased, and
  the call returns 1.
* **Execution.** Three readings of the same extracted program, each with its own job:
  * **the block machine** (COtt small-step semantics): blocks of straight-line code on numbers, a
    structured value one integer (nested pairs). It is the model the cost certificate bounds
    (CerCo's labelling counts its blocks), and nothing else runs it;
  * **the services' runtime** (`spec/christine_rt.hpp`), which runs the call in the simulation: a
    Peano number, an enumeration's constructor or a proof is a 64-bit word; a value of a general
    inductive type is a node (its constructor, its fields) shared, never copied — values are
    immutable, so sharing is safe. A match jumps on the constructor's index, and a matched variable
    read nowhere after gives its node's fields away (moved, not copied) when nothing else holds the
    node. The prelude's arithmetic on Peano numbers (`plus`, `mult`, `minus`, `max`, `leb`, `ltb`,
    `beq_nat`, `evenb`) is one machine operation each rather than n activations: a name is defined
    once, so `Coq.plus` is the prelude's, and the tests check each against the program's own
    definition. The runtime keeps its own stack: a recursion a million activations deep runs in
    memory. One step is counted per activation and per match, never more than the blocks the
    certificate bounds (`tests/test_christine_spec.cpp` checks both, case by case);
  * **native C++** in the generated projects (`spec::chr::structured_cpp`): a word is a
    `std::int64_t`, each general inductive type a C++ type of its own — a `std::variant` of one struct
    per constructor, its fields typed, held by `std::shared_ptr<const T>` — a match a `switch`, a
    function a C++ function. The extraction erases types; they are inferred back, first order (a
    field of a type parameter, or a variable where two types meet, is a boxed `orch::chr::Any`). The
    project's runtime supplies only the checked arithmetic (`orch::chr::add`, `mul`, `succ`,
    `monus`). `tests/test_caf.sh` checks that the generated C++ answers as the simulation does.

  A natural number past 2^63 − 1 (a successor, a sum, a product) is an **overflow**: inadmissible,
  as the language's own `int64` operations are — the call reports it and returns 0. A Peano result
  is known to lie in [0, 2^63 − 1], which the contracts' interval analysis uses.
* **Data.** A Peano number is a word, an enumeration (`bool`) its constructor's index; the
  general inductive types are [data types](data.md#data-types-tagged-unions-and-tuples) of the
  services, converted at the boundary. A number passed where `Data.Bin`'s `bin`, `Data.Z`'s `z`
  or `Data.Float`'s `float` is expected becomes that value, and such a result becomes a number
  again (`mdf::christine_value`, `mdf::number_value`), in the simulation and in the C++ alike.
  [`examples/specs/christine_numbers.orch`](../../examples/specs/christine_numbers.orch) checks it
  end to end for `bin` and `z`, and
  [`examples/specs/christine_floats.orch`](../../examples/specs/christine_floats.orch) for
  `Data.Float`: `0.1 + 0.2 = 0.30000000000000004`, `0.1 · 3` the same, `fma(0.1, 10, −1) = 2^−54`.
  Only binary64 values cross the boundary: a float result of any other format is inadmissible,
  so a float result is known to lie within ±(2^53 − 1)·2^971, and storing it into a `DOUBLE` cannot
  overflow. Data.Float's binary64 operations to nearest — `fadd64`, `fsub64`, `fmul64`, `fdiv64`,
  `fsqrt64`, `ffma64`, its definitions at `binary64` and `RNE` — run as the processor's operations,
  one instruction each, in the block machine the certificate bounds, in the simulation's runtime
  and in the generated C++; their cost is certified (a call of one: 5 blocks, Θ(1)), and the tests
  check each against its definition bit for bit (signed zeros, subnormals, infinities, NaN,
  overflow). The general operations (`fadd f m x y`, any format and mode) run as defined; their
  cost is not certified, as they recurse twice on overlapping parts of a bin.

  An inadmissible operation in a run of the intents — an overflow, an infinite or NaN float read
  back — aborts that run, and the report names it.

## Inductive types as data types

The general inductives of a module (not Peano numbers, enumerations or propositions) are data
types of the services: `list`, `tree`, … with their constructors as tags.
[`examples/specs/christine_lists.orch`](../../examples/specs/christine_lists.orch):

```
christine {
Module L.
Fixpoint upto (n : nat) : list nat := match n with | Zero => nil nat | Succ k => cons nat k (upto k) end.
Fixpoint total (l : list nat) : nat := match l with | nil => Zero | cons x xs => plus x (total xs) end.
}
service Calc at Here {
  local l : list;
  …
    l := L.upto(n);
    match l {
      list.cons(x, rest) => { h := x; }
      list.nil => { h := 0; }
    }
    s := L.total(list.cons(10, l));
```

The private functions are printed as structured recursive While (and C++ for CAF): a match per
eliminator, a recursive call per recursive argument.

## Records as ontologies

A **record** is an inductive type with one constructor whose arguments are named:

```
Inductive Person : Set := | mkPerson (age : nat) (is_student : bool) : Person.
```

The records of a module are the concepts of an ontology named after it (`nat` INTEGER, `bool`
BOOLEAN, a record CONCEPT, `list` LIST). A service of that ontology keeps one in a `record`
variable, passes it to the module's functions (as the value `Person.mkPerson(q.age, q.is_student)`)
and takes one back field by field; it can send it to a service of another ontology, aligned as
any. [`examples/specs/christine_records.orch`](../../examples/specs/christine_records.orch):

```
service Registry at Office ontology "People" {
  record q : "Person";
  …
    q.age := k;
    q.is_student := 1;
    q := People.older(q);
    n := call Campus.enrol(q);          // Campus's ontology: concept "Member" { "Age" … "Student" … }
    q := People.graduate(q);
    return People.age_of(q) + n;
```

## Certified cost: CerCo on Christine, Θ

A total function has a bound in its arguments that is **tight**: Θ of the worst case for the
arguments' measures (value, bit length, size, height). By the cases of the Master theorem:

* structural recursion, one call per activation (lists, Peano numbers): size + 1 activations;
* divide and conquer on disjoint parts (trees, Akra–Bazzi [[1](#ref-akra1998)]): at most (size + 1)·(height + 1);
* subtract and conquer with a ≥ 2 calls on the same part: Θ(aⁿ).

Where no polynomial or exponential form exists but the contract bounds the arguments, the worst
case is certified by running the machine on every input of the contract. A bound that does not
depend on the arguments (a record accessor: 3 blocks) needs none of them.

```
== Christine, compiled into the services (private functions)
  Calc: Coq.minus : (n : nat) -> (m : nat) -> nat
      certified: at most 10·@0 + 12 blocks   Θ(@0)
  Calc: Stats.fact : (n : nat) -> nat
      note: certified by running the machine (COtt) on each of the 6 inputs of the contract: at most 950 blocks
  Calc: Stats.plus_0_r : (n : nat) -> eq nat (plus n Zero) n   (a theorem: returns 1)
  Calc: Stats.sum_upto : (n : nat) -> nat
      certified: at most 6·@0 + (@0 + 3)·(max(0, 6·(max(0, @0) + 1)) + 7) + 9 blocks   Θ(@0²)
```

## Proving in the IDE, as in Matita

The IDE's **Christine** tab is an interactive prover in the manner of Matita [[2](#ref-asperti2014)] (see the
[IDE walkthrough](../ide.md#christine)):

* the module's script in an editor of its own, kept in sync with the file;
* the **locked region**: the sentences executed. ▶ executes the next, ◀ undoes the last, ↧ goes
  to the cursor, ⏮ / ⏭ the start / the end (Ctrl+Alt+↓ ↑ Enter Home End); editing inside the
  locked region undoes down to the edit;
* **tactics are tried where they are written**: one that fails is marked like a compile error,
  and the locked region stops before it; a proof may stay unfinished (no `Qed`);
* the **goals**, with their hypotheses;
* **the proof as a program** (Curry–Howard), in While syntax: a case per constructor, an
  induction hypothesis as a recursive call, open goals as `…`;
* the **browser**: the inductives with their constructors and eliminators, the definitions, the
  theorems closed or open.

An induction on a binary tree, one goal still open:

```
Inductive tree : Set := | leaf : tree | node (l : tree) (v : nat) (r : tree) : tree.
Fixpoint size (t : tree) : nat := match t with | leaf => Zero | node l v r => Succ (plus (size l) (size r)) end.
Theorem size_ge : forall (t : tree), le Zero (size t).
Proof.
induction t.
 apply le_n.
```

```
private function size_ge(t : tree) -> INTEGER
{
  // by structural induction on t (tree): P(t) := le Zero (size t)
  match t {
    tree.leaf => {
      return 1;   // (fun (n) => le_n(n))(Zero)
    }
    tree.node(t1, a, t2) => {
      IHt1 := size_ge(t1);   // the induction hypothesis
      IHt2 := size_ge(t2);   // the induction hypothesis
      return …;   // to prove
    }
  }
}
```

## The prover itself

The port, its faithful and corrected modes, the kernel's positivity and guardedness checks, the
tactics and the REPL are described in the [christine library](../libraries/christine.md).

## References

<a id="ref-akra1998"></a>\[1\] Mohamad Akra and Louay Bazzi. 1998. On the solution of linear recurrence equations. *Computational Optimization and Applications* 10, 2 (1998), 195–210. https://doi.org/10.1023/A:1018373005182

<a id="ref-asperti2014"></a>\[2\] Andrea Asperti, Wilmer Ricciotti, and Claudio Sacerdoti Coen. 2014. Matita Tutorial. *Journal of Formalized Reasoning* 7, 2 (2014), 91–199. https://doi.org/10.6092/issn.1972-5787/4651
