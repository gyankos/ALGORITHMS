# Christine: a theorem prover (CoC + CIC)

A C++ port of the whole of Christine [[3](#ref-christine)] 0.3.11 (Groupoid Infinity, DHARMA License): the lexer and layout, the parser of its Coq 6.3 syntax, the desugaring, the type checker of its calculus of inductive constructions (CoC + CIC), the tactics, the module loader, and the REPL. Its use from the orchestration language (functions and theorems called from the services, records as ontologies, certified Θ bounds, the Matita-style proof tab) is in the language guide: [Christine](../language/christine.md).

| | |
|---|---|
| CMake target | `christine_lib`; the tool `christine` |
| Headers | `include/christine/christine.hpp`, `semantics.hpp` |
| Sources | `src/christine/`; the library and tests in `christine/` |
| Depends on | `operational_semantics_lib` |

[← all libraries](README.md) · [the language guide](../language/README.md)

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
constructions* [[2](#ref-asperti2009)]: strict positivity of the constructors (§6.2) and *guarded by
destructors* (§6.3: every recursive call on a variable taken apart from the same parameter).
With them a definition is total, and a proof computes: `plus_comm 2 3`, `mult_plus_distr_l 2 1 1`
reduce to `eq_refl`.  `christine/corrected/test/Matita/Tutorial.christine` checks the examples of
the Matita tutorial [[1](#ref-asperti2014)]: `opposite`, `add_comm`,
`sym_eq`, `trans_eq`, `eq_f` by `eq_ind`, Leibniz's equality `∀P. P x → P y` equivalent to `eq`,
`not_eq_O_S` by strong elimination.

**Computing in the kernel.** The reducer works by substitution (call by name), as the original;
three changes make it compute on machine-sized numbers. Substitution returns the node itself
where nothing changes (each node keeps a 64-bit filter of the names in it, so a subterm without
the variable is skipped), so an unfolding no longer copies the body; the weak-head and normal
forms of the arguments are remembered (call by need); and a closed term whose value is data is
normalised by an environment machine (`christine::options().evaluator`), which substitutes
nothing and forces each argument at most once — the calculus being confluent and strongly
normalising, the order does not change the normal form, and `test_evaluator` checks that the two
agree. A 53-bit binary multiplication by `reflexivity` took more than 10 s (a timeout), and now
takes milliseconds. The `--original` mode keeps the original's reducer.

**Binary numbers.** `Data.Bin` (`christine/lib/Data/Bin.christine`): binary naturals, least
significant bit first, with addition, subtraction, multiplication, division, square root,
shifts and comparison, all structurally recursive; proofs that `to_nat` maps the successor to
Peano's and that addition commutes; and computed theorems on 53-bit numbers.

**Integers and floating point.** `Data.Z`: integers as a sign and a binary magnitude (proved:
negation is an involution, addition commutes). `Data.Float`: IEEE-754 binary floating point in
any binary format (`binary32`, `binary64` defined), with the five rounding modes (`RNE`, `RNA`,
`RTP`, `RTN`, `RTZ`): `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `ffma`, `flt`, `fle`, `feq`, `fneg`,
`fabs`, and the interchange format (`of_bits`, `to_bits`). Each operation is defined as the
standard defines it — the exact result, rounded once — a quotient and a square root carrying a
sticky bit two bits below the precision, which decides the rounding exactly; results are kept
canonical, so equal values are equal terms. It is the specification and it computes:
`tests/test_christine.cpp` checks 2,160 operations against the processor, bit for bit, in binary32
and binary64 and the four modes the processor has (that comparison caught a fused multiply-add
that rounded the product first: a tiny product must still decide the last bit). Proved: `fneg` is
an involution, `|−x| = |x|`, NaN absorbs and is unordered; computed: `0.1 + 0.2 ≠ 0.3`,
`√2·√2 ≠ 2`, `√4 = 2`, and the fused multiply-add's case, all to nearest.

**A name is defined once.** A module is checked in an environment of its own — the prelude and the
modules it imports, nothing its importer loaded before — so it means the same whoever imports it;
its definitions are then joined to the importer's. Defining a name twice in a module, defining a
name the prelude or an imported module defines (Coq and Matita let the later definition hide the
earlier one), and importing two modules that define one name are errors
(`{:redefinition, "plus", "R1", "already defined in Coq"}`, `{:name_clash, …}`), for the library's
modules as for yours: `Data.Bin` says `bleb`, not `leb`, which is the prelude's on Peano numbers.
Importing a module brings the names of the modules it imports (`Data.Float` brings `Data.Bin`'s
and `Data.Z`'s): its terms name them, and since no name has two meanings, nothing is hidden.
`--original` keeps the original's behaviour, for the golden tests.

**COtt.** `christine::HeadReduction` (`include/christine/semantics.hpp`) is the head reduction
as a COtt small-step semantics (δ, ζ, β, μ, ι, ν, κ); `:trace e` in the REPL prints its steps.

**Records.** A record is an inductive type with one constructor whose arguments are named, `Inductive Person : Set := | mkPerson (age : nat) (is_student : bool) : Person.`; the constructor keeps the arguments' names (`Constructor::arg_names`), which are the record's fields. A `Definition` keeps its declared result type where inference gives none (a `match`), as Coq records it.

## Tests

* `christine/golden`: what the original prints on its library and tests (`--original`, byte for byte);
* `christine/expected`: the corrected outputs; `christine/corrected`: the original's test proofs accepted only because of its bugs, corrected;
* `christine/corrected/test/Matita/Tutorial.christine`: the examples of the Matita tutorial;
* `christine_tests` (ctest) runs all of them.

## References

<a id="ref-asperti2014"></a>\[1\] Andrea Asperti, Wilmer Ricciotti, and Claudio Sacerdoti Coen. 2014. Matita Tutorial. *Journal of Formalized Reasoning* 7, 2 (2014), 91–199. https://doi.org/10.6092/issn.1972-5787/4651

<a id="ref-asperti2009"></a>\[2\] Andrea Asperti, Wilmer Ricciotti, Claudio Sacerdoti Coen, and Enrico Tassi. 2009. A compact kernel for the calculus of inductive constructions. *Sadhana* 34, 1 (2009), 71–144. https://doi.org/10.1007/s12046-009-0003-3

<a id="ref-christine"></a>\[3\] Groupoid Infinity. 2015–2026. *Christine*. Software, GitHub. https://github.com/groupoid/christine
