# COtt: small-step semantics in C++

Language semantics and small-step semantics defined by prioritised rules, with the generation of the transition graph; any COtt transition graph becomes an HML `LTS`. The small-step semantics of the While language, the Multi-CCS reduction of the ambients, Christine's head reduction and its block machine are all written with it.

| | |
|---|---|
| CMake target | `operational_semantics_lib` (header-only) |
| Headers | `include/operational_semantics/` (`language_semantics.h`, `small_step_semantics.h`, `to_lts.h`, …) |
| Depends on | `hmllib` for `to_lts.h` |

[← all libraries](README.md) · [the language guide](../language/README.md)

![](../../COtt.png "COtt: Cooking with Symbols")

> In [Ferrara Dialect](https://en.wikipedia.org/wiki/Emilian%E2%80%93Romagnol) *(èsar) cott* means "to be cooked" (e.g., *l'è cott!*), but also "to be knackered/wasted" (e.g., *a't j'è pròpria còtt!*). This acronym 
> is a crasis for *C*, as this is a C++ library, and *Ott* [[2](#ref-sewell2010)], the original tool
> from which I took inspiration for making this library.

Why on Earth would you need to use Rust for writing functional code, when the only thing you need is a proper way 
to better structuring your code? Fear not, as this library is what it needs for having both automatic memory
management à la Java (shared_pointers) with automated recursive view of your rules expressed in lambda notation through
[Yoneda's Lemma](https://en.wikipedia.org/wiki/Yoneda_lemma#Representable_functor).


Some examples given with this library include:

 * Implemeting [natural numbers arithmetics semantics](../../examples/uint_arithmetics.cpp) while directly evaluating to ```size_t```
 * Implementing [finite CCS small-step semantics](../../examples/finite_ccs.cpp) while generating the LTS.

## Changes made when merging COtt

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

## Small-step semantics of the While language

`mdf::sos::WhileSemantics` is a COtt `small_step_semantics<Config, Step>`. It implements the
structural operational semantics of Nielson & Nielson [[1](#ref-nielson2007)] for the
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

## References

<a id="ref-nielson2007"></a>\[1\] Hanne Riis Nielson and Flemming Nielson. 2007. *Semantics with Applications: An Appetizer*. Springer, London.

<a id="ref-sewell2010"></a>\[2\] Peter Sewell, Francesco Zappa Nardelli, Scott Owens, Gilles Peskine, Thomas Ridge, Susmit Sarkar, and Rok Strniša. 2010. Ott: Effective tool support for the working semanticist. *Journal of Functional Programming* 20, 1 (2010), 70–122. https://doi.org/10.1017/S0956796809990293
