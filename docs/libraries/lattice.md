# Lattices and Galois connections

A generic library of ordered sets, lattices, closure operators, Galois connections and fixpoints, after H. A. Priestley, *Ordered Sets and Complete Lattices: A Primer for Computer Science* [[1](#ref-priestley2002)]. It is instantiated as the interval domain of the [interval contracts](mdf.md#interval-contracts), and the same Galois connection gives the orchestration language its `e in I` conditions.

| | |
|---|---|
| CMake target | `lattice_lib` (header-only) |
| Headers | `include/lattice/lattice.hpp` |
| Depends on | — |

[← all libraries](README.md) · [the language guide](../language/README.md)


`include/lattice/lattice.hpp` is a generic, header-only library. Its definitions and names
follow H. A. Priestley, *Ordered Sets and Complete Lattices: A Primer for Computer Science*
[[1](#ref-priestley2002)].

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

## References

<a id="ref-priestley2002"></a>\[1\] Hilary A. Priestley. 2002. Ordered Sets and Complete Lattices: A Primer for Computer Science. In *Algebraic and Coalgebraic Methods in the Mathematics of Program Construction* (Lecture Notes in Computer Science, Vol. 2297). Springer, Berlin, Heidelberg.
