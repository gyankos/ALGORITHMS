# formallogic

Two libraries, merged into one CMake project:

* **Theory of Concurrent Systems** (`include/ccs`, `include/hml`): Regular CCS with the
  generation of its LTS, and Hennessy–Milner Logic on finite LTSs.
* **Matita Dataflow Library, C++ port** (`include/mdf`): the monotone dataflow frameworks
  (AE, RD, VB, LV) for the While language.

## Theory of Concurrent Systems (CCS and HML)

This repository provides some implementations of the theory of concurrent systems

* CCS: this library is supporting Regular CCS and its behavioural semantics (i.e., the generation of a LTS out of a Regular CCS formula)
* HML: this library supports simple HML semantics for finite LTS.

Suggested Reading:

* R. Gorrieri, C. Versari. "[Introduction to Concurrency Theory. Transition Systems and CCS](https://link.springer.com/book/10.1007/978-3-319-21491-7)" Texts in Theoretical Computer Science. An EATCS Series, Springer 2015, ISBN 978-3-319-21490-0, pp. 1-321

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

```sh
cmake -S . -B build
cmake --build build
./build/all_lib          # faithful: the examples of all_lib.ma and the other .ma files
./build/compare          # faithful vs corrected, on every example program and analysis
cd build && ctest        # unit tests + byte-for-byte comparison with the reference
```

Requirements: a C++20 compiler (tested with GCC 13 and Clang 18) and CMake ≥ 3.16.
No third-party dependencies. Options: `MDF_BUILD_EXAMPLES`, `MDF_BUILD_TESTS` (both ON).
The library installs as `matita_dataflow::matita_dataflow` (`cmake --install build`).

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

### License

Like the original, GNU General Public License v3 or later (see `COPYING`).
Original Matita code © 2013 Giacomo Bergami.
