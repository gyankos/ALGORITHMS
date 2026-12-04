# Fresh-Register Automata

Fresh-Register Automata after Tzevelekos [[1](#ref-tzevelekos2011)]: automata over an infinite set of names that keep the state space finite. The orchestration language interprets its registers FRA-style, and its [parametric automata](../language/verification.md#parametric-automata) are automata over registers in the same sense.

| | |
|---|---|
| CMake target | `fra_lib` |
| Headers | `include/fra/fra.hpp` |
| Depends on | — |

[← all libraries](README.md) · [the language guide](../language/README.md)

**Fresh-Register Automata** (`include/fra/fra.hpp`, after Tzevelekos [[1](#ref-tzevelekos2011)]). An FRA
⟨Q, q0, σ0, δ, F⟩ reads names from an infinite set 𝔸. A transition either compares the input
with a register (i), stores a name not currently in the registers (i•, locally fresh), or
stores a name never seen before in the run (i⊛, globally fresh). Configurations are
(q, σ, H), as in Definition 2. The library provides:

* the concrete runs (`accepts`, `step`);
* the finite symbolic graph over (q, dom σ), and the emptiness check built on it (`empty`, `witness`);
* the accepted words up to name permutation, one per orbit (`accepted_words`, Proposition 6).

The tests check the examples of the paper, and compare against brute force.

## References

<a id="ref-tzevelekos2011"></a>\[1\] Nikos Tzevelekos. 2011. Fresh-Register Automata. In *Proceedings of the 38th Annual ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages* (POPL '11). ACM, New York, NY, USA, 295–306. https://doi.org/10.1145/1925844.1926420
