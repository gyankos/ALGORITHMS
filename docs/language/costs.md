# Costs: certified complexity and fees

[← the guide](README.md) · previous: [Christine](christine.md) · next: [Verification](verification.md)

**In short.** Every function and every client's request gets a guaranteed upper bound on the number of steps it takes, as a formula in its inputs ("18 × items + 19"), and, with a tariff, a price. The generated C++ counts the same steps, so you can compare each real run with its bound.

When a specification is correct, every function and every client's whole computation gets a
**certified cost**: a symbolic formula in its inputs for the number of steps of the compiled
system, its big-O, and its worst case over the contract. With a `tariff`, each client gets a fee.

## CerCo's labelling approach

Certification follows CerCo, *Certified Complexity* [[1](#ref-amadio2014)]: the compiler knows how many
steps of the compiled ambient system each construct takes (its cost label), and lifts these
costs back to the source:

* a test costs the maximum of its branches;
* a loop costs its iteration bound times its body. The bound is known for **counter loops**:
  `while (i < e)` (or `<=`, `>`, `>=`) that increment `i` by a constant exactly once.
  Any other loop has no certified bound, and its function has none;
* a call adds the callee's cost; a Christine call its certified Θ bound (see
  [Christine](christine.md#certified-cost-cerco-on-christine-θ));
* an `atomic` region with no call and no loop is one transaction: one step, plus its unlocks.

## The report

For each client the report gives the bound for its data, the steps measured in the run of that
client alone (which must not exceed the bound), and the fee (the tariff times the bound) with
the highest fee any data within the contract could reach. From
[`examples/specs/shop.orch`](../../examples/specs/shop.orch):

```
== the users' computations
  alice -> Till.checkout
      cost: 18·max(0, items) + 19   O(items)
      worst case over the contract: 199 steps
      bound on this data: 91 steps; measured: 91..91
      fee: 0.182 (0.002 per step; at most 0.398 for any data in the contract)
```

From the [robotics example](data.md#use-case-robotics):

```
      cost: 5·max(0, n) + 20   O(n)
      worst case over the contract: 120 steps
```

## The same count at run time

The C++ projects generated for the C++ Actor Framework count their steps with the same cost
model, so a call's actual steps can be compared with its certified bound. The control terminal
prints both (`predicted` against `actual`), and `tests/test_caf.sh` checks, for every example,
that each client stays within its bound (see the [IDE walkthrough](../ide.md#generate-caf-c)).
The actual count is often equal to the bound, and never above it; it is below where the bound
takes the worst branch, a loop exits early, or a Christine function runs below its worst case
(the orders example: 16 steps against a bound of 17).

## Use cases

* **FinTech, per-request billing.** `tariff 0.001 per step;` prices every request before it runs,
  and the report gives the highest fee any data in the contract could reach
  ([ledger](architecture.md#use-case-a-fintech-ledger)).
* **AI agents, step budgets.** A tool-using agent's workflow has a certified ceiling on its steps
  and fee, so a runaway loop is ruled out before deployment
  ([agents](requirements.md#use-case-ai-agents-under-guardrails)).
* **Robotics, hard deadlines.** A control loop's step count is a formula in its cycles, independent
  of the hardware ([robot](data.md#use-case-robotics)).

## References

<a id="ref-amadio2014"></a>\[1\] Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1
