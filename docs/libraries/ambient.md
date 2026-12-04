# Mobile ambients, Multi-CCS and components

Finite-control mobile ambients with Multi-CCS strong prefixes (atomic transactions), registers interpreted FRA-style, and components after Wright# [[3](#ref-chondamrongkul2019)]: While functions with interval contracts deployed in ambients, with race detection, automatic locks, RPC by messenger ambients, deadlock checks at deployment, CerCo cost labels and dead-code elimination. This is what an orchestration specification compiles to.

| | |
|---|---|
| CMake target | `ambient_lib` |
| Headers | `include/ambient/` (`process.hpp`, `calculus.hpp`, `data.hpp`, `architecture.hpp`, `cost.hpp`, `deadcode.hpp`) |
| Depends on | `matita_dataflow`, `hmllib`, `operational_semantics_lib`, `fra_lib` |

[← all libraries](README.md) · [the language guide](../language/README.md)

Three layers, each usable on its own: [fresh-register automata](fra.md) (a library of their own), the ambients with Multi-CCS and their registers, and the components. The headers explain the rules in full.

## Finite-control mobile ambients with Multi-CCS

`include/ambient/process.hpp`, `calculus.hpp`.

* *Ambients.* `n[P]` with the capabilities `in n`, `out n` and `open n`, as in Charatonik,
  Gordon & Talbot [[2](#ref-charatonik2002)]. `finite_control` checks a sufficient syntactic discipline
  (recursion never under `|`, nor inside an ambient that is never opened) and bounds the
  active ambients. This is *not* the paper's type system.
* *Multi-CCS.* Gorrieri & Versari's calculus [[4](#ref-gorrieri2015)], with the SOS of Moschese's thesis [[5](#ref-moschese)]:
  * strong prefixes `⌊α⌋.P` make atomic transactions;
  * labels are sequences of actions, and `Sync` merges two sequences, cancelling at least one complementary pair;
  * communication is local to an ambient.
* *Values travel as messages.* `a!(e⃗)` with `a?(x⃗)` becomes `x⃗ := e⃗`.
* *Prefixes as effects.* A prefix can act on registers: a guard `[b]`, an assignment, an
  input (FRA-style: any value, `x•` or `x⊛`), or an event `@e`.
* *COtt and HML.* The reduction semantics is a COtt `small_step_semantics`, so its graph
  becomes an HML `LTS`.

Example: three dining philosophers deadlock when they take the forks one at a time. They do
not when each takes both forks in one transaction, `⌊up_i!⌋.up_j!.eat`.

## Registers

`include/ambient/data.hpp`. Data stays out of the names.

* *Concrete:* values from `mdf/numeric.hpp`, a history and an input word.
* *Symbolic (FRA-style):* only the partition of the registers into classes known to be equal.
  * An input has finitely many outcomes, whatever the domain: equal to one of the classes,
    or `x•` / `x⊛`.
  * An if-then-else is two transitions from one configuration, labelled `[b]` and `[!b]`,
    unless the partition decides `b`.
  * The symbolic LTS is finite, and the tests check that it simulates the concrete runs (`abstracts`).

## Components

`include/ambient/architecture.hpp`, after Wright#.

* *Locations and variables.* Locations are ambients and own their variables.
* *Components.* A component lives in one location and offers functions. Their bodies are
  While statements (`from_while` takes a plain `mdf::Stm`) extended with calls and
  `atomic` blocks. Each function has an `Api` contract: input intervals for its
  parameters, an output interval, and optional bounds on internal variables.
* *One invocation at a time.* A component is one process that serves one invocation at a
  time, `Srv_C = Σ_f call_C_f?(params).body.ret_C_f!(result).Srv_C`. Recursion is rejected.
* *Calls.* Values cross ambients only as arguments and results.
  * A call within a location is a local handshake.
  * A call to another location is an RPC by mobile ambients. A messenger
    `rq[out L. in M. call! . ret? . rt[out M. in L. go?. …]]` carries the argument values
    and the caller's continuation, and the two locations open it.
* *Races* can only happen inside one location, between functions of *different* components
  (`races()`). `SyncPolicy::automatic` wraps every maximal call-free run that touches a racy
  variable in an atomic region. A region locks its variables in one Multi-CCS transaction,
  `⌊lock_x!⌋.lock_y!. … unlock_x!.unlock_y!`, so lock order cannot cause a deadlock.
* *Verification* (`verify`) is modular and assume-guarantee, by the interval abstract interpretation:
  * a call checks its arguments against the callee's input intervals, and assumes the callee's output interval;
  * outside atomic regions, a location variable that another component writes is re-read
    within its invariant;
  * whatever is not proven is checked at run time. A call outside the callee's input
    contract is refused and the computation aborts (`@abort:…`); clients always check
    their inputs.

```cpp
using namespace amb::arch;
Architecture a;
a.location("Bank");
nat balance = a.variable("Bank", "balance", Number(100), Interval::at_least(Rational(0)));
a.component("Teller", "Bank");
nat amount = a.local("Teller", "amount"), old = a.local("Teller", "old");
Api api; api.input(amount, Interval::closed(Rational(0), Rational(1000)));
a.define("Teller", Function{"deposit", {amount},
    seq({arch::assign(old, Var(balance)), arch::assign(balance, Var(old) + Var(amount))}),
    Var(balance), api});
// … a second component of Bank also writing balance …
a.client("alice", "Teller", "deposit");
for (auto& r : a.races()) …                       // Bank.balance, write/write
Compiled c = a.compile({SyncPolicy::automatic});  // locks, contracts, finite-control check
auto sym = amb::symbolic_lts(c.system, c.defs, c.regs);                 // finite, any input
auto run = amb::concrete_lts(c.system, c.defs, c.regs, {Number(50)});  // one input word
```

## Aborts and deadlocks

* *Aborts.* An abort (a refused call, a broken contract) ends the whole computation, so no
  process is left waiting on a lock or a reply of the aborted one.
* *Deadlocks.* A component serves one invocation at a time, and no lock is held across a
  call, so a deadlock needs a circular wait between components. Deployment (`compile`)
  checks for it:
  * When a client's chain of calls re-enters a busy component, the deadlock is certain.
    The deployment is refused at once, without exploring.
  * When a cycle among components is fed by at least two clients, the deadlock is only
    possible. The symbolic LTS is then explored, which is finite for any input. A
    reachable deadlock refuses the deployment, with the shortest trace to it.
  * With neither, the system is deadlock-free by construction.
* *Concrete runs.* `check_deadlocks(compiled, inputs)` checks a concrete run the same way.
  A client still waiting for input, once the input word is exhausted, does not count as
  deadlocked.
* *Names.* The states of the symbolic and concrete LTSs are named with the registers'
  names.
* *Interleavings are simulated, not executed.* The LTS holds every interleaving of the
  clients' runs. Each client brings its own data (`Inputs::by_ambient`), so the outcomes
  are those of all the possible concurrent runs. Concurrency shows where clients reach the
  same information on other microservices.
* *Confluence reduction.* The moves of the RPC messengers (`rq#`, `rt#`) are invisible
  and confluent, so they are taken alone, without being interleaved with the other steps
  (`Options::confluent_prefixes`). Every observable behaviour stays.

`examples/ambients.cpp` shows a lost update that is reachable without synchronisation and
gone with automatic locks. It also shows a contract that is proven only inside the atomic
regions, and an input outside the contract that is refused before any RPC starts.

## Costs and dead code

* `cost.hpp`: the CerCo [[1](#ref-amadio2014)] cost language (symbolic formulas over the inputs, `max`, `log`, `2^x`, big-O and Θ, substitution, finiteness) and the cost labels of the compiled system, lifted back to the source: see [Costs](../language/costs.md).
* `deadcode.hpp`: the code no client can reach, by a forward interprocedural abstract interpretation on intervals: see [Verification](../language/verification.md#dead-code-relative-to-the-clients-api).

## References

<a id="ref-amadio2014"></a>\[1\] Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1

<a id="ref-charatonik2002"></a>\[2\] Witold Charatonik, Andrew D. Gordon, and Jean-Marc Talbot. 2002. Finite-Control Mobile Ambients. In *Programming Languages and Systems (ESOP 2002)* (Lecture Notes in Computer Science, Vol. 2305). Springer, Berlin, Heidelberg, 295–313. https://doi.org/10.1007/3-540-45927-8_21

<a id="ref-chondamrongkul2019"></a>\[3\] Nacha Chondamrongkul, Jing Sun, and Ian Warren. 2019. PAT approach to Architecture Behavioural Verification. In *Proceedings of the 31st International Conference on Software Engineering and Knowledge Engineering* (SEKE 2019). https://doi.org/10.18293/SEKE2019-041

<a id="ref-gorrieri2015"></a>\[4\] Roberto Gorrieri and Cristian Versari. 2015. *Introduction to Concurrency Theory: Transition Systems and CCS*. Springer, Cham. https://doi.org/10.1007/978-3-319-21491-7

<a id="ref-moschese"></a>\[5\] Giovanni Moschese. [n. d.]. *Tesi di laurea* (Multi-CCS). Alma Mater Studiorum – Università di Bologna, AMS Laurea. https://amslaurea.unibo.it/id/eprint/3132/1/moschese_giovanni_tesi.pdf
