# Why ALGORItHMS

[README](../README.md) · [The language guide](language/README.md) · [The IDE walkthrough](ide.md)

Teams usually build distributed systems by writing code, then testing it. Tests only show that
the system works on the inputs someone thought of. When services, devices or agents act
concurrently, the failures that matter are the ones nobody thought of: two updates of a balance
interleaving, a sensor sending a value that makes a formula undefined, a chain of calls that
waits on itself, a request whose cost nobody bounded.

ALGORItHMS takes a different route. An architecture, its data schemas and its requirements are
written in one specification; before anything runs, the specification is deployed onto a formal
model, **verified on every interleaving of its clients and for every value of their parameters**,
and **certified**: the cost of every computation is a proven bound. Code can be written, or
generated from the requirements. The certified result is then compiled to C++ actors.

## What it guarantees, and what it does not

**Guaranteed before deployment** (when a specification is certified; see
[Verification](language/verification.md)):

* **No data races, no deadlocks.** A race between two services of one location refuses the
  deployment, or (by default) becomes an atomic region locked in one transaction, so lock order
  cannot deadlock. Deadlocks are excluded by construction or by exploring the runs.
* **No undefined mathematics.** Every function is total: where it is undefined (`sqrt(-1)`,
  `atan2(0, 0)`, `x / 0`) it returns a safe value, never NaN or ±inf, and contracts and invariants
  on intervals are proven by abstract interpretation.
* **The requirements hold.** Properties in Hennessy–Milner Logic with data, Declare clauses,
  pathways (connections required or forbidden), the structure of the data (a TBox) are checked on
  the runs, and also for every value of the clients' parameters: an orchestration that is wrong
  for some admissible input is refused before any input is given.
* **A certified cost.** Every function and every client's computation has a symbolic bound on its
  steps, its big-O, its worst case over the contract, and a fee.

What each of these rests on, where a check is bounded or approximated, and what each part is
tested against: [How far you can trust it](language/verification.md#how-far-you-can-trust-it).

**Not guaranteed.** The guarantees are about the specification and the code generated from it;
the network, the hardware and the operating system are assumed to deliver messages and run steps.
Real-valued results are bounded by intervals, not decided exactly, in the parametric verification.
The bounds count steps of the compiled system, not seconds. And the deployment is static: no
runtime reconfiguration (see [What is still missing](#what-is-still-missing)).

## For practitioners

| Domain | The usual failure | What a specification gives | Example |
|---|---|---|---|
| FinTech | lost updates on a balance; ledger drift; unbounded fees | races locked in transactions; `balance in [0, inf)` proven; a fee per request, bounded over the contract | [`guide/ledger.orch`](../examples/guide/ledger.orch) |
| Robotics, IoT | NaN from a sensor edge case; a missed deadline | total mathematics; actuator limits proven; a control loop's step count as a formula in its cycles | [`guide/robot.orch`](../examples/guide/robot.orch) |
| Healthcare | incompatible schemas between departments; a protocol step skipped | records mapped by aligning the schemas; `Precedence(check, dispense)`; dose limits proven | [`guide/clinic.orch`](../examples/guide/clinic.orch) |
| AI agents | an agent calls a tool it should not, or in the wrong order, or without bound | tools found by meaning within a threshold; forbidden connections pruned; policies as requirements; a step budget | [`guide/agent.orch`](../examples/guide/agent.orch) |
| Data mesh | schema changes break downstream pipelines; uncontrolled access | each domain's schema an ontology, aligned; probes instead of hard-coded endpoints; `forbid` pathways | [`specs/data_mesh.orch`](../examples/specs/data_mesh.orch) |
| Game engines (ECS) | check-then-act bugs mid-frame between systems | the race found, with its schedule; frame invariants proven on every interleaving | [`specs/ecs_shooter.orch`](../examples/specs/ecs_shooter.orch) |

## Compared with the references

| | Role | Formal basis | Data | Verification and output |
|---|---|---|---|---|
| **ALGORItHMS** | verification, code generation, certification, C++ actors | mobile ambients, Multi-CCS, fresh-register automata, HML with recursion, Galois connections, CIC (Christine), a SROIQ-like TBox | the numeric tower with safe mathematics, interval contracts, polyhedra, records, tagged unions | proofs before deployment (races, deadlocks, contracts, HML, Declare, the TBox), certified costs; generates CAF projects |
| **JOLIE** (2006) | an interpreter of orchestration programs | the authors' orchestration calculus | typeless variables (integers and strings) | runs programs; no static verification described |
| **DGDL** (2012) | a language to describe dialogue games | an EBNF grammar | commitment stores (sets, queues, stacks) | syntactic correctness of a game description |
| **Wright#** (2019) | an ADL of components and connectors, checked in PAT | CSP# | role parameters standing for data signatures | model checking: deadlock freedom, LTL properties |
| **Evolution planning** (SCP 2023) | plans of refactoring steps for functional changes | formal models of the architecture; AI planning (PDDL) | structural | functional properties verified along the plan |
| **Building Evolutionary Architectures** (2017) | an engineering method | fitness functions | — | fitness functions of many kinds (atomic or holistic, triggered or continual, …) |
| **Daosabah et al.** (SOCA 2024) | web service composition from intention and context | AI planning, a genetic algorithm | the user's context | candidate composite services toward a fixed intention |
| **CerCo** (FOPARA 2013) | certified complexity of C programs | a compiler verified in Matita | — | source-level, non-asymptotic, certified costs |

### JOLIE

Montesi, Guidi, Lucchi and Zavattaro presented JOLIE as an interpreter and engine for orchestration
programs, in a C/Java-like syntax and based on their orchestration calculus
([CoOrg 2006](https://www.cs.unibo.it/cguidi/Publications/Coorg06.pdf)). Its variables are
typeless; locations bind identifiers to hosts and ports, and a location held in a variable gives
mobility; parallel processes synchronise through `linkIn` and `linkOut`; `sleep` avoids waiting
forever on a reply that will not come. The paper presents the interpreter as a way to check
experimentally that the calculus-based design holds when programs run; it does not describe static
verification.

ALGORItHMS works before the program runs: the same kind of orchestration (calls across locations,
parallel clients) is deployed onto mobile ambients and verified on every interleaving; data has
types, contracts and invariants; synchronisation is inferred from the races found, not written by
hand; mobility is the messenger ambients of the RPCs.

### DGDL

Wells and Reed's Dialogue Game Description Language
([Journal of Applied Logic, 2012](https://www.simonwells.org/assets/papers/wells_2012_a.domain.specific.language.for.describing.diverse.systems.of.dialogue.pdf))
describes dialogue games (turns, roles, players, commitment stores, moves with conditions and
effects, rules, and systems of games with shifts between them), and is underpinned by an EBNF
grammar that determines whether a game description is syntactically correct. The semantics of
conditions and effects are left to implementations, with external conditions and effects calling
into other run-times.

The analogy is the rules: DGDL states which moves are legitimate when; ALGORItHMS states which
steps must or must not happen, with Declare clauses and HML with data. The difference is what is
done with them: the requirements are checked on every run of the system, and code can be generated
that meets them.

### Wright#

Chondamrongkul, Sun and Warren's PAT approach
([SEKE 2019](https://ksiresearchorg.ipage.com/seke/seke19paper/seke19paper_41.pdf)) extends
Wright#, an architecture description language of components and connectors supported by the PAT
model checker, to describe the behaviour of components and connectors and check it: deadlock
freedom and LTL assertions, with event labels that trace a counterexample back to the design
entities. In its case study, the numbers passed to role processes stand for the signature of the
data passing between component and connector. The paper names, as future work, integrating
ontology reasoning to fulfil the semantics of the architecture design.

ALGORItHMS takes the component model of Wright# (its `architecture` of locations and components;
see the [ambient library](libraries/ambient.md)) and adds what the data needs: values from an exact
numeric tower, interval contracts, records, ontologies aligned between services, and a TBox, the
ontology reasoning that paper left for later. Properties are HML with recursion rather than LTL,
and certification adds a cost bound to correctness.

### Evolution planning (Chondamrongkul and Sun, SCP 2023)

[Software evolutionary architecture: automated planning for functional changes](https://www.sciencedirect.com/science/article/abs/pii/S0167642323000606)
generates evolution plans for refactoring an architectural design to support new functionalities:
formal modelling allows functional properties (in LTL) to be verified against the design, an AI
planner (PDDL4J) produces a sequence of refactoring steps, and the plan gives a safe path of interim
models. The authors also identify the planning strategy that minimises system interruptions.

ALGORItHMS uses the same criterion when it places activities in services: placements are tried with
the fewest declared services left dead, then the fewest activities sharing a service (see
[Placement](language/declarative.md#placement)). It then goes further than the structure: it
generates the functions' bodies and certifies them, so a placement is accepted only if its code is
proven. Its pathways (`require`, `forbid`, `leadsto`) follow that paper's requirements.

### Building Evolutionary Architectures

Ford, Parsons and Kua's book ([O'Reilly, 2017](https://www.oreilly.com/library/view/building-evolutionary-architectures/9781491986356/))
organises architecture around incremental, guided change, protected by **fitness functions**, of
many kinds (atomic or holistic, triggered or continual, static or dynamic, automated or manual,
temporal, domain-specific).

A certified specification turns fitness functions into proofs: an invariant, a pathway, a Declare
clause, a TBox entailment, a contract, deadlock freedom and a cost ceiling are checked before
deployment, for every interleaving and every admissible input, and any one failing refuses the
change with a counterexample.

### Composition from intention and context (Daosabah, Guermah and Nassar)

[User's intention and context as pertinent factors for optimal web service composition](https://link.springer.com/article/10.1007/s11761-023-00380-w)
(SOCA 18, 2024) recasts web service composition as an AI planning problem parameterised by the
user's context, toward a goal tied to a fixed intention; a planner based on a genetic algorithm
generates candidate composite services.

In ALGORItHMS an `intent` is a client: a request with its own data. Composition is decided before
deployment and proven: probes are resolved by aligning the caller's ontology with the services'
(within a cost threshold), and every interleaving of the clients is verified, for every value of
their parameters, with a certified cost and fee.

### CerCo

[Certified Complexity (CerCo)](https://link.springer.com/chapter/10.1007/978-3-319-12466-7_1)
(Amadio et al., FOPARA 2013, LNCS 8552) analyses a program's costs at the source level: a C
compiler verified in Matita outputs, with the object code, an instrumented copy of the source that
tracks the actual, non-asymptotic cost, from which the parametric execution time can be computed
and certified.

ALGORItHMS follows CerCo's labelling approach: the compiler of a specification knows how many steps
of the compiled system each construct takes, and lifts these costs back to the source, giving each
function and client a symbolic bound (see [Costs](language/costs.md)). For Christine functions it
adds tight Θ bounds by the cases of the Master theorem.

## The vision this realises

Bergami's [Towards automating microservices orchestration through data-driven evolutionary
architectures](https://link.springer.com/article/10.1007/s11761-024-00387-x) (SOCA 18, 2024)
outlines the literature on evolutionary architectures and their links with microservice
orchestration and data integration, and proposes research directions. Its Fig. 1 is a data mesh:
users with different roles (a CEO, a purchaser, a data scientist) reach the data through a shared
API layer, behind which a middleware mediates access to stores suited to each kind of data.

ALGORItHMS implements most of the formal and design-time part of that programme:

| In the paper | In ALGORItHMS |
|---|---|
| Multi-CCS (background, §2.1): atomic operations | strong prefixes for the locks' transactions ([ambient](libraries/ambient.md)) |
| Fresh-register automata (background, §2.1): no blow-up of the LTS over infinite data | registers interpreted FRA-style; the [parametric automata](language/verification.md#parametric-automata) ([fra](libraries/fra.md)) |
| Finite-control mobile ambients, bounding the active ones for decidable computations (proposed, §4.2.2) | finite-control ambients with Multi-CCS, a syntactic discipline that bounds them |
| Ontology-aware ADLs, unsupervised alignment (proposed, §2.3, §4.1.2) | services with ontologies aligned by minimum-cost maximum flow; probes; records across schemas; inferred ontologies ([onto](libraries/onto.md)) |
| LTLf (background, §3.3.2) | Declare clauses in LTLf, translated into HML |
| Total languages (proposed, §4.2.1) | counter loops with certified bounds; Christine's totality checks (positivity, guardedness) |
| Certified computational complexity (§4.2.1) | CerCo's labelling approach lifted to the specification; tight Θ for Christine |
| A theorem prover with dependent types (proposed, §4.2.3) | Christine (CoC + CIC) in the services ([christine](libraries/christine.md)) |
| The data mesh (Fig. 1) | [`data_mesh.orch`](../examples/specs/data_mesh.orch), and the C++ example `data_mesh` |

### What is still missing

* **Runtime evolution** (§3.2): the deployment is static. A generated project places its
  locations by `cluster.ini`; nothing monitors load or data freshness to migrate them.
* **Distributed complexity** (§4.2.1 proposes certified estimates such as the number of
  messages): the certified costs count the steps of the compiled system, not the messages exchanged
  between nodes.
* **Ontologies that evolve at run time** (§3.1): probes and record mappings are resolved at
  deployment; a schema that changes needs a new deployment.
* **Data science pipelines and data integration middleware** (§4.1): the data lives in the
  locations' registers; there are no connectors to databases, streaming engines or model training.

## References

* F. Montesi, C. Guidi, R. Lucchi, G. Zavattaro. *JOLIE: a Java Orchestration Language Interpreter Engine.* CoOrg 2006, ENTCS. [PDF](https://www.cs.unibo.it/cguidi/Publications/Coorg06.pdf)
* S. Wells, C. A. Reed. *A domain specific language for describing diverse systems of dialogue.* Journal of Applied Logic 10 (2012) 309–329. [PDF](https://www.simonwells.org/assets/papers/wells_2012_a.domain.specific.language.for.describing.diverse.systems.of.dialogue.pdf)
* N. Chondamrongkul, J. Sun, I. Warren. *PAT approach to Architecture Behavioural Verification.* SEKE 2019. [PDF](https://ksiresearchorg.ipage.com/seke/seke19paper/seke19paper_41.pdf)
* N. Chondamrongkul, J. Sun. *Software evolutionary architecture: Automated planning for functional changes.* Science of Computer Programming 230 (2023) 102978. [Link](https://www.sciencedirect.com/science/article/abs/pii/S0167642323000606)
* N. Ford, R. Parsons, P. Kua. *Building Evolutionary Architectures.* O'Reilly, 2017. [Link](https://www.oreilly.com/library/view/building-evolutionary-architectures/9781491986356/)
* A. Daosabah, H. Guermah, M. Nassar. *User's intention and context as pertinent factors for optimal web service composition.* SOCA 18 (2024) 33–66. [Link](https://link.springer.com/article/10.1007/s11761-023-00380-w)
* R. M. Amadio et al. *Certified Complexity (CerCo).* FOPARA 2013, LNCS 8552, Springer 2014. [Link](https://link.springer.com/chapter/10.1007/978-3-319-12466-7_1)
* G. Bergami. *Towards automating microservices orchestration through data-driven evolutionary architectures.* SOCA 18 (2024) 1–12. [Link](https://link.springer.com/article/10.1007/s11761-024-00387-x)
