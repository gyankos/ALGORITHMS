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
* **No undefined mathematics.** A partial function (`sqrt`, `atan2`, `/`, …) gives its value and
  whether it was defined — `x, ok := sqrt(y)` — and the program must test `ok`: where it is
  undefined, the value is a safe one, never NaN or ±inf. Contracts and invariants on intervals are
  proven by abstract interpretation.
* **The requirements hold.** Properties in Hennessy–Milner Logic with data, Declare clauses,
  pathways (connections required or forbidden), the structure of the data (a TBox) are checked on
  the runs, and also for every value of the clients' parameters: an orchestration that is wrong
  for some admissible input is refused before any input is given.
* **A certified cost.** Every function and every client's computation has a symbolic bound on its
  steps, its big-O, its worst case over the contract, and a fee; and a bound on the messages it
  sends between locations, which is also its distributed time in message delays.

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

### What the literature reports

* **AI agents.** Model-based safeguards make agents more reliable but cannot guarantee safety,
  while the stronger controls (information-flow control, temporal constraints) often need
  extensive human annotation [[7](#ref-doshi2026)]. Guardrails are usually application-specific rules, so
  multi-step, data-dependent policies are hard to specify, audit and reuse; monitored on recorded
  traces, temporal policies help only when the traces carry trustworthy history [[9](#ref-kekatos2026)].
  A specification states the policies once, as requirements on the orchestration around the
  agent, and checks them on every run before deployment. It verifies the orchestration, not the
  model's choices.
* **Game engines.** The semantics of archetype ECS is informal and implementation-dependent;
  changing an archetype while a system iterates over it can corrupt its tables, so changes are
  staged and applied at synchronisation points, and systems on the same tables cannot run in
  parallel [[12](#ref-tasnim2026)]. A formal model of ECS identifies the programs that are deterministic
  under any schedule, and real frameworks leave that concurrency unexploited [[11](#ref-redmond2025)]. A
  specification finds such conflicts as races, each with the schedule that shows it.
* **Robotics.** Chandler et al. report that coupling the SPIN model checker with a vehicle
  planner, in earlier work, took about 3 seconds to compile each model against about 20 ms to
  verify it, and replace it with a small model checker on board that runs in under 11 ms [[3](#ref-chandler2023)]. Here verification happens
  before deployment, so nothing is model-checked online; the deployed code carries a certified
  bound, counted in steps rather than seconds.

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
programs, in a C/Java-like syntax and based on their orchestration calculus [[10](#ref-montesi2007)]. Its variables are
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

Wells and Reed's Dialogue Game Description Language [[13](#ref-wells2012)]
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

Chondamrongkul, Sun and Warren's PAT approach [[5](#ref-chondamrongkul2019)] extends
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

*Software evolutionary architecture: automated planning for functional changes*
[[4](#ref-chondamrongkul2023)] generates evolution plans for refactoring an architectural design to support new functionalities:
formal modelling allows functional properties (in LTL) to be verified against the design, an AI
planner (PDDL4J) produces a sequence of refactoring steps, and the plan gives a safe path of interim
models. The authors also identify the planning strategy that minimises system interruptions.

ALGORItHMS uses the same criterion when it places activities in services: placements are tried with
the fewest declared services left dead, then the fewest activities sharing a service (see
[Placement](language/declarative.md#placement)). It then goes further than the structure: it
generates the functions' bodies and certifies them, so a placement is accepted only if its code is
proven. Its pathways (`require`, `forbid`, `leadsto`) follow that paper's requirements.

### Building Evolutionary Architectures

Ford, Parsons and Kua's book [[8](#ref-ford2017)]
organises architecture around incremental, guided change, protected by **fitness functions**, of
many kinds (atomic or holistic, triggered or continual, static or dynamic, automated or manual,
temporal, domain-specific).

A certified specification turns fitness functions into proofs: an invariant, a pathway, a Declare
clause, a TBox entailment, a contract, deadlock freedom and a cost ceiling are checked before
deployment, for every interleaving and every admissible input, and any one failing refuses the
change with a counterexample.

### Composition from intention and context (Daosabah, Guermah and Nassar)

*User's intention and context as pertinent factors for optimal web service composition*
[[6](#ref-daosabah2024)] recasts web service composition as an AI planning problem parameterised by the
user's context, toward a goal tied to a fixed intention; a planner based on a genetic algorithm
generates candidate composite services.

In ALGORItHMS an `intent` is a client: a request with its own data. Composition is decided before
deployment and proven: probes are resolved by aligning the caller's ontology with the services'
(within a cost threshold), and every interleaving of the clients is verified, for every value of
their parameters, with a certified cost and fee.

### CerCo

*Certified Complexity* (CerCo) [[1](#ref-amadio2014)] analyses a program's costs at the source level: a C
compiler verified in Matita outputs, with the object code, an instrumented copy of the source that
tracks the actual, non-asymptotic cost, from which the parametric execution time can be computed
and certified.

ALGORItHMS follows CerCo's labelling approach: the compiler of a specification knows how many steps
of the compiled system each construct takes, and lifts these costs back to the source, giving each
function and client a symbolic bound (see [Costs](language/costs.md)). For Christine functions it
adds tight Θ bounds by the cases of the Master theorem.

## The vision this realises

Bergami's *Towards automating microservices orchestration through data-driven evolutionary
architectures* [[2](#ref-bergami2024)]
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
| Distributed complexity, e.g. the number of messages (§4.2.1) | the same lifting counting the messages between locations: each client's messages and distributed time in message delays, checked on its runs ([Costs](language/costs.md#messages-and-distributed-time)) |
| A theorem prover with dependent types (proposed, §4.2.3) | Christine (CoC + CIC) in the services ([christine](libraries/christine.md)) |
| The data mesh (Fig. 1) | [`data_mesh.orch`](../examples/specs/data_mesh.orch), and the C++ example `data_mesh` |

### What is still missing

* **Runtime evolution** (§3.2): the deployment is static. A generated project places its
  locations by `cluster.ini`; nothing monitors load or data freshness to migrate them.
* **Ontologies that evolve at run time** (§3.1): probes and record mappings are resolved at
  deployment; a schema that changes needs a new deployment.
* **Data science pipelines and data integration middleware** (§4.1): the data lives in the
  locations' registers; there are no connectors to databases, streaming engines or model training.

## References

<a id="ref-amadio2014"></a>\[1\] Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1

<a id="ref-bergami2024"></a>\[2\] Giacomo Bergami. 2024. Towards automating microservices orchestration through data-driven evolutionary architectures. *Service Oriented Computing and Applications* 18 (2024), 1–12. https://doi.org/10.1007/s11761-024-00387-x

<a id="ref-chandler2023"></a>\[3\] Christopher Chandler, Alice Miller, Bernd Porr, and Giulia Lafratta. 2023. Model Checking for Closed-Loop Robot Reactive Planning. In *Proceedings of the Fifth International Workshop on Formal Methods for Autonomous Systems (FMAS 2023)* (Electronic Proceedings in Theoretical Computer Science, Vol. 395). 77–94. https://doi.org/10.4204/EPTCS.395.6

<a id="ref-chondamrongkul2023"></a>\[4\] Nacha Chondamrongkul and Jing Sun. 2023. Software evolutionary architecture: Automated planning for functional changes. *Science of Computer Programming* 230 (2023), 102978. https://doi.org/10.1016/j.scico.2023.102978

<a id="ref-chondamrongkul2019"></a>\[5\] Nacha Chondamrongkul, Jing Sun, and Ian Warren. 2019. PAT approach to Architecture Behavioural Verification. In *Proceedings of the 31st International Conference on Software Engineering and Knowledge Engineering* (SEKE 2019). https://doi.org/10.18293/SEKE2019-041

<a id="ref-daosabah2024"></a>\[6\] Abdelmajid Daosabah, Hatim Guermah, and Mahmoud Nassar. 2024. User's intention and context as pertinent factors for optimal web service composition. *Service Oriented Computing and Applications* 18, 1 (2024), 33–66. https://doi.org/10.1007/s11761-023-00380-w

<a id="ref-doshi2026"></a>\[7\] Aarya Doshi, Yining Hong, Congying Xu, Eunsuk Kang, Alexandros Kapravelos, and Christian Kästner. 2026. Towards Verifiably Safe Tool Use for LLM Agents. In *2026 IEEE/ACM 48th International Conference on Software Engineering: New Ideas and Emerging Results* (ICSE-NIER '26). ACM, New York, NY, USA. https://doi.org/10.1145/3786582.3786839

<a id="ref-ford2017"></a>\[8\] Neal Ford, Rebecca Parsons, and Patrick Kua. 2017. *Building Evolutionary Architectures: Support Constant Change*. O'Reilly Media, Sebastopol, CA. https://www.oreilly.com/library/view/building-evolutionary-architectures/9781491986356/

<a id="ref-kekatos2026"></a>\[9\] Nikolaos Kekatos, Stylianos Basagiannis, Marinelio Chintri, Alexios Lekidis, Tom Nianios, Ioannis Seitoglou, Anastasios Temperekidis, and Panagiotis Katsaros. 2026. Formal Runtime Verification for Tool-Using LLM Agents: An Offline Same-Benchmark Study on AgentDojo and STAC. In *8th Workshop on CPS&IoT Security and Privacy* (CPSIoTSec '26). ACM, New York, NY, USA. https://doi.org/10.1145/3847353.3847499

<a id="ref-montesi2007"></a>\[10\] Fabrizio Montesi, Claudio Guidi, Roberto Lucchi, and Gianluigi Zavattaro. 2007. JOLIE: a Java Orchestration Language Interpreter Engine. *Electronic Notes in Theoretical Computer Science* 181 (2007), 19–33. https://doi.org/10.1016/j.entcs.2007.01.051

<a id="ref-redmond2025"></a>\[11\] Patrick Redmond, Jonathan Castello, José Manuel Calderón Trilla, and Lindsey Kuper. 2025. Exploring the Theory and Practice of Concurrency in the Entity-Component-System Pattern. *Proceedings of the ACM on Programming Languages* 9, OOPSLA2, Article 272 (October 2025), 37 pages. https://doi.org/10.1145/3763050

<a id="ref-tasnim2026"></a>\[12\] Anisha Tasnim and Tian Zhao. 2026. The Essence of Entity Component System. In *Proceedings of the 41st ACM/SIGAPP Symposium on Applied Computing* (SAC '26). ACM, New York, NY, USA. https://doi.org/10.1145/3748522.3779910

<a id="ref-wells2012"></a>\[13\] Simon Wells and Chris A. Reed. 2012. A domain specific language for describing diverse systems of dialogue. *Journal of Applied Logic* 10, 4 (2012), 309–329. https://doi.org/10.1016/j.jal.2012.09.001
