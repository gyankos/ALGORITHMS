# Requirements: HML, pathways, Declare

[← the guide](README.md) · previous: [Ontologies](ontologies.md) · next: [The TBox](tbox.md)

**In short.** You state what must always, never, or eventually happen ("a payment is always authorised first", "no transfer above 500", "the agent never reaches the console"). Each requirement is checked on every possible run; when one fails, you get the run that breaks it.

Requirements are checked on the runs of the clients: the labelled transition system of the
deployed system, every interleaving included. They are written in Hennessy–Milner Logic with
recursion, extended with conditions on the data; pathways and Declare clauses are HML formulas
too. A failing requirement comes with a counterexample run.

## Properties

```
property no_deadlock : deadlockfree;
property alice_served : eventually <event "alice.done"> tt;
property solvent : always { Bank.balance in [0, inf) };
property capped : always [call Payments.send_payment] { Payments.send_payment.amount in [0, 500] };
```

Formulas are built from `tt`, `ff`, `<acts> φ` (some step in `acts` leads to φ), `<-> φ` (some
step), `[acts] φ` (every step in `acts` leads to φ), `and`, `or`, and three path modalities:

| Modality | Meaning | Fixpoint |
|---|---|---|
| `always φ` | φ in every state of every run | νX. φ ∧ [-]X |
| `possibly φ` | φ in some state of some run | μX. φ ∨ ⟨-⟩X |
| `eventually φ` | every run reaches φ | μX. φ ∨ (⟨-⟩tt ∧ [-]X) |

They nest: `always [call S.f] eventually <call T.g> tt`.

**Actions.** An action set is `-` (any) or a list of:

* `call S` or `call S.f`, `return S` or `return S.f`;
* `link A -> B`: a call from a caller (a service, a function, or a user) to a callee;
* `event "u.done"`: a client got its answer;
* `action "text"`: any step whose label contains the text (`action "abort:"`: an abort).

**Data conditions.** `{ c }` holds in a state when the condition holds in the configuration
that state stands for:

| In a condition | Reads |
|---|---|
| `Location.x` | a variable of a location |
| `Service.x` | a local of a service |
| `Service.f.p` | a parameter of a function (on a `[call S.f]` step: the value passed) |
| `Service.record.Field`, `Service.f.p.Field` | a field of a record |
| `user.result`, `user.p` | a client's answer and data |

A variable with no value yet makes the condition false. Every intermediate state is visible:
`always { Back.stock + Back.sold == 100 }` fails between two updates of one function, unless
they are in one `atomic` region (see [Verification](verification.md#atomic-blocks-are-transactions)).

## Pathways

Pathways state the connections an architecture must, or must not, have (after Chondamrongkul &
Sun [[3](#ref-chondamrongkul2023)]). Each is an HML formula checked like a property:

```
pathways {
  require Till -> Warehouse;           // eventually <link Till -> Warehouse> tt
  forbid Agent -> Admin;               // always [link Agent -> Admin] ff
  disable Legacy;                      // always [call Legacy] ff
  leadsto Social.post_review -> Learning.learn;   // always [call S] eventually <call T> tt
}
```

`forbid` and `disable` also **prune** connections before deployment: discovery does not choose a
pruned connection, and a direct call over one refuses the composition.

## Declare clauses

A Declare clause is an HML formula, so it can appear wherever a formula can. The 19 templates
of Table 1 of Bergami [[1](#ref-bergami2023)] are available, each activity with an optional data
condition:

> `Init`, `End`, `Existence`, `Absence`, `Exactly`, `Precedence`, `ChainPrecedence`,
> `Response`, `ChainResponse`, `RespExistence`, `CoExistence`, `Succession`,
> `ChainSuccession`, `AltResponse`, `AltPrecedence`, `Choice`, `ExclChoice`,
> `NotCoExistence`, `NotSuccession`

```
property checked_first : Precedence(call Allergies.check, call Pharmacy.dispense);
property orders_put : Response(call Shop.order, call Store.put
    where { Store.put.item.Qty == Shop.order.qty });
```

Each template is written in LTLf and translated into HML; a clause holds at a state when every
run from it satisfies it. It is checked through its graph: the clause's automaton over the
steps that actually occur, turned into mutually recursive HML equations (safety as ν, liveness
as μ). Data conditions may relate several events (`B.g.y == A.f.x + 1`): they are handled by
convex polyhedra, the Galois connection α (the smallest polyhedron containing a set of stores)
and γ (its points).

## Equations

Systems of mutually recursive equations are the modal μ-calculus written as equations; the
order is the priority of their fixpoints, the first outermost:

```
equations game {
  nu Kept = { World.enemy_hp in [0, 30] && World.entities in [2, 4] } and [-] Kept;
  mu Rendered = <call Render.render> tt or (<-> tt and [-] Rendered);
}
property health_kept : Kept;
```

## Traces from a formula

`generate NAME traces N length [a, b];` builds the graph of a property or an equation variable
(Declare → LTLf → HML → graph, with the data atomised at the constants it is compared with) and
generates N traces whose lengths lie in [a, b], with values consistent along each trace:

```
use_cases: Succession(call Projectiles.fire, call Entities.spawn) and Response(call Movement.move, ...)
  9 states (4 accepting, 0 pruned), 96 edges over 12 steps
  trace: τ⟨call:Projectiles.fire⟩ · τ⟨call:Entities.spawn⟩ · τ⟨call:Render.render⟩{Render.render.x=0}
```

## Poly-DECLARE: steps that happen together

`concurrency polyadic;` adds steps with several constituents, after Poly-DECLARE (Bergami et al.
[[2](#ref-bergami2026)]): two steps of different threads that are enabled together and commute also happen as
one step, labelled by both (`a ‖ b`). `together(a, b)` names such a step. A precedence is not
released by a target that happens together with its activation. The report lists the calls that
happen together, and the steps enabled together that do not commute and touch the same
variable.

## Use case: AI agents under guardrails

[`examples/guide/agent.orch`](../../examples/guide/agent.orch): an agent asks for its payment
tool by meaning, and the policies are requirements proven on every interleaving before anything
runs:

```
pathways {
  forbid Agent -> Admin;          // the agent can never reach the console (pruned before deployment)
}
property authorised_first : Precedence(call Auth.verify, call Payments.send_payment);
property capped : always [call Payments.send_payment] { Payments.send_payment.amount in [0, 500] };
property console_untouched : always { Ops.flags == 0 };
property can_pay : possibly <link Agent -> Payments> tt;
```

The tool is matched by alignment within `threshold 2`, and every request has a certified step
budget and fee. The example also shows what checking every value of the parameters buys:
`require Agent -> Payments` (every run pays) is refused, because for any client asking more than
500 the authorisation fails, although the data written (120) would pass:

```
error: for every value of the parameters: pathway require Agent -> Payments fails for some data
in the contracts -- for instance with client_large.arg1 = 1, client_large.arg2 = 501, …
```

## Use case: game engines (Entity-Component-System)

[`examples/specs/ecs_shooter.orch`](../../examples/specs/ecs_shooter.orch), after the Gemserk
Components Engine: entities are identifiers, components (Position, Health, Faction, …) are
variables of the `World` location, systems are services (Movement, Projectiles, Collision,
Damage, Render, an entity manager), driven by a game loop and an enemy AI running concurrently.

* The use cases are Declare clauses: *Fire Projectile* includes *Spawn Entity*,
  `Succession(call Projectiles.fire, call Entities.spawn)`; *Render Frame* shows the moved
  character, `Succession(call Movement.move, call Render.render where { Render.render.x == World.player_x })`.
* Where Declare is too strict, HML: *Resolve Hit* includes *Apply Damage* only for a hit,
  `always [call Damage.apply] { Collision.hit == 1 }`.
* **A check-then-act race is found**: `always [call Damage.apply] { World.shot_team == 1 }` fails,
  because the enemy's shot sets `shot_team := 2` between the Collision check and the damage. With
  `concurrency polyadic;` the counterexample is one step,
  `{World.shot_team:=2} ‖ τ⟨call:Damage.apply⟩`.
* Frame invariants hold across every interleaving: `always { World.enemy_hp in [0, 30] }`.

The structure of the entities is a [TBox](tbox.md); the same game is derived from its rules
alone in [Declarative](declarative.md).

## How formulas are solved

Each formula becomes a system of HML equations solved by the [hml library](../libraries/hml.md)
(`solve_equations`: strongly connected components depended-upon first, each by a simultaneous
fixpoint or nested iteration). On a finite LTS the solution always exists, so model checking is
decidable. The properties are also checked on the parametric runs, modulo divergence-preserving
branching bisimilarity (see [Verification](verification.md)).

## References

<a id="ref-bergami2023"></a>\[1\] Giacomo Bergami. 2023. Fast Synthetic Data-Aware Log Generation for Temporal Declarative Models. In *Proceedings of the 6th Joint Workshop on Graph Data Management Experiences & Systems (GRADES) and Network Data Analytics (NDA)* (GRADES-NDA '23). ACM, New York, NY, USA. https://doi.org/10.1145/3594778.3594881

<a id="ref-bergami2026"></a>\[2\] Giacomo Bergami, Emma Packer, Kirsty Scott, and Silvia Del Din. 2026. Towards Explainable Sequential Learning. *Computer Science and Information Systems* 23, 1 (2026).

<a id="ref-chondamrongkul2023"></a>\[3\] Nacha Chondamrongkul and Jing Sun. 2023. Software evolutionary architecture: Automated planning for functional changes. *Science of Computer Programming* 230 (2023), 102978. https://doi.org/10.1016/j.scico.2023.102978
