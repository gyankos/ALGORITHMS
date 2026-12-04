# The orchestration language: a guide

One file describes a whole microservice architecture: where the data lives, the code that
changes it, who uses it, the schemas each service speaks, and the requirements it must meet.
`orchestrate` deploys it, verifies it on every interleaving of its clients and for every value
of their parameters, certifies the cost of every computation, and generates a C++ project from
it. Code can be written, or generated from the requirements.

[The libraries](../libraries/README.md) · [The IDE walkthrough](../ide.md) · [Why ALGORItHMS](../why.md) · [Glossary](../glossary.md) · the grammar: [`grammar/Orchestration.g4`](../../grammar/Orchestration.g4)

## A first specification

```
architecture Ledger;

embedding bigram;
tariff 0.001 per step;
synchronisation automatic;

location Bank {
  var balance : INTEGER = 100 in [0, inf) exact;
}

service Teller at Bank {
  function deposit(amount : INTEGER) -> INTEGER
    requires amount in [1, 1000] exact;
  {
    balance := balance + amount;
    return balance;
  }
}

service Clerk at Bank {
  local paid : INTEGER;
  function withdraw(amount : INTEGER) -> INTEGER
    requires amount in [1, 1000] exact;
    ensures result in [0, 1000];
  {
    if (balance >= amount) {
      balance := max(balance - amount, 0);
      paid := amount;
    } else {
      paid := 0;
    }
    return paid;
  }
}

intent alice : Teller.deposit(50);
intent bob : Clerk.withdraw(120);

property solvent : always { Bank.balance in [0, inf) };
property served : eventually <event "bob.done"> tt;
```

```
$ orchestrate examples/guide/ledger.orch
== verification
  composed: yes
  contracts: all proven
  deadlock-free: yes
  runs of the intents: 136 states, 153 transitions
  for every value of the clients' parameters (parametric runs): 340 states, 385 transitions, 2 modulo branching bisimilarity: verified
  …
  alice (Teller.deposit) answers: 150
  bob (Clerk.withdraw) answers: 0 120

== the users' computations
  alice -> Teller.deposit
      cost: 16   O(1)
      fee: 0.016 (0.001 per step; at most 0.016 for any data in the contract)
```

The two tellers write the same balance, so their read-modify-write steps were locked
automatically; bob's answer depends on whether alice's deposit came first.

## The chapters

Each chapter is one fragment of the language; together they are the whole of it. Each opens with
what it gives you in plain words, then the details; technical terms are in the
[glossary](../glossary.md), and what each guarantee rests on is in
[How far you can trust it](verification.md#how-far-you-can-trust-it).

| Chapter | The fragment |
|---|---|
| [Architecture](architecture.md) | `architecture`, settings, `location`, `service`, `function`, the While statements, `intent`, `@inject` |
| [Data](data.md) | numbers and safe mathematics, contracts and invariants (`requires`, `ensures`, `bounds`, `in`), data types (`type`, `match`, `is`, tuples, `unreachable`) |
| [Ontologies](ontologies.md) | `ontology`, `record`, concept parameters, alignment, `probe`, `threshold`, inferred ontologies, Christine records |
| [Requirements](requirements.md) | `property` (HML with data), `pathways`, Declare clauses, `equations`, `generate`, `concurrency polyadic` |
| [The TBox](tbox.md) | `tbox bound N { … }`: the structure of the data, by finite model finding |
| [Declarative](declarative.md) | code generated from the requirements, activities placed in services; the R / D / S forms |
| [Christine](christine.md) | `christine { Module … }`: certified functions and theorems in the services; the prover in the IDE |
| [Costs](costs.md) | CerCo bounds, `tariff`, the users' computations |
| [Verification](verification.md) | what "certified" means: races, deadlocks, parametric verification, partial-order reduction, dead code |

## Use cases

Every example of the guide is certified by `orchestrate` (the ctest `guide_examples` and
`spec_tests` check them).

| Domain | Example | What it shows | Chapter |
|---|---|---|---|
| FinTech | [`guide/ledger.orch`](../../examples/guide/ledger.orch), [`guide/transfer.orch`](../../examples/guide/transfer.orch) | a race found and locked; a balance invariant; a transfer as one transaction, audited after; per-request fees | [Architecture](architecture.md#use-case-a-fintech-ledger) |
| Robotics, IoT | [`guide/robot.orch`](../../examples/guide/robot.orch) | NaN-free control laws; actuator limits proven; a loop's certified step count | [Data](data.md#use-case-robotics) |
| Healthcare | [`guide/clinic.orch`](../../examples/guide/clinic.orch) | a record mapped across two departments' schemas; a clinical protocol; a dose limit | [Ontologies](ontologies.md#use-case-healthcare) |
| AI agents | [`guide/agent.orch`](../../examples/guide/agent.orch) | a tool found by meaning; guardrails as requirements; a forbidden console | [Requirements](requirements.md#use-case-ai-agents-under-guardrails) |
| Data mesh | [`specs/data_mesh.orch`](../../examples/specs/data_mesh.orch) | Fig. 1 of Bergami (SOCA 2024): five data domains behind a middleware | [Ontologies](ontologies.md#use-case-the-data-mesh) |
| Game engines (ECS) | [`specs/ecs_shooter.orch`](../../examples/specs/ecs_shooter.orch), [`house_scene.orch`](../../examples/specs/house_scene.orch) | a check-then-act race found; entities in a TBox; the same game derived from its rules | [Requirements](requirements.md#use-case-game-engines-entity-component-system), [Declarative](declarative.md) |
| Orders, declarative | [`specs/orders_declarative.orch`](../../examples/specs/orders_declarative.orch) | code and records generated from the rules | [Declarative](declarative.md#records-in-the-rules) |
| Proofs | [`specs/christine.orch`](../../examples/specs/christine.orch), [`christine_lists.orch`](../../examples/specs/christine_lists.orch), [`christine_records.orch`](../../examples/specs/christine_records.orch) | certified functions, inductive types, records as ontologies | [Christine](christine.md) |

The other examples in [`examples/specs`](../../examples/specs): `shop.orch` (a loop over a probe),
`records.orch` (a record across ontologies), `data_types.orch` (tagged unions and tuples), the
ECS and house controls in their three forms, `ecs_generated.orch`, `ecs_injected/` and
`christine_injected/` (`@inject`).
