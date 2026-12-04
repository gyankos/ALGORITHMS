# Architecture: locations, services, While, clients

[← the guide](README.md) · next: [Data](data.md)

**In short.** You describe your system as places that hold data (*locations*), services that run code at those places, and the clients that call them. The tool then explores every order in which the clients' requests could interleave, which is where concurrency bugs hide.

A specification describes one architecture: where the data lives (**locations**), the code that
reads and writes it (**services** with **functions** written in While), and who uses it
(**clients**, declared as **intents**). `orchestrate` deploys it as mobile ambients, verifies it
and, when it is correct, certifies the cost of every client's computation.

```
orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only] [--expand] [--deployed] [--caf DIR]
exit status: 0 certified, 1 not correct, 2 syntax or usage error
```

The reference syntax is the ANTLR 4 grammar [`grammar/Orchestration.g4`](../../grammar/Orchestration.g4).

## The header

```
architecture Ledger;

embedding bigram;              // the similarity used by the alignments (or: numberbatch "file" average)
tariff 0.001 per step;         // the fee of one certified step
threshold 2;                   // the highest alignment cost a probe accepts
synchronisation automatic;     // locks against races (the default); none: races refuse the deployment
concurrency polyadic;          // Poly-DECLARE: commuting steps also happen together (see Requirements)
```

## Locations and their variables

A location is an ambient: a place where data lives, and where services run. Its variables are
its data, each with a native type, an initial value and, optionally, an **invariant**: an
interval the variable must stay in, proven at every assignment (see [Data](data.md)).

```
location Bank {
  var balance : INTEGER = 100 in [0, inf) exact;   // exact: only exact numbers (no reals)
}
location Front;                                     // a location with no variables
```

The native types are those of the ontologies' barbara syntax: `INTEGER`, `DOUBLE`, `BOOLEAN`,
`STRING`, `DATE`, `YEAR`, `MONTH`, `DAY`, `WEEK`. A variable can also be of a
[data type](data.md#data-types-tagged-unions-and-tuples).

## Services and functions

A service lives at one location and offers functions. It may declare an ontology (its data
schema, see [Ontologies](ontologies.md)), locals (its private registers) and records (variables of a
concept of its ontology).

```
service Clerk at Bank {
  local paid : INTEGER;
  function withdraw(amount : INTEGER) -> INTEGER
    requires amount in [1, 1000] exact;      // the contract (see Data)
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
```

A function reads and writes its parameters, its service's locals and records, and the
variables of its service's location. Values cross locations only as arguments and results.
A service serves **one invocation at a time**; recursion between services is rejected (a
Christine function may recurse: see [Christine](christine.md)).

### The While language

| Statement | Meaning |
|---|---|
| `x := e;` | assignment (also to a record's field, `r.F := e;` or `r."Field name" := e;`) |
| `if (c) { … } else { … }` | conditional |
| `while (c) { … }` | loop (its cost is certified when it is a counter loop: see [Costs](costs.md)) |
| `atomic { … }` | a critical region: its accesses to the location's variables are one transaction |
| `x := call S.f(e, …);` | a direct call |
| `x := probe "name"(arg = e, …);` | a call-like request, resolved by ontology alignment at deployment |
| `x := M.f(e, …);` | a call of a Christine function or theorem (see [Christine](christine.md)) |
| `match e { T.C(x, y) => { … } _ => { … } }` | a case analysis on a data value (see [Data](data.md)) |
| `unreachable;` | a case that cannot happen (a trap) |
| `return e;` | the result |

Expressions are numbers, variables, `+ - * /`, the [safe mathematical functions](data.md#numbers-and-safe-mathematics)
(`sqrt`, `pow`, `log`, `atan2`, `min`, `max`, `abs`, …), constructions and projections of data
values. Conditions are comparisons (`< <= == != >= >`), `&&`, `||`, `!`, `e in I` (membership
in an interval) and `e is T.C` (a tag test).

## Clients: intents

An intent is a client: an ambient of its own, with its own data, that invokes one function
once and waits for its answer. All intents run together, and the verification considers every
interleaving of their runs.

```
intent alice : Teller.deposit(50);
intent bob : Clerk.withdraw(120);
```

The data written are an instance: clients are **parametric**, and the verification also covers
every value their contracts allow (see [Verification](verification.md)). A client's answer can
depend on the interleaving: in the ledger below, bob's withdrawal of 120 succeeds only if
alice's deposit came first, so bob answers `0 120`.

## Use case: a FinTech ledger

[`examples/guide/ledger.orch`](../../examples/guide/ledger.orch): two components of one
location (`Teller.deposit`, `Clerk.withdraw`) write the same balance.

* **The race is found.** Two processes of one location access the same variable, one of them
  writing: with `synchronisation none;` the deployment is refused, with the schedule that
  reaches the race:

  ```
  RACE -- race on Bank.balance: after the schedule
      1. client_alice: τ {read client_alice.arg1=50}
      …
  ```

* **Automatic locks.** With `synchronisation automatic;` (the default) every maximal call-free
  run that touches a racy variable becomes an atomic region. A region takes its locks in one
  Multi-CCS transaction, so lock order cannot deadlock.
* **The invariant** `balance in [0, inf)` is proven by the interval analysis (`max(… , 0)` says
  what the test `balance >= amount` guarantees, since intervals are not relational).
* **Every request is priced**: `tariff 0.001 per step` and the certified bound give each
  client's fee, and the highest fee any data in the contract could reach.

```
  alice (Teller.deposit) answers: 150
  bob (Clerk.withdraw) answers: 0 120
  …
  bob -> Clerk.withdraw
      cost: 16   O(1)
      fee: 0.016 (0.001 per step; at most 0.016 for any data in the contract)
```

### A transfer between accounts

[`examples/guide/transfer.orch`](../../examples/guide/transfer.orch) moves money between two
accounts in an explicit `atomic` block, so nobody ever sees half a transfer:

```
    atomic {                                    // one transaction: nobody sees half a transfer
      if (alice >= amount) {
        alice := max(alice - amount, 0);
        bob := bob + amount;
        moved := amount;
      }
    }
    if (moved > 0) { n := call Audit.note(amount); }
…
pathways {
  require Teller -> Accounts;                   // a payment reaches the accounts
  forbid Teller -> Audit;                       // a teller never writes the audit log itself
}
property money_kept : always { Bank.alice + Bank.bob == 150 };           // no half transfer, ever
property audited_after : Precedence(call Accounts.transfer, call Audit.note);
```

`money_kept` is checked in every state of every run: without the `atomic` block it would fail
between the two updates, and the counterexample would stop right there.

## Splitting a specification: `@inject`

`@inject "path";` is replaced by the content of the file, relative to the injecting file;
injected files can inject others. A cycle, or a file that cannot be read, is an error at the
directive. Errors in an injected file are reported at their own file, line and column.
`orchestrate SPEC --expand` prints the expanded text. An injected `.christine` file is a
Christine module. [`examples/specs/ecs_injected/`](../../examples/specs/ecs_injected/) is
`ecs_shooter.orch` split into seven files.

## How it is deployed

The specification compiles to the [ambient library](../libraries/ambient.md): locations are
ambients that own their variables; a service is one process `Srv_C` that serves its functions
one at a time; a call within a location is a local handshake, and a call to another location is
an RPC by a messenger ambient that carries the arguments and the caller's continuation. The
IDE's **LaTeX** tab shows the compiled system (see the [IDE walkthrough](../ide.md#latex)).
