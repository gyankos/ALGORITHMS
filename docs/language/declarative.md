# Declarative specifications: code from the rules

[← the guide](README.md) · previous: [The TBox](tbox.md) · next: [Christine](christine.md)

**In short.** You can skip writing code: state the rules (who calls whom, what each call must change), and the tool writes the services' code, then verifies it like any other. You can also name tasks ("place an order") and let the tool decide which existing service should do each one.

A specification need not contain code. From its requirements (Declare clauses, HML with data
conditions, the TBox) the code is **generated**; from activities named in the requirements,
the services that should run them are **chosen**. The result is deployed and verified like
hand-written code, so a generated specification is certified or refused exactly as a written
one would be.

Three forms of the same architecture are used throughout, for the examples and the tests:

| | Form | What is written |
|---|---|---|
| **R** | written | locations, services, While code, requirements |
| **D** | declarative | requirements only (and the TBox): no ontology, location, service or code |
| **S** | placed | ontologies and the services' names, the requirements over *activities* |

Between the two extremes, any mix works: a function declared without a body
(`function f(…) -> T requires …;`) has a fixed API and a generated body, and the services it
calls can be generated whole.

## Generation

A function declared without a body, or a function the requirements call (or a client uses) that
is not declared at all, gets a generated While body. How each part is chosen:

* **Who calls whom.** An explicit link (`<link A.f -> B.g>`) decides first; otherwise an
  inclusion (`Response`, `Succession`, … from `call A.f` to `call B.g`), the includer closest to
  the clients winning.
* **The order of the calls.** A topological sort of the `Precedence`-family clauses.
* **The arguments.** From the polyhedron of the call's conditions (the `where` of an inclusion's
  target, and `always [call B.g] {…}`): an equality, else a constant point, else a bound, else
  a variable of the same name. If none exists, the parameter becomes an input of an open API; a
  fixed API stops the generation.
* **The guard.** The rest of the polyhedron becomes the guard of a conditional call. A guard on
  `old(x)` (x when the caller was called) is captured atomically at the start, so it is not racy;
  a guard on the location's current state is tested atomically into a flag first.
* **The effect.** The conditions on the return (`always [return S.f] {…}`) become one atomic
  read-modify-write: `old(x)` of a written variable captured inside the update, equalities as
  assignments clamped into the variables' invariants, the result in a local.
* **Preconditions.** A parameter of an open API passed on unchanged inherits the callee's
  `requires`. A generated function whose every call is constrained, `always [call S.f]
  { S.f.p in I }`, gets `requires p in I`: the analyses assume it of every client (a property alone
  is checked on the runs of the intents, not assumed of any client). With machine data this
  matters: without it, `units + item.Qty` may overflow for some client, and is reported so.

Each choice is recorded as a decision, and each impossibility as a failure (no caller, a cyclic
order, contradictory data, a guard that is not visible, a fixed API without an argument, an
unknown function). A failure stops the deployment. `orchestrate` prints the decisions and the
generated code; `--deployed` prints the whole generated specification, which parses, deploys and
certifies as it is.

**How a condition on a call or a return is read.** In one function's scope: on a return, the
function's own; on a call, its caller's. `old(X)` is the ghost that function keeps, `T.h.result`
the local where it keeps its own call's result, and a location variable on a return the snapshot
of its atomic effect. So a condition is checked against what the function itself saw and did, not
against what a concurrent step did since.

### Locations from the rules

A target `X.v` where `X` is neither a service nor a client is a variable of the location `X`,
created if needed: its initial value comes from a property that is a data condition
(`{ X.v == k && … }`), its invariant from `always { X.v in [a, b] && … }`. Both are verified too.

### Records in the rules

A rule that mentions a field of a parameter, `S.f.p.F`, makes `p` a record parameter of `S.f`
(its concept: `p` capitalised). A caller fills a record field by field from its
`where`-equalities (or passes its own record of that name on) and passes it; the generated body
reads `p.F`. The services' ontologies are then [inferred](ontologies.md#inferred-ontologies) from
these fields and aligned like any.

[`examples/specs/orders_declarative.orch`](../../examples/specs/orders_declarative.orch):

```
location Front;
service Shop at Front {
  function order(qty : INTEGER, price : INTEGER) -> INTEGER
    requires qty in [0, 10] exact;
    requires price in [0, 100] exact;
  ;                                                      // the API only
}
property initially : { Stock.units == 0 && Stock.value == 0 };
property invariants : always { Stock.units in [0, 100] && Stock.value in [0, 10000] };
intent buyer : Shop.order(3, 40);
property order_puts : Response(call Shop.order, call Store.put
    where { Store.put.item.Qty == Shop.order.qty && Store.put.item.Price == Shop.order.price });
property put_keeps : always [return Store.put]
    { Stock.units == old(Stock.units) + Store.put.item.Qty && Stock.value == old(Stock.value) + Store.put.item.Price
      && Store.put.result == Stock.units };
property order_result : always [return Shop.order] { Shop.order.result == Store.put.result };
```

The generated code:

```
service Shop at Front ontology "Shop" {
  record order_item1 : "Item";
  function order(qty : INTEGER, price : INTEGER) -> INTEGER
  {
    order_item1.Qty := qty;
    order_item1.Price := price;
    order_r2 := call Store.put(order_item1);
    …
service Store at Stock ontology "Store" {
  function put(item : concept "Item") -> INTEGER
  {
    atomic {
      put_old_Stock_units := units;
      put_old_Stock_value := value;
      units := max(min((put_old_Stock_units + item.Qty), 100), 0);
      value := max(min((put_old_Stock_value + item.Price), 10000), 0);
      …
```

`Stock` and `Store` are created from the rules, and both ontologies are inferred (`Item` with
`Qty` and `Price`). The order's contract is declared because nothing in the rules bounds it: without
it, a negative quantity would be clamped and `put_keeps` refused for every value of the
parameters.

## Placement

The rules may name **activities** instead of functions: `call fire_projectile`,
`fire_projectile.team`, `link resolve_hit -> apply_damage`, `intent player : tick_game(1)`. An
unqualified endpoint that is not a declared service is an activity. The placement chooses a
service for each; the activity becomes the function `S.<verb>` (the first word of its name: use
cases are named verb_object), the rules are rewritten, and the generator builds the code.

Each activity is a concept of a hub ontology, its fields the data its steps carry in the rules.
A candidate service is scored by the mean of two costs: the bigram alignment of the activity's
words with the service's name, and the alignment of the activity's concept with the service's
ontology. Then:

1. **Logic first.** An activity whose return conditions mention a location's variables can only
   be placed in a service at that location.
2. **The threshold.** An activity with no candidate within `threshold` (default 1) stops the
   placement.
3. **The order, after Chondamrongkul & Sun [[1](#ref-chondamrongkul2023)].** Placements are tried with the fewest declared
   services left dead, then the fewest activities sharing a service, then the lowest cost. The
   first whose generated code is certified is chosen.

## Controls: R, D and S agree

`tests/test_spec.cpp` compares the hand-written form (R) with the two derived ones:

**The ECS shooter** ([`ecs_shooter.orch`](../../examples/specs/ecs_shooter.orch) R,
[`ecs_declarative.orch`](../../examples/specs/ecs_declarative.orch) D,
[`ecs_placed.orch`](../../examples/specs/ecs_placed.orch) S):

| | functions in R's services | call graph (Jaccard) | APIs | answers | TBox | steps |
|---|---|---|---|---|---|---|
| D | 8/8 | 1.00 | 8/8 | R's | consistent, entailments hold | ×1.01 |
| S | 8/8 | 1.00 | 8/8 | R's | consistent, entailments hold | ×1.01 |

**The house scene** ([`house_scene.orch`](../../examples/specs/house_scene.orch) R,
[`house_declarative.orch`](../../examples/specs/house_declarative.orch) D,
[`house_placed.orch`](../../examples/specs/house_placed.orch) S): a designer and a builder
change a wall, a door and stairs through a layout service that checks every change first.

| | functions in R's services | call graph (Jaccard) | APIs | answers | TBox | steps |
|---|---|---|---|---|---|---|
| D | 11/11 | 1.00 | 11/11 | R's | consistent, entailments hold | ×1.06 |
| S | 11/11 | 1.00 | 11/11 | R's | consistent, entailments hold | ×1.06 |

The extra steps (the certified steps of the generated code over the written one's) come from the
generated code's ghosts and snapshots; inside an atomic region they are part of one transaction. D also reconstructs R's
locations: the same variables, initial values and invariants. Two observations:

* **Names carry the alignment.** In the shooter's S, `resolve_hit` does not align with
  `Collision` by name; it is placed there by minimal refactoring, since otherwise `Collision`
  would be dead.
* **Certification does not check the architecture.** With opaque activity names only 3 of the 8
  activities land in R's services, yet the code is still certified: the generated code meets the
  rules wherever it is placed. Only the pathways constrain the architecture.

## References

<a id="ref-chondamrongkul2023"></a>\[1\] Nacha Chondamrongkul and Jing Sun. 2023. Software evolutionary architecture: Automated planning for functional changes. *Science of Computer Programming* 230 (2023), 102978. https://doi.org/10.1016/j.scico.2023.102978
