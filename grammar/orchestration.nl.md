# The orchestration language in natural language

The annotations of the GBNF grammar (`grammar/orchestration.gbnf`): under each heading
`` ## `rule` `` (a rule of that grammar), the first paragraph says what the rule is for, each
bullet is a way a user asks for it, with `{placeholders}` for what varies, and each `orch`
block is an example of the rule, which `tools/nl2orch/test_nl2orch.py` checks is derived
from it, with the request it answers in the `>` line above it. `tools/nl2orch/g4_to_gbnf.py`
writes them into the grammar as `# @doc:`, `# @nl:`, `# @ask:` and `# @example:` comments;
`tools/nl2orch/prepare_data.py` turns each request and its example into a training pair, and
the ways of asking into instructions for a model that writes more.

## `root`

A whole specification: the architecture's name, then its declarations (locations, services,
intents, properties, …), in any order.

- Describe a system called {name} with {what it does}
- Write the orchestration of {system}: {its parts}
- I need a microservice architecture for {domain} where {requirement}

> A shop whose orders service sells from a stock of 10 items, at most 5 at a time; the stock must never go negative, and a customer buys 2.

```orch
architecture Shop;
location Store { var stock : INTEGER = 10 in [0, 100] exact; }
service Orders at Store {
  function buy(qty : INTEGER) -> INTEGER requires qty in [1, 5] exact; {
    if (stock >= qty) { stock := stock - qty; }
    return stock;
  }
}
intent customer : Orders.buy(2);
property never_negative : never { Store.stock < 0 };
```

## `location`

A place where services run and data lives (a machine, a data centre, a game world), with its
variables.

- There is a {place} holding {variables}
- Put the data of {place} in a location {name}
- {place} keeps track of {quantity}, from {low} to {high}

> A bank holding the balances of Alice (100) and Bob (50), never negative.

```orch
location Bank {
  var alice : INTEGER = 100 in [0, inf) exact;
  var bob : INTEGER = 50 in [0, inf) exact;
}
```

> A branch office with no data of its own.

```orch
location Branch;
```

## `variable`

A variable of a location: its type, its initial value, the interval it must stay in (an
invariant, proven), and `exact` for exact numbers.

- {name} is an integer starting at {value} that never goes below {low}
- Keep {name} between {low} and {high}
- {name} is a number from {low} to {high}, initially {value}

> The stock is an integer from 0 to 100, starting at 10.

```orch
var stock : INTEGER = 10 in [0, 100] exact;
```

> The arm's heading is a number between -4 and 4, initially 0.

```orch
var heading : DOUBLE = 0 in [-4, 4];
```

## `service`

A microservice running at a location: its local variables and its functions.

- A service {name} at {location} that can {operation}
- {name} runs in {location} and offers {functions}
- Add a {name} service to {location}

> An audit service at the bank that counts the movements it is told about, of 1 to 200.

```orch
service Audit at Bank {
  function note(amount : INTEGER) -> INTEGER requires amount in [1, 200] exact; {
    audited := audited + 1;
    return audited;
  }
}
```

## `function`

A function of a service: its parameters, its result, its contract (`requires` on the
parameters, `ensures` on the result, `bounds` on the locals), and its body.

- {service} can {verb} given {parameters}, returning {result}
- A function {name} that takes {parameter} between {low} and {high}
- {name} must only accept {parameter} from {low} to {high}

> Transfer an amount of 1 to 200 from Alice to Bob in one transaction, only if Alice has enough, and return what was moved.

```orch
function transfer(amount : INTEGER) -> INTEGER
  requires amount in [1, 200] exact;
  ensures result in [0, inf);
{
  moved := 0;
  atomic {
    if (alice >= amount) { alice := alice - amount; bob := bob + amount; moved := amount; }
  }
  return moved;
}
```

> Hitting takes the team (1 or 2), records it as the team that shot, and returns it.

```orch
function hit(team : INTEGER) -> INTEGER requires team in [1, 2] exact; {
  shot_team := team;
  return shot_team;
}
```

## `statement`

One step of a function's body: an assignment, a call of another service, a test, a loop, a
transaction (`atomic`), a return.

- If {condition} then {action}
- Call {service}.{function} with {argument} and keep the answer in {variable}
- Do {actions} in one transaction, so nobody sees half of it
- Repeat {action} while {condition}

> If the enemy has more than 5 hit points, take the damage off them.

```orch
if (enemy_hp > 5) { enemy_hp := enemy_hp - amount; }
```

> Ask the collision service who was hit by team 1, and keep the answer.

```orch
team := call Collision.hit(1);
```

> Take the amount from Alice and give it to Bob in one transaction.

```orch
atomic { alice := alice - amount; bob := bob + amount; }
```

> Add up the numbers below n.

```orch
while (i < n) { total := total + i; i := i + 1; }
```

## `intent`

A user (a client) asking a service's function with some data, and waiting for the answer: the
use cases the verification runs.

- A {user} asks {service} to {function} with {values}
- The {user} calls {service}.{function}({values})
- Suppose a {user} wants to {action}

> A customer buys 2 items.

```orch
intent customer : Orders.buy(2);
```

> A player shoots with power 3.

```orch
intent player : Game.shoot(3);
```

## `property`

A requirement on every run of the intents, checked by model checking: in plain words
(`never`, `must_follow`, `must_precede`, `mutually_exclusive`, `must_happen`, `within_steps`), as a
Declare template, or in Hennessy-Milner logic.

- {action} must never happen when {condition}
- {condition} must never hold
- {first} must always come before {second}
- After {first}, {second} must eventually follow
- {goal} must happen within {n} steps
- The system must never get stuck

> The damage must never be applied when the shot did not come from team 1.

```orch
property friendly_fire : never call Damage.apply where { World.shot_team != 1 };
```

> The enemy's hit points must never be negative.

```orch
property hp_never_negative : never { World.enemy_hp < 0 };
```

> The collision must always be checked before any damage is applied.

```orch
property hit_first : must_precede(call Collision.hit, call Damage.apply);
```

> Every shot must get its answer.

```orch
property answered : must_follow(call Game.shoot, return Game.shoot);
```

> Within 60 steps the enemy must have lost some hit points.

```orch
property quick : within_steps(60, { World.enemy_hp < 20 });
```

> The system must never get stuck.

```orch
property live : deadlockfree;
```

## `pathways`

Which components may, must or must not talk to each other: required and forbidden links,
disabled components, and calls that must lead to others.

- {caller} must never call {callee} directly
- {caller} must reach {callee}
- Switch off {component}
- Every call of {first} must lead to a call of {second}

> Tellers must never note in the audit directly, customers must be able to buy, and every transfer must lead to an audit note.

```orch
pathways {
  forbid teller -> Audit.note;
  require customer -> Orders.buy;
  leadsto Accounts.transfer -> Audit.note;
}
```

## `ontology`

The concepts of a domain and their fields, which services can use and which are aligned
across services by meaning.

- The data of {domain} has {concept} with {fields}
- An ontology {name} with a concept {concept} whose fields are {fields}

> A shop's orders have an id, a quantity and a customer's name.

```orch
ontology "Shop" {
  concept "Order" { "id": INTEGER "quantity": INTEGER "customer": STRING }
}
```

## `tbox`

The structure of the data as a schema (types, fields with how many values, keys, disjoint
types), checked by finite model finding.

- Every {type} has exactly one {field}, which identifies it
- A {type} is a kind of {parent}
- Nothing is both a {a} and a {b}
- Is there a model with a {type}?

> Every entity has exactly one id, its key, and at least one component; players and enemies are entities, and nothing is both. Show me a model with a player.

```orch
tbox bound 5 {
  type Entity { id: Id [1..1] @key; components: Component [1..*]; }
  type Player extends Entity;
  type Enemy extends Entity;
  disjoint type Player, Enemy;
  witness Player;
}
```

## `tariff`

The fee of one certified step of computation: what a call costs, with its certified bound.

- Each step costs {fee}
- Charge {fee} per step of computation

> Each step of computation costs a thousandth.

```orch
tariff 0.001 per step;
```

## `type-decl`

A data type: a tagged union of constructors with fields, or a tuple.

- A {type} is either a {first} or a {second} with {fields}
- A {name} is a pair of {first} and {second}

> A shape is a circle with a radius or a rectangle with two sides.

```orch
type Shape = | Circle(DOUBLE) | Rect(DOUBLE, DOUBLE);
```

> A point is a pair of integers.

```orch
type Point = (INTEGER * INTEGER);
```

## `equations`

Mutually recursive formulas of the modal μ-calculus, as named equations (least fixpoints `mu`,
greatest `nu`), which properties can mention.

- Define {name} as {formula}, recursively

> Safe means the enemy's hit points are never negative, now and after any step.

```orch
equations game {
  nu Safe = { World.enemy_hp >= 0 } and [-] Safe;
}
```

## `arithmetic`

The numbers of `INTEGER` and `DOUBLE`: the machine's by default (64-bit integers, binary64, as
the generated C++ holds them; the tool proves nothing overflows), or the exact tower
(unbounded integers and rationals), when numbers must grow without bound.

- Use unbounded numbers
- Counters may grow for ever
- Compute exactly, with no overflow limit

> The simulation counts frames for ever: use exact, unbounded numbers.

```orch
arithmetic exact;
```
