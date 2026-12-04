# The TBox: the structure of the data

[← the guide](README.md) · previous: [Requirements](requirements.md) · next: [Declarative](declarative.md)

**In short.** An optional section describes what your data is made of (a wall has a position and a length; an entity has exactly one identifier), written like a schema: `type Entity { id: Id [1..1] @key; }`. The tool checks that these descriptions are consistent and that the conclusions you expect from them hold.

## As a schema

The structure is written like a schema: types, their fields, how many values each field has,
and which fields are keys.

```
tbox bound 5 {
  type Entity { id: Id [1..1] @key; components: Component [1..*]; }
  type Player extends Entity;
  type Enemy extends Entity;
  disjoint type Player, Enemy;
  witness Player;                     // a question: show me a smallest example
  entails Player sub not Enemy;       // a question: does this follow?
}
```

| You write | It means | The axiom it stands for |
|---|---|---|
| `type T { f: C; }` | the values of `f` are `C`s | `T sub only f . C` |
| `f: C [1..1]` | exactly one value | `T sub exactly 1 f . C` |
| `f: C [3..*]` | at least three | `T sub atleast 3 f . C` |
| `f: C [0..2]` | at most two | `T sub atmost 2 f . C` |
| `f: C @unique` | no two `T`s share a value | `functional inverse f` |
| `f: C @key` | a `T` is identified by its key fields | `key T (f, …)` |
| `type T extends P` | every `T` is a `P` | `T sub P` |
| `disjoint type A, B` | nothing is both | `disjoint A, B` |

A field's type is a type name or a native type (`INTEGER`, `STRING`, …). Types may overlap unless
declared disjoint: without `disjoint type Entity, Id`, the smallest example may well be an
`Entity` that is its own `Id`. Names may be written with or without quotes.

## The axioms underneath

Declare and HML describe behaviour; they cannot say what the data is made of: which
constituents an entity has, multiplicities, ownership, keys. An optional `tbox bound N { … }`
section says this with description-logic axioms (a SROIQ-like fragment) over the concepts and
fields of the ontologies, and checks them by finite model finding.

```
tbox bound 6 {
  "Entity" sub exactly 1 "Id";                                          // Entity ⊑ (=1 hasId)
  "Component" sub exactly 1 "Id" and exactly 1 inverse "Components" . "Entity";
  functional inverse "Components";                                      // Func(hasComponent⁻)
  irreflexive "Children";
  disjointroles "Properties", "Children";
  disjoint "Entity", "Component", "Property";
  "Manages" then "Children" subrole "Manages";                          // manages ∘ hasChild ⊑ manages
  key "Entity" ("Id");
  "Position" sub "Component";
  entails "Door" sub some "Components" . "OnWall";                      // a question
  witness "Wall";                                                       // a question
}
```

(From [`examples/specs/ecs_shooter.orch`](../../examples/specs/ecs_shooter.orch) and
[`house_declarative.orch`](../../examples/specs/house_declarative.orch).)

## Axioms

* inclusion (`sub`) and equivalence (`equiv`) of concepts;
* `disjoint` concepts;
* `functional` and `irreflexive` roles, `disjointroles`;
* role inclusions and chains: `"Manages" then "Children" subrole "Manages"`;
* `key`.

Concepts are built from `top`, `bottom`, names, `not`, `and`, `or`, `some`, `only`, `atleast`,
`atmost`, `exactly`, datatypes and literal sets (`{"wall"}`); roles can be `inverse`. The
ontologies stay flat (no classes are added to them): their fields are the roles, and contribute
implicit axioms (a field of type T: `C sub only "f" . T`; a field that is not a `LIST`: at most
one value).

Two kinds of question: `entails C sub D` and `witness C`.

## How it reasons

A program's data is finite, so the question is whether some interpretation with at most N
individuals satisfies the axioms. Each question is encoded in propositional logic (one variable
per individual and atomic concept, per pair of individuals and role, per individual, value and
data role; Tseitin variables for subconcepts; sequential counters for number restrictions) and
solved with CaDiCaL [[1](#ref-biere2024)]. A model found proves the TBox finitely satisfiable; none up to the bound
is reported as just that. Witnesses are subset-minimal:

```
"ProjectileEntity": #0 Entity with Components #1…#5 (Sprite, Projectile, Faction, Velocity, Position), each with its own Id
```

The report gives consistency, the concept names with no model, the entailments and the
witnesses. **An inconsistent TBox, or an entailment that does not hold, blocks certification.**

## The ontology a TBox describes

A fully declarative specification declares no ontology. The IDE then shows the ontology its TBox
describes: its concepts, a field per role restriction, inverse roles on their fillers, `C ⊑ D`
as an "is a" arrow. With no records anywhere there is nothing else to infer an ontology from
(see [Inferred ontologies](ontologies.md#inferred-ontologies)).

## Use case: a house scene

[`examples/specs/house_scene.orch`](../../examples/specs/house_scene.orch): the entities of a
house are a flooring, a wall standing on it, a door in the wall and a flight of stairs; their
components (Position, Length, Floor, OnWall, Connects) are the variables of the location `Scene`.
The TBox says what each entity is made of:

```
"Wall" equiv "Entity" and some "Components" . "Floor" and some "Components" . "Position"
           and some "Components" . "Length" and some "Tag" . {"wall"};
"Door" equiv "Entity" and some "Components" . "OnWall" and some "Components" . "Position" and some "Tag" . {"door"};
entails "Door" sub some "Components" . "OnWall";
entails "Stairs" sub atleast 3 "Components";
```

## References

<a id="ref-biere2024"></a>\[1\] Armin Biere, Tobias Faller, Katalin Fazekas, Mathias Fleury, Nils Froleyks, and Florian Pollitt. 2024. CaDiCaL 2.0. In *Computer Aided Verification (CAV 2024)* (Lecture Notes in Computer Science, Vol. 14681). Springer, Cham, 133–152. https://doi.org/10.1007/978-3-031-65627-9_7
