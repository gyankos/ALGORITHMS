# Ontologies: records, alignment, probes

[← the guide](README.md) · previous: [Data](data.md) · next: [Requirements](requirements.md)

**In short.** Each service can describe its data with a schema (an *ontology*). When two services name the same thing differently (`Dose` and `Dose Mg`), the tool matches the schemas and translates records between them, so you write no adapter code. A service can also ask for a function by what it does (`probe "send payment"`) instead of by name.

Each service may describe its data with an **ontology**: concepts with typed fields. Services
that name the same things differently are then connected by **aligning** their ontologies,
before deployment: records are mapped field by field, and a service can ask for a function by
meaning (a **probe**) instead of by name.

## Ontologies

```
ontology "Ward" { concept "Prescription" { "Patient": INTEGER "Drug": INTEGER "Dose": INTEGER } }
ontology "Pharmacy" { concept "Dispensation" { "Patient Id": INTEGER "Drug Code": INTEGER "Dose Mg": INTEGER } }
```

This is the barbara syntax of
simple-ontology-alignment [[2](#ref-bergami2024soa)]. A field
is a native type, a reference to another concept (`CONCEPT "Address"`), a list of either
(`LIST INTEGER`, `LIST CONCEPT "Item"`), or a [data type](data.md#data-types-tagged-unions-and-tuples).
A service declares the ontology of its data: `service Nurse at WardA ontology "Ward" { … }`.

## Records

A **record** is a variable of a concept, with one register per native field; a **concept
parameter** receives one:

```
service Nurse at WardA ontology "Ward" {
  record rx : "Prescription";
  …
    rx.Patient := patient;           // a field; "quoted" when the name has spaces
    given := call Pharmacy.dispense(rx);
}
service Pharmacy at Dispensary ontology "Pharmacy" {
  function dispense(d : concept "Dispensation") -> INTEGER {
    … d."Dose Mg" …
  }
}
```

When a record goes to a concept parameter of another ontology, its fields are mapped by the
alignment of the two ontologies (the *element correspondence*): `Patient → Patient Id`,
`Drug → Drug Code`, `Dose → Dose Mg`. The mapping is decided at deployment; the deployed system
holds only ordinary assignments.

## Alignment

The alignment is a faithful port of simple-ontology-alignment
([onto library](../libraries/onto.md)): a flow network from the left ontology's fields to the
right one's, each pair costed by the distance between the field names (scaled by how compatible
the types are); minimum-cost maximum flow picks the correspondences; each left concept keeps
its cheapest right concept. Alignments are **directed and pairwise, following the calls**: when
a function of `a` calls one of `b`, `a`'s ontology (left) is aligned with `b`'s (right).

The distance between names is the letter-bigram Dice similarity (`embedding bigram;`, which
needs no data) or ConceptNet Numberbatch [[3](#ref-speer2017)] (`embedding numberbatch "file" average;`, a local
plain or gzipped file; `average` also averages the vectors of a name's words).

## Probes: asking by meaning

```
sent := probe "send payment"(payee = payee, amount = amount);
```

A probe is a call-like request whose concept is built like a function header (a concept named
after the function, its fields the arguments). If a function has exactly that name and those
argument names, the probe is that call. Otherwise it is **discovered**: the caller's ontology,
plus the probe's concept, is aligned with each service's API ontology (its ontology plus its
function headers); every function whose parameters all receive an argument is a candidate at
the alignment's cost, and the cheapest wins. Integration is refused when no candidate is
viable or the best cost is above the `threshold`. A connection pruned by a pathway (`forbid`,
`disable`) is never chosen.

```
== probes, resolved at deployment
Agent.act: probe send payment -> Payments.send_payment [discovered, alignment cost 0.000000] {amount -> amount, payee -> payee}
```

## Inferred ontologies

A service that declares no ontology, but has records or concept parameters, gets one, named
after the service: its concepts are those names, and their fields the ones its code and the
rules read and write (`r.F`, `p.F`, and in the rules `S.r.F`, `S.f.p.F`), as `INTEGER`. The
inference runs after parsing, and again once code is generated or activities placed (see
[Declarative](declarative.md#records-in-the-rules)). Nothing structured, nothing inferred: a
specification whose variables are all scalars keeps only what it declares (or, for a fully
declarative one, the ontology its [TBox](tbox.md) describes).

[`examples/specs/records.orch`](../../examples/specs/records.orch) without its two ontology
declarations still aligns `Pair` with `Couple` field by field, and answers the same.

## Records from Christine

The records of a [Christine](christine.md) module (inductive types with one constructor whose
arguments are named) are the concepts of an ontology named after the module:

```
christine {
Module People.
Inductive Person : Set := | mkPerson (age : nat) (is_student : bool) : Person.
…
}
// the ontology "People": concept "Person" { "age": INTEGER "is_student": BOOLEAN }
service Registry at Office ontology "People" {
  record q : "Person";
  …
    q := People.older(q);            // passed as the value Person.mkPerson(q.age, q.is_student),
                                     // the result assigned back field by field
    n := call Campus.enrol(q);       // aligned with Campus's "Member" like any record
}
```

## Use case: healthcare

[`examples/guide/clinic.orch`](../../examples/guide/clinic.orch): a prescription crosses from
the ward's schema to the pharmacy's, which names its fields differently; the record is mapped
by the alignment. The clinical protocol is a Declare clause, and the dose is bounded:

```
property checked_first : Precedence(call Allergies.check, call Pharmacy.dispense);
property within_limit : always { Dispensary.dispensed in [0, 4000] };
property mapped : always [call Pharmacy.dispense] { Pharmacy.dispense.d."Dose Mg" in [0, 1000] };
```

`mapped` checks the mapping itself: the field the pharmacy reads is the dose the ward wrote.

## Use case: the data mesh

[`examples/specs/data_mesh.orch`](../../examples/specs/data_mesh.orch) is Fig. 1 of Bergami
[[1](#ref-bergami2024)]: five data domains (an ERP, a social network, reports, data processing, machine
learning), each with its own schema, behind a middleware gateway that three users (a purchaser,
a CEO, a data scientist) call. It shows a discovered purchase (a probe), a summary record sent
from the ETL's ontology to the reports' (an element correspondence), a `forbid Gateway ->
Reports` pathway, and a `leadsto` from reviews to learning. In the IDE, the **Alignments** tab
draws every pair's cost and each correspondence (see the [IDE walkthrough](../ide.md#alignments)).

## References

<a id="ref-bergami2024"></a>\[1\] Giacomo Bergami. 2024. Towards automating microservices orchestration through data-driven evolutionary architectures. *Service Oriented Computing and Applications* 18 (2024), 1–12. https://doi.org/10.1007/s11761-024-00387-x

<a id="ref-bergami2024soa"></a>\[2\] Giacomo Bergami. 2024. *simple-ontology-alignment*. Software, GitHub. https://github.com/datagram-db/simple-ontology-alignment

<a id="ref-speer2017"></a>\[3\] Robyn Speer, Joshua Chin, and Catherine Havasi. 2017. ConceptNet 5.5: An Open Multilingual Graph of General Knowledge. In *Proceedings of the Thirty-First AAAI Conference on Artificial Intelligence* (AAAI '17). AAAI Press, 4444–4451.
