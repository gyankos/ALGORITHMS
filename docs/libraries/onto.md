# Ontologies, alignment and microservices

A faithful C++ port of simple-ontology-alignment [[1](#ref-bergami2024soa)] (minimum-cost maximum-flow alignment of concepts and fields), checked against the Java original, with a corrected default mode; ontologies in its barbara syntax or in OWL/RDFS; bigram and ConceptNet Numberbatch similarities; and microservices on top of the components of [ambient](ambient.md): function headers as concepts, probes resolved by alignment, records passed across ontologies.

| | |
|---|---|
| CMake target | `onto_lib`, `services_lib` |
| Headers | `include/onto/` (`schema.hpp`, `similarity.hpp`, `alignment.hpp`, `java_order.hpp`, `services.hpp`) |
| Depends on | Eigen, zlib, serd (optional); `services_lib` also `ambient_lib` |

[← all libraries](README.md) · [the language guide](../language/README.md)

## The alignment

`include/onto/alignment.hpp` is a faithful C++ port of
simple-ontology-alignment
[[1](#ref-bergami2024soa)]. An ontology is a set of concepts with typed fields; a field holds
a native type or a reference to another concept, possibly as a `LIST`. `OntologyAlignment::run`
works in four steps:

1. Build a flow network from the left ontology to the right one. Every pair of fields
   becomes an edge, costed by the distance between the field names, scaled by how
   compatible the types are.
2. Run minimum-cost maximum flow. Each augmenting path concept → field → field′ → concept′
   becomes a correspondence.
3. Refine the correspondences:
   * recompute the cost of each field pair;
   * match the native fields that were left unmatched;
   * match concept-typed fields through the concept correspondences.
4. For every left concept, keep its cheapest right concept. The concept's cost is the name
   distance, plus the mean field cost, plus the number of unmatched fields.

The first two steps are from the "Kernels and Distances for Structured Data" chapter by Luc De Raedt [[2](#ref-deraedt2008)].

Two modes (`AlignmentOptions::java_compat`):

* **`java_compat = true`: the original, exactly.** This mode emulates:
  * Java `HashMap` iteration orders, with the JDK 21 rules measured on the JDK;
  * Java `int` arithmetic and `DoubleStream` sums;
  * the original's exceptions.

  `tests/onto/data` holds outputs of the Java original, run on OpenJDK 21 (see
  `tests/onto/oracle`). The tests compare this mode against all of them, line by line
  and cost by cost:
  * 8 hand-written pairs;
  * 60 random pairs, some of which throw in the original (as they must here);
  * the Numberbatch distances.

  During the port, 400 random pairs were also checked against the oracle, with no difference.
* **`java_compat = false`: corrected, the default.**
  * Concepts and fields are iterated in name order. Ties are broken by name, and the result
    does not depend on hash values or on the order of the declarations (tested).
  * Sums do not depend on the order of their terms.
  * Field pairs are deduplicated per concept.
  * A right field that is a concept on the left but not on the right is not matched,
    instead of throwing.
  * Lists do not convert to `STRING`; they convert element-wise.
  * The bigram similarity skips empty words instead of throwing.

Both modes keep these behaviours, which are deliberate:

* the alignment is directed, left to right;
* edges are never repeated, because an alignment between two things is unique;
* overflow paths go from the source and to the sink;
* a field referring to its own concept has no node of its own, since the alignment is
  built from the fields;
* `WEEK` has no list type;
* a correspondence without field correspondences costs NaN, and is not listed.

## Ontologies and similarities

* *Ontology formats.* The original's barbara syntax (`Ontology::parse`), or OWL/RDFS in
  Turtle through serd (`Ontology::from_rdf`):
  * classes become concepts;
  * datatype properties become fields typed by their xsd range;
  * object properties become concept references, `LIST` unless the property is functional.
* *Similarities.*
  * The letter-bigram Dice similarity of the original (`DiceDistance`, which needs no data).
  * ConceptNet Numberbatch [[3](#ref-speer2017)] (`Numberbatch`), read from a local plain or gzipped file, in the
    English or the multilingual format. The original looks up a whole name in the
    vocabulary, so a multi-word name that is absent has no vector.
    `Numberbatch::Phrases::average` also averages the vectors of the name's words, and
    keeps the better of the two similarities.
  * Any other embedding, by implementing `Embedding`. BERT is not ported.
* *Matrices.* Eigen sparse matrices replace EJML (`LabelledMatrix`).

## Microservices

`include/onto/services.hpp` puts this on top of the components of
`include/ambient/architecture.hpp`.

* *Services.* A microservice is a component exposing several functions and an ontology.
* *Typed variables.* A variable is a scalar of a native type, or a **record**: a variable
  of a concept, with one register per native field.
* *Function headers.* The header of a function is a concept named after it. Its fields
  are the parameters, plus a last field `<name>_result`. The **API ontology** of a service
  is its ontology plus its function headers.
* *Direct calls* stay the function calls of the architecture, within a service or across
  services. A record passed to a record parameter of another ontology is matched field by
  field through the alignment of the two ontologies (the *element correspondence*,
  `record_mappings()`).
* *Probes.* A **probe** is a call-like request, `probe(x, "name", {{"arg", e}, …})`, whose
  concept is built like a header.
  * When some function has exactly that name and those argument names, the probe is that call.
  * Otherwise, it is **discovered**: the caller's ontology, plus the probe concept, is
    aligned with each service's API ontology. When the probe aligns with a function header
    whose parameters all receive an argument, that function is a candidate, at the
    alignment's cost.
  * The lowest cost wins. Integration is refused when no candidate is viable, or when the
    best cost is NaN or above `max_cost`.
* *Directed, pairwise alignments.* An architecture is a collection of microservices, and
  alignment is pairwise and directional, following the calls. When a function of `a` calls
  a function of `b`, `a`'s ontology (left) is aligned with `b`'s (right). If `b` also calls
  `a`, the pair `(b, a)` gets its own, distinct alignment (`call_alignments()`).
* *Static resolution.* Probes and record mappings are resolved before deployment (`lower`,
  `compile`). The deployed system holds only ordinary calls, and `discoveries()` reports
  every decision.

```cpp
onto::DiceDistance e;
onto::svc::ServiceArchitecture s(e);
s.location("Maths");  s.location("Social");
s.service("Geometry", "Maths");
auto r = s.local("Geometry", "radius");
s.define("Geometry", {"circle_area", {{"radius", r}}, stm(amb::arch::skip()), Var(r) * Var(r) * Int(3), {}, {}});
s.service("FB", "Social", onto::Ontology::from_file("Facebook.txt"));
auto x = s.local("FB", "x"), id = s.local("FB", "id");
s.define("FB", {"share", {{"id", id}}, probe(x, "area of circle", {{"radius", Var(id)}}), Var(x), {}, {}});
auto arch = s.lower();                     // FB.share: probe area of circle -> Geometry.circle_area
auto deployed = arch.compile();            // mobile ambients, as for any architecture
```

```sh
./build/onto_align A.txt B.txt   # align two ontologies (barbara; --rdf for OWL/Turtle; --java: the original)
./build/services                 # microservices with ontologies: discovery by alignment, records
./build/data_mesh                # Fig. 1 of Bergami (SOCA 2024), five microservices + middleware
```

## References

<a id="ref-bergami2024soa"></a>\[1\] Giacomo Bergami. 2024. *simple-ontology-alignment*. Software, GitHub. https://github.com/datagram-db/simple-ontology-alignment

<a id="ref-deraedt2008"></a>\[2\] Luc De Raedt. 2008. Kernels and Distances for Structured Data. In *Logical and Relational Learning*. Springer, Berlin, Heidelberg. https://doi.org/10.1007/978-3-540-68856-3_9

<a id="ref-speer2017"></a>\[3\] Robyn Speer, Joshua Chin, and Catherine Havasi. 2017. ConceptNet 5.5: An Open Multilingual Graph of General Knowledge. In *Proceedings of the Thirty-First AAAI Conference on Artificial Intelligence* (AAAI '17). AAAI Press, 4444–4451.
