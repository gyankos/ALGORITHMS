# The libraries

ALGORItHMS is a set of C++20 libraries, each usable on its own; the orchestration language is built on all of them. One page per library:

| Page | Library | In one line |
|---|---|---|
| [hml](hml.md) | `hmllib` | Hennessy–Milner Logic with recursion: the model checker of everything else |
| [ccs](ccs.md) | `ccslib` | Regular CCS and its LTS |
| [operational_semantics](operational_semantics.md) | `operational_semantics_lib` | COtt: small-step semantics by prioritised rules, their graphs as LTSs; the While SOS |
| [lattice](lattice.md) | `lattice_lib` | Ordered sets, lattices, Galois connections, fixpoints |
| [mdf](mdf.md) | `matita_dataflow`, `mdf_lts` | While: numbers, safe mathematics, interval contracts, program graphs, the Matita Dataflow Library |
| [fra](fra.md) | `fra_lib` | Fresh-Register Automata |
| [ambient](ambient.md) | `ambient_lib` | Mobile ambients with Multi-CCS, registers, components, races and locks, costs, dead code |
| [onto](onto.md) | `onto_lib`, `services_lib` | Ontology alignment (min-cost max-flow), similarities, microservices with probes and records |
| [christine](christine.md) | `christine_lib` | The Christine theorem prover (CoC + CIC), ported |
| [spec](spec.md) | `spec_lib` | The orchestration language: parser, driver, declarative layer, back-ends |

## Dependencies

```
hmllib ← ccslib
lattice_lib ← matita_dataflow ← mdf_lts (+ hmllib, operational_semantics_lib)
fra_lib, operational_semantics_lib, matita_dataflow, hmllib ← ambient_lib
onto_lib (+ ambient_lib) ← services_lib
services_lib, ambient_lib, christine_lib, CaDiCaL ← spec_lib ← orchestrate, the Python module, the IDE
```

## Programs

```sh
./build/program_graph        # HML properties of While programs and of a CCS process
./build/numeric              # safe functions, exact arithmetic, programs with diagnostics
./build/sos                  # small-step derivations of While programs, configuration graphs + HML
./build/contracts            # relational operators, Galois connections, interval contracts
./build/ambients             # components in ambients: races, locks, RPC, contracts, LTSs
./build/services             # microservices with ontologies: discovery by alignment, records
./build/data_mesh            # Fig. 1 of Bergami (SOCA 2024): the data mesh, five microservices + middleware
./build/onto_align A.txt B.txt   # align two ontologies (barbara; --rdf for OWL/Turtle; --java: the original)
./build/finite_ccs           # COtt's finite CCS, its LTS and HML properties
./build/all_lib              # dataflow: the queries of all_lib.ma (faithful port)
./build/compare              # dataflow: faithful vs corrected analyses
./build/hml  ./build/ccs     # the original HML and CCS examples
./build/christine            # the Christine REPL (christine test FILE…: check modules)
./build/orchestrate SPEC     # the orchestration language
```
