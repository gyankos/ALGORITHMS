# ALGORItHMS

[![standard-readme compliant](https://img.shields.io/badge/readme%20style-standard-brightgreen.svg?style=flat-square)](https://github.com/RichardLitt/standard-readme)

Microservice architectures specified once, proven before they run, priced by certified bounds, compiled to C++ actors.

One specification describes where the data lives, the code that changes it (written, or
generated from the requirements), who uses it, the schemas each service speaks, and the
requirements it must meet. ALGORItHMS deploys it on a formal model, verifies it on every
interleaving of its clients and for every value of their parameters, certifies the cost of every
computation, and generates a C++ project on the C++ Actor Framework. It is a set of C++26
libraries; each letter of the name is one of them, or one part of the
[orchestration language](docs/language/README.md):

| | Stands for | Library | In the language |
|---|---|---|---|
| **A** | **A**lignment of ontologies: minimum-cost maximum-flow alignment of concepts and fields, a faithful port of simple-ontology-alignment [[3](#ref-bergami2024soa)] | [onto](docs/libraries/onto.md) | [Ontologies](docs/language/ontologies.md) |
| **L** | **L**abelled transition systems: CCS, finite-control mobile ambients with Multi-CCS, fresh-register automata | [ccs](docs/libraries/ccs.md), [ambient](docs/libraries/ambient.md), [fra](docs/libraries/fra.md) | [Verification](docs/language/verification.md) |
| **G** | **G**alois connections: lattices, fixpoints, the interval domain of the contracts | [lattice](docs/libraries/lattice.md), [mdf](docs/libraries/mdf.md#interval-contracts) | [Data](docs/language/data.md#contracts-and-invariants) |
| **O** | **O**rchestration and microservice composition: services with ontologies, probes, records across schemas, RPC by messenger ambients | [onto](docs/libraries/onto.md), [ambient](docs/libraries/ambient.md), [spec](docs/libraries/spec.md) | [Architecture](docs/language/architecture.md) |
| **R** | **R**untime complexity: CerCo's labelling approach [[1](#ref-amadio2014)], certified bounds and fees | [ambient](docs/libraries/ambient.md#costs-and-dead-code) | [Costs](docs/language/costs.md) |
| **I** | **I**nference of complexity on small-step semantics: tight Θ bounds of Christine's block machine | [christine](docs/libraries/christine.md), [spec](docs/libraries/spec.md) | [Christine](docs/language/christine.md#certified-cost-cerco-on-christine-θ) |
| **t** | **t**heorem proving: a port of the Christine prover [[5](#ref-christine)] (CoC + CIC), its functions and theorems in the services | [christine](docs/libraries/christine.md) | [Christine](docs/language/christine.md) |
| **H** | **H**ennessy–Milner Logic with recursion: the model checker of everything else | [hml](docs/libraries/hml.md) | [Requirements](docs/language/requirements.md) |
| **M** | **M**onotone frameworks: the Matita Dataflow Library, faithful and corrected; While, numbers, safe mathematics | [mdf](docs/libraries/mdf.md) | [Data](docs/language/data.md), [Verification](docs/language/verification.md) |
| **S** | **S**mall-step operational semantics through COtt | [operational_semantics](docs/libraries/operational_semantics.md) | [Christine](docs/language/christine.md) (the block machine), [Verification](docs/language/verification.md) |

## Table of Contents

- [Background](#background)
- [Install](#install)
  - [Dependencies](#dependencies)
  - [The IDE](#the-ide)
- [Usage](#usage)
  - [The orchestration language](#the-orchestration-language)
  - [The IDE and the C++ projects](#the-ide-and-the-c-projects)
  - [The libraries](#the-libraries)
- [Documentation](#documentation)
- [Maintainers](#maintainers)
- [Contributing](#contributing)
- [License](#license)

## Background

Tests show that a system works on the inputs someone thought of; the failures of distributed
systems are the interleavings and the inputs nobody thought of. ALGORItHMS proves instead: no
races or deadlocks, no undefined mathematics, the requirements (in Hennessy–Milner Logic with
data, Declare, pathways, a TBox) on every run and every admissible input, and a certified bound on
every computation's cost. [How far you can trust it](docs/language/verification.md#how-far-you-can-trust-it)
states what each guarantee rests on and where it stops; [Why ALGORItHMS](docs/why.md) explains the guarantees, the use cases
(FinTech, robotics, healthcare, AI agents, data mesh, game engines), and how it compares with
JOLIE, DGDL, Wright#, evolution planning, evolutionary architectures, intention-driven
composition and CerCo.

It realises most of the design-time programme of G. Bergami, *Towards automating microservices
orchestration through data-driven evolutionary architectures* (SOCA 18, 2024) [[2](#ref-bergami2024)], whose data mesh is
one of the examples. It grew from the merge of several projects: the Matita Dataflow Library
(2013), *theory_of_concurrent_systems* (CCS and HML), COtt (small-step semantics in C++),
simple-ontology-alignment (Java), and a port of the Christine prover.

## Install

```sh
git clone --recursive https://github.com/gyankos/ALGORITHMS.git
cd ALGORITHMS
git submodule update --init --recursive   # cadical, eigen, nanobind, actor-framework (CAF)
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
cd build && ctest -LE slow                # the tests (-L slow: the C++ projects of every example)
```

### Dependencies

* A C++26 compiler with static reflection (P2996) and annotations (P3394), which equality and
  hashing are derived with (`include/util/reflect.hpp`): GCC 16 or later (`-freflection`, set by
  the build), and CMake ≥ 3.20 that knows its C++26 flag (CMake 4). Where the distribution has no
  GCC 16, conda-forge does: `micromamba create -p /opt/gcc16 -c conda-forge gxx_linux-64=16 gmp zlib`,
  then `CC=/opt/gcc16/bin/x86_64-conda-linux-gnu-gcc CXX=/opt/gcc16/bin/x86_64-conda-linux-gnu-g++
  cmake -DCMAKE_PREFIX_PATH=/opt/gcc16 -DCMAKE_EXE_LINKER_FLAGS=-Wl,-rpath,/opt/gcc16/lib ..`.
* GMP (exact integers beyond a machine word), Eigen 3 and zlib (the ontologies); serd for OWL/RDF
  import, if found; CaDiCaL (the TBox):
  `apt install libgmp-dev libeigen3-dev zlib1g-dev libserd-dev libcadical-dev`.
* IC3ref, minisat and aiger (submodules `submodules/IC3ref`, `submodules/minisat`,
  `submodules/aiger`; the latter is the GitHub mirror of the AIGER tools, whose JKU tarball site
  did not answer) are built into one static library, for the IC3 engine of the machine mode
  (`orchestrate SPEC --requirements --machine 64`). Run `git submodule update --init` first.
* The C++ Actor Framework 1.2.0 (submodule `submodules/actor-framework`) is the dependency of the
  generated projects, which copy its sources.

### The IDE

Python ≥ 3.9 with its headers, Node.js with npm, and Java (for PlantUML):

```sh
apt install python3-dev nodejs npm default-jre
pip install -r tools/ide/requirements.txt
cmake -S . -B build-py -DFORMALLOGIC_PYTHON=ON && cmake --build build-py --target formallogic
(cd tools/ide && npm install --ignore-scripts)
```

## Usage

### The orchestration language

```sh
./build/orchestrate examples/guide/ledger.orch
```

```
== verification
  composed: yes
  contracts: all proven
  deadlock-free: yes
  runs of the intents: 136 states, 153 transitions
  for every value of the clients' parameters (parametric runs): 340 states, 385 transitions, 2 modulo branching bisimilarity: verified
  alice (Teller.deposit) answers: 150
  bob (Clerk.withdraw) answers: 0 120

== the users' computations
  alice -> Teller.deposit
      cost: 16   O(1)
      fee: 0.016 (0.001 per step; at most 0.016 for any data in the contract)
```

```
orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only] [--expand] [--deployed]
                 [--parametric] [--caf DIR]
exit status: 0 certified, 1 not correct, 2 syntax or usage error
```

The [language guide](docs/language/README.md) starts from this example.

### The IDE and the C++ projects

```sh
FORMALLOGIC_BUILD=build-py python3 tools/ide/server.py --root examples/specs
# open http://127.0.0.1:8765/?file=orders.orch&compile=1
```

The IDE's Chat tab writes specifications from a description in words, checked by the grammar
and the compiler: [tools/nl2orch](tools/nl2orch/README.md) (the grammar in GBNF with
natural-language annotations, training data from Markdown documents of use cases, fine-tuning,
and the chat service).

![The IDE: the runs of the orders example](docs/images/ide_runs.png)

**Generate CAF (C++)** (or `orchestrate SPEC --caf DIR`) writes a CMake project on the C++ Actor Framework [[4](#ref-charousset2016)]: one actor per
location, a control terminal comparing each call's steps with its certified bound, runnable
locally, with actors in one process, or distributed over nodes. The [IDE walkthrough](docs/ide.md)
goes through every tab and the three ways to run.

### The libraries

Each library is usable on its own; [the libraries](docs/libraries/README.md) lists them with their
programs (`program_graph`, `numeric`, `sos`, `contracts`, `ambients`, `services`, `data_mesh`,
`onto_align`, `christine`, …).

## Documentation

| | |
|---|---|
| [The language guide](docs/language/README.md) | the orchestration language by fragment, with use cases |
| [The libraries](docs/libraries/README.md) | one page per library |
| [The IDE walkthrough](docs/ide.md) | every tab on one example in three forms; the C++ projects |
| [Why ALGORItHMS](docs/why.md) | the guarantees, the use cases, the comparison with the literature |
| [How far you can trust it](docs/language/verification.md#how-far-you-can-trust-it) | what each guarantee rests on, where checks are bounded, what each part is tested against |
| [Glossary](docs/glossary.md) | every technical term, in plain words, with a pointer to its precise treatment |
| [`grammar/Orchestration.g4`](grammar/Orchestration.g4) | the grammar of the language (ANTLR 4) |

## Maintainers

[Giacomo Bergami](https://github.com/gyankos).

## Contributing

Issues and pull requests are welcome on GitHub. Before a pull request, build and run the tests
(`ctest -LE slow`; `ctest -L slow` for the generated C++ projects, and
`python3 tools/ide/test_ide.py` for the IDE). A new feature of the language needs its grammar rule
in `grammar/Orchestration.g4` (checked by `grammar_conformance`), an example, and a section in the
[language guide](docs/language/README.md); its examples are certified by the tests.

## References

<a id="ref-amadio2014"></a>\[1\] Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1

<a id="ref-bergami2024"></a>\[2\] Giacomo Bergami. 2024. Towards automating microservices orchestration through data-driven evolutionary architectures. *Service Oriented Computing and Applications* 18 (2024), 1–12. https://doi.org/10.1007/s11761-024-00387-x

<a id="ref-bergami2024soa"></a>\[3\] Giacomo Bergami. 2024. *simple-ontology-alignment*. Software, GitHub. https://github.com/datagram-db/simple-ontology-alignment

<a id="ref-charousset2016"></a>\[4\] Dominik Charousset, Raphael Hiesgen, and Thomas C. Schmidt. 2016. Revisiting actor programming in C++. *Computer Languages, Systems & Structures* 45 (2016), 105–131.

<a id="ref-christine"></a>\[5\] Groupoid Infinity. 2015–2026. *Christine*. Software, GitHub. https://github.com/groupoid/christine

## License

GNU General Public License v3 or later (`COPYING`). The CCS and HML files
(`include/ccs`, `include/hml`, `src/ccs`, `src/hml`, `examples/main_*.cpp`, `antlr4/`)
came from `theory_of_concurrent_systems`, and the COtt files (`include/operational_semantics*`,
`examples/finite_ccs.cpp`, `examples/uint_arithmetics.cpp`, `main.cpp`, `COtt.png`) from
`LogDS/COtt`. Both are licensed "GPL version 2 or (at your option) any later version"
(`LICENSE`), which allows distributing them as part of this GPLv3 project.
Original Matita code and CCS/HML code © Giacomo Bergami.
The Christine port (`include/christine`, `src/christine`, `tools/christine.cpp`) follows
[groupoid/christine](https://github.com/groupoid/christine), © 2015–2026 Groupoid Infinity,
DHARMA License (`christine/LICENSE`); its library and test files (`christine/lib`,
`christine/test`) are the original's, under that license.
