# spec: the orchestration language

The implementation of the orchestration language: its parser, the driver that deploys, verifies and certifies a specification, the declarative layer (Declare, the TBox, code generation, placement), the parametric verification, the Christine lowering, and the back-ends (the IDE's JSON, LaTeX, CAF projects). The language itself is described in the [language guide](../language/README.md).

| | |
|---|---|
| CMake target | `spec_lib`; the tools `orchestrate`, the Python module `formallogic` (`-DFORMALLOGIC_PYTHON=ON`) |
| Headers | `include/spec/` |
| Depends on | `services_lib`, `ambient_lib`, `hmllib`, `christine_lib`, CaDiCaL |

[← all libraries](README.md) · [the language guide](../language/README.md)

## Headers

| Header | What it does |
|---|---|
| `spec.hpp` | The abstract syntax (`Specification`, `Service`, `FunctionDecl`, `Statement`, `Expr`, `Cond`, `Hml`, `TypeDecl`, …), `parse`, `parse_file`, `expand` (`@inject`), `resolve_data`, `infer_ontologies`, `run` and its `Report` |
| `declare.hpp` | The Declare templates in LTLf, their translation into HML, the graph of a formula and its traces |
| `polyhedra.hpp` | Convex polyhedra over the rationals (Fourier–Motzkin), the abstract domain of the data correlations |
| `tbox.hpp` | The SROIQ-like TBox: finite model finding with CaDiCaL [[1](#ref-biere2024)], entailments, witnesses, the ontology a TBox describes |
| `generate.hpp` | Code generation: While bodies from the requirements (`gen::synthesise`, its `Decision`s and `Failure`s) |
| `place.hpp` | Placement: activities aligned with the services (`place::rank`, `place::apply`) |
| `symbolic.hpp` | Parametric verification: the runs for every value of the clients' parameters, the fold and the quotient |
| `bisim.hpp` | Divergence-preserving branching bisimilarity (signature refinement) |
| `christine.hpp` | Christine modules in a specification: extraction, the block machine, certified Θ bounds, the private While and C++ functions, records as ontologies |
| `latex.hpp` | The compiled system as LaTeX (the IDE's LaTeX tab) |
| `caf.hpp` | The C++ Actor Framework project of a deployed specification |
| `ide.hpp`, `json.hpp` | The IDE's JSON: outline, compile, Christine steps (the Python module wraps these) |

## Tools

```
orchestrate SPEC [--numberbatch FILE] [--max-states N] [--parse-only] [--expand] [--deployed]
                 [--parametric] [--parametric-states N] [--parametric-seconds S] [--caf DIR]
exit status: 0 certified, 1 not correct, 2 syntax or usage error
```

## Tests

`tools/ide/test_ide.py` drives the IDE through Chromium with playwright (run by hand). The ctests:

| ctest | What it checks |
|---|---|
| `spec_tests` | every example: parsing, deployment, verification, certification; the Declare graphs against the templates; code generation and placement against the hand-written controls (ECS, house); data types; inferred ontologies |
| `christine_spec_tests` | Christine in specifications: extraction, Θ bounds, reduction, records |
| `grammar_conformance` | `tests/spec/check_grammar.sh`: the ANTLR 4.9.2 grammar parses every example and rejects a bad one |
| `guide_examples` | every example of the language guide (`examples/guide`) is certified |
| `caf_projects`, `caf_actors` (label `slow`) | `tests/test_caf.sh`: every example generated, built and run, locally and through actors, answering as simulated and within its certified bound |

## References

<a id="ref-biere2024"></a>\[1\] Armin Biere, Tobias Faller, Katalin Fazekas, Mathias Fleury, Nils Froleyks, and Florian Pollitt. 2024. CaDiCaL 2.0. In *Computer Aided Verification (CAV 2024)* (Lecture Notes in Computer Science, Vol. 14681). Springer, Cham, 133–152. https://doi.org/10.1007/978-3-031-65627-9_7
