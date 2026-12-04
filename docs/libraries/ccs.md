# CCS: Regular CCS and its LTS

Regular CCS terms and their behavioural semantics: `build_graph` generates the LTS of a term, and `ccs_to_lts` numbers its states and returns an HML `LTS` (labels `a`, `~a`, `tau`), so the HML checker proves properties of CCS processes.

| | |
|---|---|
| CMake target | `ccslib` |
| Headers | `include/ccs/` (`act.h`, `ccs.h`, `generate_lts.h`, `to_lts.h`) |
| Depends on | `hmllib` |

[← all libraries](README.md) · [the language guide](../language/README.md)

```sh
./build/ccs          # the original CCS example
./build/program_graph   # among others: BAD := coin.(coffee.0 + tea.BAD) may deadlock
```

Suggested reading: R. Gorrieri, C. Versari, *[Introduction to Concurrency Theory. Transition Systems and CCS](https://link.springer.com/book/10.1007/978-3-319-21491-7)*, Springer 2015.

The fixes made when the CCS and HML code was merged are listed on the [HML page](hml.md#changes-made-when-merging). `std::hash<ccs>` always returned 0 (correct but slow); `build_graph` takes an optional log stream (default `std::cout`). Recursive CCS definitions are `shared_ptr` cycles and are not freed.
