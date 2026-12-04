# The IDE: a walkthrough

[README](../README.md) · [The language guide](language/README.md) · [The libraries](libraries/README.md)

A browser IDE for the orchestration language, and a dashboard of everything compiling a
specification produces. This walkthrough follows one small system, **orders**, in its three
forms (see [Declarative](language/declarative.md)):

| | File | What is written |
|---|---|---|
| **R** | [`examples/specs/orders.orch`](../examples/specs/orders.orch) | everything: ontologies, locations, services, While code, requirements |
| **D** | [`examples/specs/orders_declarative.orch`](../examples/specs/orders_declarative.orch) | the rules, and the shop's API: the rest is generated |
| **S** | [`examples/specs/orders_placed.orch`](../examples/specs/orders_placed.orch) | the ontologies and the services' names; the rules over activities |

A shop takes orders from two clients (`buyer` and `reseller`), fills an order line and puts it in
a store, which keeps count of the units and of their value. The three forms are certified with the
same answers (`tests/test_spec.cpp` checks it).

## Starting it

```sh
pip install -r tools/ide/requirements.txt              # fastapi, uvicorn, pydantic, nanobind
cmake -S . -B build-py -DFORMALLOGIC_PYTHON=ON && cmake --build build-py --target formallogic
(cd tools/ide && npm install --ignore-scripts)          # Monaco, Cytoscape and its layouts, KaTeX, the PlantUML jar
FORMALLOGIC_BUILD=build-py python3 tools/ide/server.py --root examples/specs
# then open http://127.0.0.1:8765  (?file=orders.orch&compile=1 opens and compiles a file)
```

The server is Python (FastAPI); it calls the C++ library through a module built with nanobind
(`python/formallogic_module.cpp`, over `include/spec/ide.hpp`). It refuses to start with a module
older than itself, and says how to rebuild it. The JavaScript libraries are served from
`node_modules`, so the IDE works offline; `PLANTUML_JAR` selects another PlantUML jar. The server
reads and writes only files under `--root`.

## The editor

![The editor: completion after "call Store."](images/ide_editor.png)

* Syntax highlighting of the language (keywords, Declare templates, native types, `@inject`), and of
  `.christine` files.
* Files are created, saved, saved as, and opened from the root folder. Opening a file crawls its
  injections: the left bar shows them as a tree in inclusion order, marking circular or unreadable ones.
* Syntax errors get a red squiggle in the file they are in, unsaved buffers and injected files
  included, and are listed below the editor.
* Hints come from the keywords and the specification's declarations: after `call S.`, S's functions
  with their parameters; after `S.f.`, the parameters and the result; after `L.`, the location's
  variables with their initial values and ranges; inside `probe "`, the functions by name; inside
  `@inject "`, the files.
* Hovering a name shows its declaration; Ctrl+click on a name opens its declaration, and on
  `@inject "file"` the file.

**▶ Compile** deploys, verifies and certifies the specification; the status bar says whether it is
certified, and the size of the runs. The tabs below are the dashboard of what it produced.

## Specification

The specification **as it is deployed**: every injection expanded, one block per declaration, each
listing where it comes from (Ctrl+click opens that place in the editor). For R this is the file as
written. For D it is the specification **generated** from the rules: the derived locations and
variables, the services with their functions' While code, the inferred ontologies, each marked
*generated* with the rules it came from:

![D: the generated specification](images/ide_specification_D.png)

For S it is the specification after **placement**: the activities `order_goods` and `put_item`
placed in `Shop` and `Store`, the rules rewritten over the functions, and the code generated. The
shop's record is of its own concept `Line`, which the alignment maps to the store's `Item`:

![S: the placed specification](images/ide_specification_S.png)

The generated specification parses, deploys and certifies as it is: *Save it as a file…* writes it
(as `orchestrate SPEC --deployed` prints it).

## Alignments

The ontologies as a graph, each pair's edge coloured by the cost of aligning them (green low, red
high). Choosing A and then B (two clicks, or the two menus) draws the two side by side as knowledge
graphs (concepts as circles, fields as labelled edges), dashed edges joining the aligned concepts.
The right pane lists every correspondence with its cost, the probes resolved by alignment, and the
connections between services with the alignments they rest on. Ctrl+click on a concept or field goes
to its declaration.

![Alignments: Sales and Inventory](images/ide_alignments.png)

In R, `Sales.Line` and `Inventory.Item` share their fields (`Qty`, `Price` at cost 0); the concept
costs 1 because the concepts' names differ. The connection `Shop → Store` rests on this alignment.

## Ontologies

One entity-relationship diagram per ontology: concepts as entities, native fields as attributes
(double border for lists), fields typed by another concept as relationships (1:1, or 1:N for lists).
Clicking an element opens its declaration. Each ontology says where it comes from: declared,
[inferred](language/ontologies.md#inferred-ontologies) from the fields its service reads and writes
(D), the records of a Christine module, or derived from the [TBox](language/tbox.md) of a fully
declarative specification with no records.

![D: the inferred ontologies](images/ide_ontologies_D.png)

## Components

A PlantUML component diagram: users as stick figures, services inside their locations, calls
labelled by function (a call resolved by a probe coloured by its alignment cost), forbidden
connections red and dashed. Clicking an element goes to its declaration; the PlantUML text is one
click away.

![Components](images/ide_components.png)

## Runs

The runs of the clients, as a hierarchical graph: users and services, collapsed, with the calls
between them (each labelled by its activity, counted, and coloured by alignment cost when a probe
chose it). ⊞ / ⊟ (or a double-click) expand a service into its functions, and a function into its
distinct steps.

![Runs, after fourteen steps of a replay](images/ide_runs.png)

* **Clients.** The clients are parametric use cases: each calls a function chosen among those of the
  service it is connected to, with its parameters set by sliders within their contracts. *Run with
  these* recompiles with these values.
* **Replay.** Checkboxes activate users, menus set their activation order; ⏮ ◀ ⏯ ▶ walk through a
  run, choosing the next step among those enabled (by default the earliest user's). A service expands
  when called and collapses when its calls have returned. The pane shows each user's open calls, the
  registers (the changed ones highlighted; a name goes to its declaration), and each user's cost so far
  (steps, fee) next to its certified bound.
* **Requirements.** Hovering a `require` highlights a shortest run to the connection; a `forbid`
  draws a thick blinking red edge; a property highlights the states that satisfy it and the steps it
  is about.
* The graph is the LTS the logic is checked on, reduced by partial order, with chains of plain steps
  merged; *every step* shows it unmerged.

## LaTeX

What the logic is checked on: the global term (the locations', clients' and messengers' ambients in
parallel), every process definition (each component's server with its functions' bodies, the
clients, the locks of the location variables, the openers of the messengers) and the registers.
Every action knows the statement it was compiled from: hovering shows it, clicking opens the editor
there. Clicking a definition's name selects its component in the Components diagram; *Copy LaTeX*
gives an `align*` block of all of it. In R, the store's update is one transaction under the two
locks, `⌊lock:Stock.units⌋.⌊lock:Stock.value⌋.⌊{Stock.units := …}…`:

![LaTeX](images/ide_latex.png)

## Parametric

Every function and client as an automaton over registers with no value, as in fresh-register
automata: a transition is a transaction (a guard, the updates of a run of local steps, at most one
call), a branch is two transitions into one join, a loop a cycle. They compose by their calls, so no
interleaving is expanded: 4 automata and 9 states here, against 167 states for the runs of the data.

![Parametric automata](images/ide_parametric.png)

## Christine

Shown when the file has a Christine module. An interactive prover in the manner of Matita [[1](#ref-asperti2014)] (see
[Christine](language/christine.md#proving-in-the-ide-as-in-matita)): the module's script in its own
editor, synchronised with the file; the locked region (green) of the sentences executed, moved by
⏮ ◀ ▶ ↧ ⏭ (Ctrl+Alt+Home ↑ ↓ Enter End); the goals; the proof so far as a While program (Curry–Howard);
and the browser of the environment. A tactic that fails is marked like a compile error and the locked
region stops before it; a proof may stay unfinished.

Here `christine_lists.orch` with a theorem on binary trees typed in, its proof unfinished: the
induction has closed the leaf case, and the node case is open, with both induction hypotheses:

![Christine: an unfinished induction on trees](images/ide_christine.png)

The last pane lists the Christine functions compiled into each service: the private While
function, its type, the extracted program, its certified bound and notes.

## Report

The report of `orchestrate`: alignments, probes, verification, answers, certified costs, the users'
computations and fees.


## Chat

Describe the system in words: what it is made of, what each part does, the limits of its data,
what must never (or always) happen. A model writes the specification; the grammar (in GBNF,
derived from the g4) and the compiler's parser check it, and the model corrects what they
reject; the IDE opens it and compiles it, and the other tabs show the result. A new
conversation writes `chat/<the first words>.orch` under the root folder; a follow-up message
changes the file open, in its editor (Ctrl+Z undoes it). With no model configured, the answer
is the nearest example (offline); to use a model (llama.cpp, vLLM, Ollama, or a fine-tuned one),
see [tools/nl2orch](../tools/nl2orch/README.md).

## Generate CAF (C++)

**Generate CAF (C++)** (or `orchestrate SPEC --caf DIR`) writes the deployed architecture as a C++
project on the [C++ Actor Framework](https://www.actor-framework.org) [[2](#ref-charousset2016)], into a folder chosen in a
dialog (an empty or new folder, or one holding an earlier generated project, which is overwritten;
nothing else ever is). It needs a deployment with no race; the result says whether the
specification is certified.

![The CAF dialog](images/ide_caf_dialog.png)

The project:

* `caf/`: CAF 1.2.0's sources, copied from the submodule and built with the project (so it needs only
  a compiler and CMake); `-DOrders_SYSTEM_CAF=ON` uses an installed CAF instead, and
  `-DOrders_WITH_CAF=OFF` builds only the local program;
* `src/architecture.cpp`: one class per location, holding its variables and its services' state; the
  While bodies translated statement by statement, with the same safe mathematics, the contracts and
  invariants checked at run time, probes resolved and records mapped as at deployment; the Christine
  functions as C++ functions;
* `src/main.cpp`: one blocking actor per location; a call to another location is a request to its
  actor, a call within the location is direct;
* `Orders_local`: the same code without actors, needing no CAF;
* `cluster.ini`: where the locations run;
* a `Makefile`: `make` (`JOBS=2` by default: CAF's compilations take about 1 GB each), `make run`,
  `make check`, `make local`.

### Running it

**Locally, without actors** (`make local`, or `Orders_local`). The control terminal interprets calls:
`S.f(1, 2)` calls a function; `buyer` runs a client with its data, `reseller(5, 60)` with other
data; `list` lists the functions and clients; `check` runs every client against the simulation;
`lts S.f` shows a function as a parametric automaton. Each call prints its result, the certified bound
against the actual steps, the services involved, and the runtime errors:

```
> list
  Shop.order(qty, price)  at Front
  Store.put(item)  at Stock
  client buyer -> Shop.order(3, 40)
  client reseller -> Shop.order(5, 60)
> check
  buyer: 3  (as simulated)
  reseller: 8  (as simulated)
check: 2 of 2 client(s) answer as simulated
> Shop.order(20, 10)
Shop.order(20, 10) = 25
  cost: predicted (CerCo) 17, actual 16 steps  (outside the contract: the prediction does not apply)
  services: 2 (Shop, Store)
  runtime errors: 1
    Shop.order: requires qty in [0, 10], violated by 20
> lts Shop.order
Shop.order(qty, price) at Front: 3 states, 2 transitions; registers qty, price, held, line
  q0(start) -> q1: {line.Qty := qty; line.Price := price} held := Store.put(line)
  q1 -> q2(end): {return held}
```

(`check` compares with the simulation from the initial state: run it first, since calls change the
locations' data.)

**With actors, in one process** (`make run`, or `Orders`): with `nodes = []` in `cluster.ini`, every
location is an actor of this process; the terminal is the same, and so are the answers and the steps.

**Distributed.** List the nodes and place the locations:

```ini
[cluster]
num_workers = 2
nodes = ["127.0.0.1:4300", "127.0.0.1:4310"]

[placement]
Front = 0
Stock = 1
```

Each node publishes its locations at its port plus the location's index; then the terminal reaches
them:

```
$ Orders --node=0 --cluster=cluster2.ini
*** location Front published at port 4300
*** node 0 of Orders running; quit to stop
$ Orders --node=1 --cluster=cluster2.ini
*** location Stock published at port 4311
*** node 1 of Orders running; quit to stop
$ Orders --cluster=cluster2.ini
> buyer
buyer -> Shop.order(3, 40) = 3
  cost: predicted (CerCo) 17, actual 16 steps
  services: 2 (Shop, Store)
  runtime errors: none
```

The actual steps are counted with the certification's cost model, so the two compare; the actual
count never exceeds the bound. `tests/test_caf.sh` (ctest `caf_projects`, and `caf_actors` through
the actors) generates, builds and runs every example this way, checking each client's answer against
the simulation and its steps against its bound.

## Testing the IDE

`tools/ide/test_ide.py` drives Chromium through all of this with playwright:
`python3 tools/ide/test_ide.py` (after building the Python module).

## References

<a id="ref-asperti2014"></a>\[1\] Andrea Asperti, Wilmer Ricciotti, and Claudio Sacerdoti Coen. 2014. Matita Tutorial. *Journal of Formalized Reasoning* 7, 2 (2014), 91–199. https://doi.org/10.6092/issn.1972-5787/4651

<a id="ref-charousset2016"></a>\[2\] Dominik Charousset, Raphael Hiesgen, and Thomas C. Schmidt. 2016. Revisiting actor programming in C++. *Computer Languages, Systems & Structures* 45 (2016), 105–131.
