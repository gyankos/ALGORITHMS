# nl2orch: from natural language to the orchestration language

Describe a system in words; a model writes its specification, the grammar and the compiler
check it, and the IDE compiles it and draws its views.

```sh
pip install -r tools/nl2orch/requirements.txt
python3 tools/nl2orch/prepare_data.py                     # the training pairs (tools/nl2orch/data/)
python3 tools/nl2orch/chat.py ask "a bank moves money between Alice and Bob; balances never go negative"
FORMALLOGIC_BUILD=build-py python3 tools/ide/server.py --root my-specs    # the IDE: its Chat tab
```

| File | What it does |
|---|---|
| `grammar/orchestration.gbnf` | the language in GBNF, with natural-language annotations (generated: do not edit) |
| `grammar/orchestration.nl.md` | the annotations: per rule, what it is for, how users ask for it, examples with their requests |
| `g4_to_gbnf.py` | writes the GBNF from `grammar/Orchestration.g4` and the annotations (`--check`: is it up to date?) |
| `gbnf.py` | reads GBNF and its annotations; an Earley recogniser, from any rule |
| `prepare_data.py` | training pairs from the annotations, Markdown documents of use cases, and the examples |
| `train_lora.py` | fine-tunes a code model on them (QLoRA) |
| `backends.py` | the models: offline retrieval, any OpenAI-compatible server, a local model with the adapter |
| `chat.py` | the chat: a turn, its repair loop, the API (`POST /api/chat`), the service alone, the terminal |
| `test_nl2orch.py` | the tests (`ctest -R nl2orch`) |

## The grammar, in GBNF

GBNF is the grammar language of llama.cpp, also read by XGrammar (vLLM, SGLang) and its
Hugging Face logits processor: a model constrained by it can only write text the grammar
derives. `grammar/Orchestration.g4` stays the reference (ANTLR checks it, the C++ parser follows
it); `g4_to_gbnf.py` derives the GBNF from it, so the two cannot drift apart:

* GBNF is over characters, so the tokens of the parser rules are separated by whitespace and
  comments (`ws`), and two that would run together into one word, such as a keyword and a
  name, by at least one (`sp`): `architecture X;location L;` is accepted, `service S atL` is not;
* the lexer rules (`ID`, `NUMBER`, `STRING`, the Christine module) become rules over characters,
  and ANTLR's non-greedy "anything up to `*/`" a loop that excludes the terminator;
* the left-recursive `factor '.' NUMBER` becomes a repetition;
* names become kebab-case (`matchArm` → `match-arm`), and the start rule is `root`.

GBNF cannot say "a name that is not a keyword", so it accepts a little more than the language
(`var call : INTEGER;`); the compiler's parser, run after every answer, rejects those.

**Annotations.** Each rule may carry comments that a generator ignores:

```
# @doc: A variable of a location: its type, its initial value, the interval it must stay in …
# @nl: Keep {name} between {low} and {high}
# @ask: The stock is an integer from 0 to 100, starting at 10.
# @example: var stock : INTEGER = 10 in [0, 100] exact;
variable ::= "var" sp ID ws ":" ws type-ref …
```

They are written in `grammar/orchestration.nl.md`, as Markdown, under a heading per rule: the
first paragraph is `@doc`, each bullet a way of asking (`@nl`, with `{placeholders}`), each `orch`
block an example (`@example`), with the request it answers on the `>` line above it (`@ask`).

**How it is checked.** Every example specification is derived from `root`, by the recogniser
of `gbnf.py` and by XGrammar byte by byte; every annotated example from its rule; the file is
what the converter makes of the g4 (`tools/nl2orch/test_nl2orch.py`).

## Learning from documents

`prepare_data.py` pairs requests with code from three sources, keeping only what the grammar
derives:

* the annotations: each `@ask` with its `@example`;
* Markdown documents describing use cases (`--docs`, by default `docs/language/`): each code block
  the grammar derives (a whole specification, a declaration, a statement, a property, …), with
  its section's heading and the paragraph right above it as the request;
* the example specifications (`--examples`, by default `examples/`): each file with its opening
  comment, each declaration with the comment right above it.

With `--paraphrase URL` (an OpenAI-compatible server), a model writes new requests and their
code for each annotated rule, in its style, from its `@doc`, `@nl` and examples; what the grammar
does not derive from that rule is dropped. The pairs are written in the chat format
(`system`, `user`, `assistant`) that `train_lora.py` and most fine-tuning tools read.

## The chat

A turn: the conversation, the specification being edited and the three training pairs nearest
to the request (TF-IDF) go to the model; its answer, constrained by the grammar where the
backend takes one, is checked by the grammar and then by the compiler's parser; if either
rejects it, the error goes back to the model and it tries again (three times at most); the
specification is then written and compiled.

| Backend | |
|---|---|
| `retrieval` | no model: the nearest training pair. Offline and deterministic (the default, and the tests') |
| `openai` | an OpenAI-compatible server: `--url`, `--model`, and `--grammar-field grammar` (llama.cpp's server), `guided_grammar` (vLLM, SGLang), or `none` |
| `local` | a Hugging Face model with the adapter of `train_lora.py` (`--adapter`), constrained by XGrammar |

**In the IDE.** The Chat tab sends the conversation to `POST /api/chat`. A new conversation
writes `chat/<the first words>.orch` under the root folder and opens it; the IDE compiles it, and
its views (Components, Runs, Report, …) show the result. A follow-up message changes the file
open: in its editor, as one edit that Ctrl+Z undoes, unsaved until you save. The server
configures the model from the environment: `NL2ORCH_BACKEND`, `NL2ORCH_URL`, `NL2ORCH_MODEL`,
`NL2ORCH_GRAMMAR_FIELD`, `NL2ORCH_ADAPTER`, `NL2ORCH_REPAIRS`.

```sh
# llama.cpp serving a model, the grammar sent with each request
llama-server -m qwen2.5-coder-7b-instruct-q4_k_m.gguf --port 8000 &
NL2ORCH_BACKEND=openai NL2ORCH_URL=http://localhost:8000/v1 python3 tools/ide/server.py --root my-specs
```

**Alone.** `python3 tools/nl2orch/chat.py serve --root DIR` serves `POST /api/chat` without the
IDE; with `"compile": true` it also returns the compiler's report. The body:
`{"messages": [{"role": "user", "content": "…"}], "current": "", "path": "", "compile": false, "write": true}`.
A path outside the root is refused, and an existing file outside `chat/` is not overwritten.

**From the terminal.** `python3 tools/nl2orch/chat.py ask "…" [--out FILE]` prints the
specification (and the rejected attempts), and with `--out` writes and compiles it.
