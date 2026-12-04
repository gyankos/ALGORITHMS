"""A chat that writes orchestration specifications, compiles them, and hands them to the IDE.

    python3 tools/nl2orch/chat.py ask "a shop that sells …"          one request, from the terminal
    python3 tools/nl2orch/chat.py serve --port 8766                   the micro service alone
    python3 tools/ide/server.py --root DIR                            the IDE: its Chat tab uses it

A turn:
  1. the request, the conversation so far and the specification being edited go to the model,
     after a system prompt and the nearest training pairs as examples (few-shot);
  2. the model answers, constrained by the GBNF grammar where the backend takes one;
  3. the answer is checked: by the grammar (the recogniser of gbnf.py), then by the compiler's
     parser (orchestrate --parse-only), which also rejects what GBNF cannot (a keyword used as a
     name, an @inject);
  4. if either rejects it, the error goes back to the model with the answer, and it tries again
     (at most --repairs times);
  5. the specification is written under the root folder and compiled: the IDE opens it and
     draws its views (components, runs, the report); the service alone returns the report.

Backends (backends.py): retrieval (offline: the nearest training pair), openai (any
OpenAI-compatible server: vLLM, llama.cpp, Ollama, SGLang), local (a Hugging Face model with the
LoRA adapter of train_lora.py).  Environment, for the IDE: NL2ORCH_BACKEND, NL2ORCH_URL,
NL2ORCH_MODEL, NL2ORCH_GRAMMAR_FIELD, NL2ORCH_ADAPTER.

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

import backends  # noqa: E402
import gbnf  # noqa: E402
import prepare_data  # noqa: E402

FENCE = re.compile(r"```[a-zA-Z]*\n(.*?)```", re.S)


def orchestrate_binary() -> str | None:
    for p in (os.environ.get("ORCHESTRATE", ""), REPO / "build" / "orchestrate", REPO / "build-rel" / "orchestrate"):
        if p and Path(p).is_file() and os.access(p, os.X_OK):
            return str(p)
    return None


def extract(text: str) -> str:
    """The specification in an answer: the first fenced block, or the answer itself."""
    m = FENCE.search(text)
    return (m.group(1) if m else text).strip() + "\n"


@dataclass
class Turn:
    spec: str
    attempts: list[dict] = field(default_factory=list)  # each: the answer, and why it was rejected
    ok: bool = False
    path: str = ""
    report: str = ""


class Chat:
    def __init__(self, backend: backends.Backend, examples: backends.Examples, grammar_path: Path = prepare_data.GRAMMAR,
                 repairs: int = 3, shots: int = 3):
        self.backend, self.examples, self.repairs, self.shots = backend, examples, repairs, shots
        rules = gbnf.parse(grammar_path.read_text(encoding="utf-8"))
        self.recogniser = gbnf.Recogniser(rules)
        self.grammar = gbnf.clean(rules)
        self.orchestrate = orchestrate_binary()

    # ---------------------------------------------------------------- checking
    def check(self, spec: str) -> str | None:
        """None when the specification is well formed, else why not (with the place)."""
        n = self.recogniser.longest(spec)
        if n != len(spec):
            at = self.recogniser.farthest
            line = spec[:at].count("\n") + 1
            col = at - (spec.rfind("\n", 0, at) + 1) + 1
            near = spec[at : at + 40].split("\n")[0]
            return f"line {line}, column {col}: the grammar does not allow what follows here: {near!r}"
        if self.orchestrate:
            with tempfile.TemporaryDirectory() as d:
                f = Path(d) / "spec.orch"
                f.write_text(spec, encoding="utf-8")
                r = subprocess.run([self.orchestrate, str(f), "--parse-only"], capture_output=True, text=True, timeout=60)
                if r.returncode != 0:
                    return (r.stderr or r.stdout).replace(str(f), "spec.orch").strip()
        return None

    # ---------------------------------------------------------------- a turn
    def messages(self, history: list[dict], current: str | None) -> list[dict]:
        out = [{"role": "system", "content": prepare_data.SYSTEM + " Use only the constructs of the language; "
                "give every function a contract (requires) and every variable a range."}]
        last = next((m["content"] for m in reversed(history) if m["role"] == "user"), "")
        for p in reversed(self.examples.nearest(last, self.shots)):
            out += [{"role": "user", "content": p["messages"][1]["content"]}, {"role": "assistant", "content": p["messages"][2]["content"]}]
        if current and current.strip():
            out.append({"role": "user", "content": "The specification so far:\n```\n" + current.strip() + "\n```\n"
                        "Answer with the whole specification, changed as I ask next."})
            out.append({"role": "assistant", "content": "Understood."})
        out += [{"role": m["role"], "content": m["content"]} for m in history if m["role"] in ("user", "assistant")]
        return out

    def turn(self, history: list[dict], current: str | None = None) -> Turn:
        msgs = self.messages(history, current)
        t = Turn(spec="")
        for _ in range(self.repairs + 1):
            answer = self.backend.generate(msgs, self.grammar)
            spec = extract(answer)
            why = self.check(spec)
            t.attempts.append({"answer": spec, "error": why})
            t.spec = spec
            if why is None:
                t.ok = True
                break
            msgs = msgs + [{"role": "assistant", "content": spec},
                           {"role": "user", "content": f"That does not parse: {why}. Correct it, and answer with the whole specification."}]
        return t

    def compile_report(self, path: Path) -> str:
        if not self.orchestrate:
            return ""
        r = subprocess.run([self.orchestrate, str(path)], capture_output=True, text=True, timeout=600)
        return (r.stdout + r.stderr).strip()


def make_backend(kind: str, examples: backends.Examples, url: str = "", model: str = "", grammar_field: str = "grammar",
                 adapter: str | None = None) -> backends.Backend:
    if kind == "retrieval":
        return backends.RetrievalBackend(examples)
    if kind == "openai":
        return backends.OpenAIBackend(url or "http://localhost:8000/v1", model or "Qwen/Qwen2.5-Coder-7B-Instruct", grammar_field)
    if kind == "local":
        return backends.LocalBackend(model or "Qwen/Qwen2.5-Coder-7B-Instruct", adapter)
    raise ValueError(f"unknown backend {kind}")


def load_examples() -> backends.Examples:
    path = HERE / "data" / "train.jsonl"
    if path.exists():
        return backends.Examples(path)
    data, _ = prepare_data.build([REPO / "docs" / "language"], [REPO / "examples"])
    return backends.Examples(pairs=data)


def from_environment() -> Chat:
    ex = load_examples()
    b = make_backend(os.environ.get("NL2ORCH_BACKEND", "retrieval"), ex, os.environ.get("NL2ORCH_URL", ""),
                     os.environ.get("NL2ORCH_MODEL", ""), os.environ.get("NL2ORCH_GRAMMAR_FIELD", "grammar"),
                     os.environ.get("NL2ORCH_ADAPTER"))
    return Chat(b, ex, repairs=int(os.environ.get("NL2ORCH_REPAIRS", "3")))


def slug(text: str) -> str:
    words = re.findall(r"[A-Za-z0-9]+", text.lower())[:5]
    return "_".join(words) or "chat"


# ---------------------------------------------------------------- the API

try:  # the request's shape (at module level: FastAPI resolves the annotations here)
    from pydantic import BaseModel

    class Message(BaseModel):
        role: str
        content: str

    class Request(BaseModel):
        messages: list[Message]
        current: str = ""        # the specification being edited (its text), if any
        path: str = ""           # where to write the result (relative to the root); "": chat/<slug>.orch
        compile: bool = False    # compile here too (the service alone); the IDE compiles itself
        write: bool = True       # write the file (the IDE changing the file open puts it in the editor instead)
except ImportError:  # the terminal use needs no pydantic
    pass


def router(get_chat, root, inside, compile_json=None):
    """The chat's endpoints, for a FastAPI app: POST /api/chat.

    get_chat(): the Chat; root(): the root folder; inside(path): a path checked to be under it;
    compile_json(path) (optional): the IDE's compilation of a file, as JSON text."""
    from fastapi import APIRouter, HTTPException

    r = APIRouter()

    @r.get("/api/chat/config")
    def config():
        c = get_chat()
        return {"backend": c.backend.name, "repairs": c.repairs, "examples": len(c.examples.pairs), "orchestrate": c.orchestrate}

    @r.post("/api/chat")
    def chat(q: Request):
        c = get_chat()
        history = [m.model_dump() for m in q.messages]
        if not history or history[-1]["role"] != "user":
            raise HTTPException(400, "the last message must be the user's")
        rel = q.path or f"chat/{slug(history[-1]['content'])}.orch"
        p = inside(rel)  # before asking the model: a path outside the root is refused at once
        t = c.turn(history, q.current or None)
        if q.write:
            if p.exists() and not q.path.startswith("chat/") and q.path:
                raise HTTPException(409, f"{rel} exists: the chat writes only new files, or its own under chat/")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(t.spec, encoding="utf-8")
        out = {"spec": t.spec, "ok": t.ok, "path": str(p), "relative": str(p.relative_to(root())), "attempts": t.attempts,
               "backend": c.backend.name}
        if q.compile and q.write:
            out["report"] = c.compile_report(p) if t.ok else ""
            if compile_json and t.ok:
                out["compiled"] = json.loads(compile_json(str(p)))
        return out

    return r


def serve(host: str, port: int, root: Path):
    """The micro service alone: POST /api/chat, compiling with the orchestrate tool."""
    from fastapi import FastAPI, HTTPException

    app = FastAPI(title="nl2orch chat")
    root = root.resolve()
    chat = from_environment()

    def inside(path: str) -> Path:
        p = Path(path)
        p = (p if p.is_absolute() else root / p).resolve()
        if p != root and root not in p.parents:
            raise HTTPException(403, f"{path}: outside {root}")
        return p

    app.include_router(router(lambda: chat, lambda: root, inside))
    import uvicorn

    uvicorn.run(app, host=host, port=port)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    a1 = sub.add_parser("ask", help="one request, answered in the terminal")
    a1.add_argument("request")
    a1.add_argument("--out", help="write the specification there, and compile it")
    a2 = sub.add_parser("serve", help="the chat as a micro service")
    a2.add_argument("--host", default="127.0.0.1")
    a2.add_argument("--port", type=int, default=8766)
    a2.add_argument("--root", default=str(REPO / "examples" / "specs"))
    for a in (a1, a2):
        a.add_argument("--backend", choices=["retrieval", "openai", "local"], default=os.environ.get("NL2ORCH_BACKEND", "retrieval"))
        a.add_argument("--url", default=os.environ.get("NL2ORCH_URL", "http://localhost:8000/v1"))
        a.add_argument("--model", default=os.environ.get("NL2ORCH_MODEL", ""))
        a.add_argument("--grammar-field", default=os.environ.get("NL2ORCH_GRAMMAR_FIELD", "grammar"),
                       help="grammar (llama.cpp), guided_grammar (vLLM, SGLang), none")
        a.add_argument("--adapter", default=os.environ.get("NL2ORCH_ADAPTER"))
        a.add_argument("--repairs", type=int, default=3)
    a = ap.parse_args()
    os.environ.update({"NL2ORCH_BACKEND": a.backend, "NL2ORCH_URL": a.url, "NL2ORCH_MODEL": a.model,
                       "NL2ORCH_GRAMMAR_FIELD": a.grammar_field, "NL2ORCH_REPAIRS": str(a.repairs)})
    if a.adapter:
        os.environ["NL2ORCH_ADAPTER"] = a.adapter
    if a.cmd == "serve":
        serve(a.host, a.port, Path(a.root))
        return
    c = from_environment()
    t = c.turn([{"role": "user", "content": a.request}])
    print(t.spec)
    for i, at in enumerate(t.attempts):
        if at["error"]:
            print(f"# attempt {i + 1} rejected: {at['error']}", file=sys.stderr)
    if a.out and t.ok:
        Path(a.out).write_text(t.spec, encoding="utf-8")
        print(c.compile_report(Path(a.out)), file=sys.stderr)
    sys.exit(0 if t.ok else 1)


if __name__ == "__main__":
    main()
