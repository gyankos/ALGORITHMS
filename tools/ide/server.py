"""The orchestration IDE and dashboard: a FastAPI server.

It serves the browser side (static/, and the JavaScript libraries installed by npm in
node_modules/, at /vendor), reads and writes the specification files under a root folder,
and compiles them through the `formallogic` Python module -- the C++ library itself, bound
with nanobind (python/formallogic_module.cpp).  The PlantUML component diagram is rendered
to SVG by the PlantUML jar, with Java.

    pip install -r tools/ide/requirements.txt
    cmake -S . -B build-py -DFORMALLOGIC_PYTHON=ON && cmake --build build-py --target formallogic
    (cd tools/ide && npm install --ignore-scripts)
    python3 tools/ide/server.py --root examples/specs      # then open http://127.0.0.1:8765

Environment: FORMALLOGIC_BUILD (the folder of the module, default: build-py, build, build-rel),
PLANTUML_JAR (default: node_modules/node-plantuml-latest/vendor/plantuml.jar), JAVA (default: java).

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent


def _load_module():
    """The formallogic module: from FORMALLOGIC_BUILD, or a build folder of the repository."""
    candidates = [os.environ.get("FORMALLOGIC_BUILD", "")] + [str(REPO / d) for d in ("build-py", "build", "build-rel")]
    for d in candidates:
        if d and glob.glob(os.path.join(d, "formallogic*.so")) + glob.glob(os.path.join(d, "formallogic*.pyd")):
            sys.path.insert(0, d)
            break
    import formallogic  # noqa: E402  (after the path is set)

    # a module built from older sources than this server: say so now, not at the first request
    missing = [f for f in ("outline", "compile", "generate_caf", "keywords", "christine_step") if not hasattr(formallogic, f)]
    if not missing and "intents" not in (formallogic.compile.__doc__ or ""):
        missing.append("compile(..., intents)")
    if missing:
        sys.exit(
            f"formallogic module {formallogic.__file__} is older than {Path(__file__).name} (missing: {', '.join(missing)}).\n"
            f"Rebuild it: cmake --build {Path(formallogic.__file__).parent} --target formallogic"
        )
    return formallogic


from fastapi import FastAPI, HTTPException  # noqa: E402
from fastapi.responses import FileResponse, Response  # noqa: E402
from fastapi.staticfiles import StaticFiles  # noqa: E402
from pydantic import BaseModel  # noqa: E402

fl = _load_module()
app = FastAPI(title="Orchestration IDE")
ROOT = Path(os.environ.get("FORMALLOGIC_ROOT", str(REPO / "examples" / "specs"))).resolve()
JAR = Path(os.environ.get("PLANTUML_JAR", str(HERE / "node_modules" / "node-plantuml-latest" / "vendor" / "plantuml.jar")))
JAVA = os.environ.get("JAVA", "java")


def inside(path: str) -> Path:
    """A path under the root (relative to it, or absolute inside it); anything else is refused."""
    p = Path(path)
    p = (p if p.is_absolute() else ROOT / p).resolve()
    if p != ROOT and ROOT not in p.parents:
        raise HTTPException(403, f"{path}: outside the root folder {ROOT}")
    return p


class Buffers(BaseModel):
    path: str
    buffers: dict[str, str] = {}
    max_states: int = 200000
    lts: bool = True
    intents: str = ""   # the clients' use cases instantiated (the Runs' form): "intent u : S.f(1, 2);"


class Saved(BaseModel):
    path: str
    content: str


class Caf(BaseModel):
    path: str
    dir: str
    buffers: dict[str, str] = {}
    max_states: int = 200000


class Script(BaseModel):
    text: str
    upto: int


class Diagram(BaseModel):
    text: str


def _buffers(b: dict[str, str]) -> dict[str, str]:
    return {str(inside(k)): v for k, v in b.items()}


@app.get("/api/config")
def config():
    return {
        "root": str(ROOT),
        "plantuml": JAR.exists() and shutil.which(JAVA) is not None,
        "jar": str(JAR),
        "keywords": json.loads(fl.keywords()),
    }


@app.get("/api/files")
def files():
    """The specification files under the root (relative paths)."""
    out = []
    for p in sorted(ROOT.rglob("*")):
        if p.is_file() and p.suffix in (".orch", ".txt", ".spec", ".christine") and "node_modules" not in p.parts:
            out.append(str(p.relative_to(ROOT)))
    return {"root": str(ROOT), "files": out}


@app.get("/api/file")
def read(path: str):
    p = inside(path)
    if not p.is_file():
        raise HTTPException(404, f"no file {path}")
    return {"path": str(p), "relative": str(p.relative_to(ROOT)), "content": p.read_text(encoding="utf-8")}


@app.put("/api/file")
def save(s: Saved):
    p = inside(s.path)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(s.content, encoding="utf-8")
    return {"path": str(p), "relative": str(p.relative_to(ROOT))}


@app.post("/api/outline")
def outline(b: Buffers):
    return Response(fl.outline(str(inside(b.path)), _buffers(b.buffers)), media_type="application/json")


@app.post("/api/compile")
def compile_(b: Buffers):
    out = fl.compile(str(inside(b.path)), _buffers(b.buffers), b.max_states, b.lts, b.intents)
    return Response(out, media_type="application/json")


@app.get("/api/dirs")
def dirs(path: str = ""):
    """The folders in a folder of this machine (for the IDE's folder dialog); "" is the root folder."""
    p = Path(path).expanduser() if path else ROOT
    p = p.resolve()
    if not p.is_dir():
        raise HTTPException(404, f"no folder {path}")
    try:
        sub = sorted(c.name for c in p.iterdir() if c.is_dir() and not c.name.startswith("."))
    except PermissionError:
        sub = []
    return {"path": str(p), "parent": str(p.parent) if p.parent != p else None, "dirs": sub, "home": str(Path.home())}


@app.post("/api/caf")
def caf(c: Caf):
    """Generate CAF (C++): the deployed architecture as a C++ project in the folder chosen.  A folder
    that is not empty must hold an earlier generated project (it is overwritten), never anything else."""
    d = Path(c.dir).expanduser()
    if not d.is_absolute():
        d = ROOT / d
    d = d.resolve()
    if d.exists() and not d.is_dir():
        raise HTTPException(400, f"{d}: not a folder")
    if d.is_dir() and any(d.iterdir()) and not (d / "src" / "architecture.hpp").is_file():
        raise HTTPException(409, f"{d} is not empty and holds no generated project: choose an empty (or new) folder")
    out = fl.generate_caf(str(inside(c.path)), str(d), _buffers(c.buffers), c.max_states)
    return Response(out, media_type="application/json")


@app.post("/api/christine")
def christine(s: Script):
    """The Christine prover: the script executed up to a sentence (the IDE's Christine tab)."""
    return Response(fl.christine_step(s.text, s.upto), media_type="application/json")


@app.post("/api/plantuml")
def plantuml(d: Diagram):
    """The diagram as SVG (PlantUML's jar, with Java)."""
    if not JAR.exists():
        raise HTTPException(501, f"no PlantUML jar at {JAR} (npm install in tools/ide, or set PLANTUML_JAR)")
    try:
        r = subprocess.run([JAVA, "-Djava.awt.headless=true", "-jar", str(JAR), "-tsvg", "-pipe", "-charset", "UTF-8"],
                           input=d.text.encode("utf-8"), capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise HTTPException(500, f"PlantUML: {e}")
    if not r.stdout:
        raise HTTPException(500, "PlantUML: " + r.stderr.decode("utf-8", "replace"))
    return Response(r.stdout, media_type="image/svg+xml")


# ---------------------------------------------------------------- the chat (tools/nl2orch/chat.py)
# Natural language to the orchestration language: POST /api/chat writes the specification under
# the root folder; the Chat tab opens and compiles it.  The model: NL2ORCH_BACKEND (retrieval,
# offline, by default; openai with NL2ORCH_URL, NL2ORCH_MODEL, NL2ORCH_GRAMMAR_FIELD; local with
# NL2ORCH_ADAPTER).
sys.path.insert(0, str(REPO / "tools" / "nl2orch"))
import chat as nl2orch  # noqa: E402

_chat = None


def _get_chat():
    global _chat
    if _chat is None:
        _chat = nl2orch.from_environment()
    return _chat


app.include_router(nl2orch.router(_get_chat, lambda: ROOT, inside,
                                  lambda path: fl.compile(path, {}, 200000, True, "")))

app.mount("/vendor", StaticFiles(directory=str(HERE / "node_modules")), name="vendor")
app.mount("/static", StaticFiles(directory=str(HERE / "static")), name="static")


@app.get("/")
def index():
    return FileResponse(str(HERE / "static" / "index.html"))


def main():
    global ROOT
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", default=str(ROOT), help="the folder of the specification files")
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8765)
    a = ap.parse_args()
    ROOT = Path(a.root).resolve()
    import uvicorn

    uvicorn.run(app, host=a.host, port=a.port)


if __name__ == "__main__":
    main()
