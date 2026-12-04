"""Tests of tools/nl2orch: the GBNF grammar, the data, the chat.

    python3 -m pytest tools/nl2orch/test_nl2orch.py            (ctest: nl2orch_tests)

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

import backends  # noqa: E402
import chat  # noqa: E402
import g4_to_gbnf  # noqa: E402
import gbnf  # noqa: E402
import prepare_data  # noqa: E402


@pytest.fixture(scope="module")
def grammar():
    rules = gbnf.parse(prepare_data.GRAMMAR.read_text(encoding="utf-8"))
    return rules, gbnf.Recogniser(rules)


def specifications():
    out = []
    for p in sorted(list((REPO / "examples").rglob("*.orch"))):
        text = prepare_data._expand(p)
        if "@inject" in text or not text.lstrip().startswith(("architecture", "//", "/*")):
            continue
        if "architecture" in text:
            out.append((p, text))
    return out


# ---------------------------------------------------------------- the grammar


def test_gbnf_up_to_date():
    """grammar/orchestration.gbnf is what g4_to_gbnf.py makes of the g4 and the annotations."""
    assert prepare_data.GRAMMAR.read_text(encoding="utf-8") == g4_to_gbnf.build()


def test_gbnf_round_trip(grammar):
    """Printed back and parsed again, the grammar is the same."""
    rules, _ = grammar
    again = gbnf.parse(gbnf.clean(rules))
    assert [r.text() for r in again.values()] == [r.text() for r in rules.values()]


def test_every_specification_accepted(grammar):
    """Every example specification is derived from root (as ANTLR derives it from the g4)."""
    _, rec = grammar
    specs = specifications()
    assert len(specs) >= 20
    for p, text in specs:
        assert rec.accepts(text), f"{p}: rejected at {rec.farthest}: {text[rec.farthest:rec.farthest + 60]!r}"


def test_annotation_examples(grammar):
    """Each annotated example is derived from its rule, and asks for nothing the compiler refuses."""
    rules, rec = grammar
    n = 0
    for r in gbnf.annotations(rules):
        assert r.doc, f"{r.name}: no description"
        for ex in r.examples:
            assert rec.accepts(ex, r.name), f"{r.name}: {ex!r} rejected at {rec.farthest}"
            n += 1
        assert len(r.asks) == len(r.examples)
    assert n >= 20
    root = rules["root"].examples[0]
    assert chat.Chat(backends.RetrievalBackend(backends.Examples(pairs=[])), backends.Examples(pairs=[])).check(root) is None


@pytest.mark.parametrize("bad", [
    "architecture X",                                   # no ';'
    "architecture X; location L { var a : INTEGER }",   # no ';' after the variable
    "architecture X; service S at L { function f( { } }",
    "architecture X; property p : always [call S.f;",
    "architecture X; intent u : S.f(1,);",
    "architecturex X;",                                 # a keyword run into a name
    "architecture X; locationL;",
])
def test_rejected(grammar, bad):
    _, rec = grammar
    assert not rec.accepts(bad)


def test_separators(grammar):
    """Words that would run together need a space (or a comment); punctuation does not."""
    _, rec = grammar
    assert rec.accepts("architecture X;location L;")
    assert rec.accepts("architecture X;/* a */location/* b */L;")
    assert rec.accepts("architecture X; service S at L { function f(x:INTEGER)->INTEGER requires x in [0,1] exact;{return x+1;} }")
    assert not rec.accepts("architecture X; service S atL { }")


def test_xgrammar_accepts(grammar):
    """XGrammar (vLLM, SGLang, its Hugging Face logits processor) reads the file and accepts every
    specification byte by byte."""
    xgr = pytest.importorskip("xgrammar")
    g = xgr.Grammar.from_ebnf(prepare_data.GRAMMAR.read_text(encoding="utf-8"), root_rule_name="root")
    info = xgr.TokenizerInfo([bytes([i]).decode("latin-1") for i in range(256)])
    compiled = xgr.GrammarCompiler(info).compile_grammar(g)
    for p, text in specifications()[:8]:
        m = xgr.GrammarMatcher(compiled)
        assert all(m.accept_token(b) for b in text.encode("utf-8")), p
    m = xgr.GrammarMatcher(compiled)
    assert not all(m.accept_token(b) for b in b"architecture X; location { }")


# ---------------------------------------------------------------- the data


def test_data():
    data, stats = prepare_data.build([REPO / "docs" / "language"], [REPO / "examples"])
    assert stats["annotations"] >= 20 and stats["markdown"] >= 5 and stats["examples"] >= 50
    rules, rec = prepare_data.load_grammar()
    for d in data:
        user, code = d["messages"][1]["content"], d["messages"][2]["content"]
        assert user.strip() and code.strip()
        if d["rule"] in ("declarations", "statements"):  # several in one block: each was checked
            continue
        assert rec.accepts(code.strip(), d["rule"]), (d["source"], d["rule"], code[:80])


def test_markdown_use_cases(tmp_path):
    """A document of use cases: its code blocks, with the prose above them."""
    md = tmp_path / "cases.md"
    md.write_text("# Pharmacy\n\nA pharmacy keeps its stock of a drug between 0 and 500.\n\n```\n"
                  "location Pharmacy { var stock : INTEGER = 100 in [0, 500] exact; }\n```\n\n"
                  "Not code:\n\n```\nthis is not the language\n```\n", encoding="utf-8")
    _, rec = prepare_data.load_grammar()
    pairs = prepare_data.from_markdown(md, rec)
    assert len(pairs) == 1
    assert "pharmacy keeps its stock" in pairs[0]["messages"][1]["content"]
    assert pairs[0]["rule"] in ("declaration", "location")


# ---------------------------------------------------------------- the chat


class Scripted(backends.Backend):
    """A backend that answers from a script (and records what it was asked)."""

    name = "scripted"

    def __init__(self, answers):
        self.answers, self.asked = list(answers), []

    def generate(self, messages, grammar):
        self.asked.append(messages)
        return self.answers.pop(0)


GOOD = """architecture Pharmacy;
location Store { var stock : INTEGER = 100 in [0, 500] exact; }
service Sales at Store {
  function sell(n : INTEGER) -> INTEGER requires n in [1, 10] exact; {
    if (stock >= n) { stock := stock - n; }
    return stock;
  }
}
intent clerk : Sales.sell(3);
property never_negative : never { Store.stock < 0 };
"""


def test_repair_loop():
    """A rejected answer goes back with the error; the corrected one is kept."""
    ex = backends.Examples(pairs=[])
    b = Scripted(["```orch\narchitecture Pharmacy;\nlocation Store { var stock : INTEGER = 100 }\n```", GOOD])
    c = chat.Chat(b, ex)
    t = c.turn([{"role": "user", "content": "a pharmacy"}])
    assert t.ok and t.spec == GOOD and len(t.attempts) == 2
    assert t.attempts[0]["error"] and "line 2" in t.attempts[0]["error"]
    assert "does not parse" in b.asked[1][-1]["content"]


@pytest.mark.skipif(chat.orchestrate_binary() is None, reason="no orchestrate tool built")
def test_compiler_rejects_what_gbnf_cannot():
    """GBNF has no 'an identifier that is not a keyword': the compiler's parser catches it."""
    c = chat.Chat(Scripted([]), backends.Examples(pairs=[]))
    spec = "architecture X;\nlocation L { var call : INTEGER; }\n"
    assert c.recogniser.accepts(spec)
    assert c.check(spec) is not None


def test_retrieval_offline(tmp_path):
    data, _ = prepare_data.build([REPO / "docs" / "language"], [REPO / "examples"])
    ex = backends.Examples(pairs=data)
    assert ex.nearest("a robot arm that steers", 1, "root")[0]["source"].endswith("robot.orch")
    c = chat.Chat(backends.RetrievalBackend(ex), ex)
    t = c.turn([{"role": "user", "content": "a clinic where patients book appointments"}])
    assert t.ok and "architecture" in t.spec


@pytest.mark.skipif(chat.orchestrate_binary() is None, reason="no orchestrate tool built")
def test_service(tmp_path):
    """The micro service: the request in, the specification written under the root and compiled."""
    pytest.importorskip("fastapi")
    from fastapi import FastAPI, HTTPException
    from fastapi.testclient import TestClient

    c = chat.Chat(Scripted([GOOD, GOOD]), backends.Examples(pairs=[]))

    def inside(path):
        p = (tmp_path / path).resolve()
        if tmp_path.resolve() not in p.parents:
            raise HTTPException(403, "outside")
        return p

    app = FastAPI()
    app.include_router(chat.router(lambda: c, lambda: tmp_path.resolve(), inside))
    client = TestClient(app)
    r = client.post("/api/chat", json={"messages": [{"role": "user", "content": "A pharmacy sells its stock"}], "compile": True})
    assert r.status_code == 200
    d = r.json()
    assert d["ok"] and d["relative"] == "chat/a_pharmacy_sells_its_stock.orch"
    assert (tmp_path / d["relative"]).read_text() == GOOD
    assert "certified" in d["report"] or "Sales.sell" in d["report"]
    # the conversation goes on: the specification so far is given to the model
    r = client.post("/api/chat", json={"messages": [{"role": "user", "content": "A pharmacy"}, {"role": "assistant", "content": GOOD},
                                                    {"role": "user", "content": "sell at most 5"}], "current": GOOD, "path": d["relative"]})
    assert r.status_code == 200
    assert any("The specification so far" in m["content"] for m in c.backend.asked[-1])
    assert client.post("/api/chat", json={"messages": [{"role": "user", "content": "x"}], "path": "../../x.orch"}).status_code == 403
