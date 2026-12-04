"""Training data: natural language paired with the orchestration language.

    python3 tools/nl2orch/prepare_data.py                       writes tools/nl2orch/data/
    python3 tools/nl2orch/prepare_data.py --paraphrase URL      also asks a model for variations
    python3 tools/nl2orch/prepare_data.py --docs DIR …          other Markdown documents

Three sources, each pair checked against the grammar before it is kept:

  * the annotations of the grammar (grammar/orchestration.gbnf, from orchestration.nl.md): each
    rule's description and ways of asking, paired with its examples;
  * Markdown documents describing use cases (docs/language/*.md by default, or yours): each code
    block that the grammar derives (a whole specification, or a declaration, a statement, a
    property, …), paired with the prose that introduces it (its section's heading and the
    paragraph right above it);
  * the example specifications (examples/): each file paired with its opening comment, and each
    declaration with the comment right above it.

With --paraphrase (an OpenAI-compatible endpoint: vLLM, llama.cpp's server, Ollama, OpenAI), a
model is asked, for each annotated rule, for new requests and their code in the rule's style;
those the grammar does not derive are dropped.

Written: data/train.jsonl (chat format: system, user, assistant -- what train_lora.py and most
fine-tuning tools read, with "source" and "rule"), data/clean.gbnf (the grammar without its
annotations: what the constrained generator is given), data/stats.json.

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

import gbnf  # noqa: E402

GRAMMAR = REPO / "grammar" / "orchestration.gbnf"
SYSTEM = (
    "You write specifications in the orchestration language (formallogic): an architecture of "
    "locations, services and their functions with contracts, the users' intents, and the properties "
    "to verify. Answer with the specification only."
)
# the rules a fragment is tried as, most specific last: a code block is filed under the first
RULES = ["root", "declaration", "variable", "function", "statement", "property", "pathway", "axiom", "condition", "hml"]


def load_grammar(path: Path = GRAMMAR):
    rules = gbnf.parse(path.read_text(encoding="utf-8"))
    return rules, gbnf.Recogniser(rules)


def rule_of(rec: gbnf.Recogniser, code: str) -> str | None:
    """The rule the grammar derives this text from (or None)."""
    for r in RULES:
        if (r in rec.prods or r in rec.regex) and rec.accepts(code.strip(), r):
            return r
    # several declarations, or statements, in one block
    for r, many in (("declaration", "declaration"), ("statement", "statement")):
        parts = [p for p in re.split(r"\n(?=\S)", code.strip()) if p.strip()]
        if len(parts) > 1 and all(rec.accepts(p.strip(), many) for p in parts):
            return r + "s"
    return None


def pair(prompt: str, code: str, source: str, rule: str) -> dict:
    return {
        "messages": [
            {"role": "system", "content": SYSTEM},
            {"role": "user", "content": prompt.strip()},
            {"role": "assistant", "content": code.strip()},
        ],
        "source": source,
        "rule": rule,
    }


# ---------------------------------------------------------------- the grammar's annotations


def from_annotations(rules: dict[str, gbnf.Rule]) -> list[dict]:
    out = []
    for r in gbnf.annotations(rules):
        for ask, ex in zip(r.asks, r.examples):
            out.append(pair(ask or (r.doc[0] if r.doc else r.name), ex, "grammar/orchestration.nl.md", r.name))
    return out


# ---------------------------------------------------------------- Markdown documents


def _strip_md(s: str) -> str:
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", s)  # links
    s = re.sub(r"[*_`]", "", s)
    return re.sub(r"\s+", " ", s).strip()


def from_markdown(path: Path, rec: gbnf.Recogniser) -> list[dict]:
    """Each code block the grammar derives, with its heading and the paragraph above it."""
    out = []
    lines = path.read_text(encoding="utf-8").split("\n")
    heading, para, i = "", [], 0
    last_para = ""
    while i < len(lines):
        line = lines[i]
        if line.startswith("#"):
            heading = _strip_md(line.lstrip("#"))
            last_para = ""
            para = []
        elif line.startswith("```"):
            lang = line[3:].strip()
            block = []
            i += 1
            while i < len(lines) and not lines[i].startswith("```"):
                block.append(lines[i])
                i += 1
            code = "\n".join(block).strip()
            if lang in ("", "orch", "orchestration") and code:
                rule = rule_of(rec, code)
                if rule:
                    text = last_para or heading
                    prompt = f"{heading}: {text}" if heading and text != heading else text
                    out.append(pair(prompt, code, str(path.relative_to(REPO) if REPO in path.parents else path), rule))
        elif line.strip():
            para.append(line)
        else:
            if para:
                last_para = _strip_md(" ".join(para))
            para = []
        i += 1
    return out


# ---------------------------------------------------------------- example specifications


def _expand(path: Path) -> str:
    text = path.read_text(encoding="utf-8")
    if "@inject" not in text:
        return text
    for o in (REPO / "build" / "orchestrate", REPO / "build-rel" / "orchestrate"):
        if o.exists():
            r = subprocess.run([str(o), str(path), "--expand"], capture_output=True, text=True)
            if r.returncode == 0:
                return r.stdout
    return text


def _comment_above(lines: list[str], i: int) -> str:
    out = []
    j = i - 1
    while j >= 0 and lines[j].strip().startswith("//"):
        out.insert(0, lines[j].strip()[2:].strip())
        j -= 1
    return " ".join(out)


def from_example(path: Path, rec: gbnf.Recogniser) -> list[dict]:
    text = _expand(path)
    if not rec.accepts(text):
        return []
    out = []
    lines = text.split("\n")
    header = []
    for line in lines:
        if line.strip().startswith("//"):
            header.append(line.strip()[2:].strip())
        elif line.strip():
            break
    src = str(path.relative_to(REPO))
    if header:  # the opening comment is the request; the answer is the rest
        first = next(i for i, l in enumerate(lines) if l.strip() and not l.strip().startswith("//"))
        body = "\n".join(lines[first:]).strip()
        out.append(pair(" ".join(header), body, src, "root"))
    # each top-level declaration with the comment right above it
    starts = [i for i, l in enumerate(lines) if re.match(r"^(location|service|intent|property|pathways|tbox|ontology|type|tariff|equations)\b", l)]
    for k, i in enumerate(starts):
        note = _comment_above(lines, i)
        if not note:
            continue
        end = starts[k + 1] if k + 1 < len(starts) else len(lines)
        chunk = "\n".join(lines[i:end])
        # up to the end of the declaration: the longest prefix the grammar derives
        n = rec.longest(chunk, "declaration")
        if n > 0:
            out.append(pair(note, chunk[:n], src, "declaration"))
    return out


# ---------------------------------------------------------------- paraphrases, by a model


def paraphrase(rules: dict[str, gbnf.Rule], rec: gbnf.Recogniser, url: str, model: str, per_rule: int) -> list[dict]:
    from openai import OpenAI  # only for this option

    client = OpenAI(base_url=url, api_key="not-needed")
    out = []
    ask = (
        "You generate training data. Given a grammar rule of a specification language, what it is for, "
        "how users ask for it, and examples, write new realistic requests and the code answering each. "
        'Return a JSON object {"pairs": [{"prompt": …, "code": …}, …]}.'
    )
    for r in gbnf.annotations(rules):
        if not r.examples:
            continue
        msg = (
            f"Rule: {r.text()}\nPurpose: {' '.join(r.doc)}\nUsers say: {' | '.join(r.nl)}\n"
            f"Examples:\n" + "\n---\n".join(r.examples) + f"\n\nWrite {per_rule} new pairs, varied in domain "
            "(banking, games, robots, shops, clinics, logistics), names, numbers and phrasing (casual, formal, terse)."
        )
        resp = client.chat.completions.create(
            model=model, messages=[{"role": "system", "content": ask}, {"role": "user", "content": msg}],
            response_format={"type": "json_object"}, temperature=0.8,
        )
        try:
            got = json.loads(resp.choices[0].message.content)
        except json.JSONDecodeError:
            continue
        for p in got.get("pairs", []) if isinstance(got, dict) else got:
            code = str(p.get("code", "")).strip()
            if code and rec.accepts(code, r.name):  # the grammar is the judge
                out.append(pair(str(p.get("prompt", "")), code, f"paraphrase:{model}", r.name))
    return out


def build(docs: list[Path], examples: list[Path], url: str | None = None, model: str = "", per_rule: int = 15) -> tuple[list[dict], dict]:
    rules, rec = load_grammar()
    data = from_annotations(rules)
    stats = {"annotations": len(data)}
    md = []
    for d in docs:
        for p in sorted(d.rglob("*.md")) if d.is_dir() else [d]:
            md.extend(from_markdown(p, rec))
    stats["markdown"] = len(md)
    data += md
    ex = []
    for d in examples:
        for p in sorted(d.rglob("*.orch")) if d.is_dir() else [d]:
            ex.extend(from_example(p, rec))
    stats["examples"] = len(ex)
    data += ex
    if url:
        para = paraphrase(rules, rec, url, model, per_rule)
        stats["paraphrases"] = len(para)
        data += para
    # no duplicates
    seen, unique = set(), []
    for d in data:
        k = (d["messages"][1]["content"], d["messages"][2]["content"])
        if k not in seen:
            seen.add(k)
            unique.append(d)
    stats["total"] = len(unique)
    stats["by rule"] = {}
    for d in unique:
        stats["by rule"][d["rule"]] = stats["by rule"].get(d["rule"], 0) + 1
    return unique, stats


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--docs", nargs="*", default=[str(REPO / "docs" / "language")], help="Markdown files or folders of use cases")
    ap.add_argument("--examples", nargs="*", default=[str(REPO / "examples")], help="specification files or folders")
    ap.add_argument("--out", default=str(HERE / "data"))
    ap.add_argument("--paraphrase", metavar="URL", help="an OpenAI-compatible endpoint, e.g. http://localhost:8000/v1")
    ap.add_argument("--model", default="Qwen/Qwen2.5-Coder-7B-Instruct")
    ap.add_argument("--per-rule", type=int, default=15)
    a = ap.parse_args()
    data, stats = build([Path(x) for x in a.docs], [Path(x) for x in a.examples], a.paraphrase, a.model, a.per_rule)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rules, _ = load_grammar()
    (out / "clean.gbnf").write_text(gbnf.clean(rules), encoding="utf-8")
    with open(out / "train.jsonl", "w", encoding="utf-8") as f:
        for d in data:
            f.write(json.dumps(d, ensure_ascii=False) + "\n")
    (out / "stats.json").write_text(json.dumps(stats, indent=2), encoding="utf-8")
    print(f"{stats['total']} pairs ({', '.join(f'{k}: {v}' for k, v in stats.items() if isinstance(v, int) and k != 'total')}) -> {out}/train.jsonl")


if __name__ == "__main__":
    main()
