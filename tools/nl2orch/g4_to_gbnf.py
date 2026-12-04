"""The orchestration grammar in GBNF, from the ANTLR grammar, with natural-language annotations.

    python3 tools/nl2orch/g4_to_gbnf.py                 writes grammar/orchestration.gbnf
    python3 tools/nl2orch/g4_to_gbnf.py --check         fails if that file is not up to date

grammar/Orchestration.g4 stays the reference (the C++ parser follows it rule by rule, and ANTLR
checks it on every example); this file derives from it the grammar a language model is
constrained by.  The two differ as a lexer and a parser differ from one grammar over characters:

  * the tokens of the parser rules are separated by whitespace and comments (`ws`), and two that
    could run together into one word (a keyword then an identifier) by at least one (`sp`);
  * the lexer rules (ID, NUMBER, STRING, the Christine module) are rules over characters; ANTLR's
    non-greedy `.*?` up to a two-character terminator becomes a loop that excludes it;
  * a left-recursive alternative (`factor : … | factor '.' NUMBER`) becomes a repetition;
  * rule names are written as GBNF wants them: camelCase becomes kebab-case, a lexer rule keeps
    its capitals (ID, NUMBER), and the start rule is `root`.

GBNF has no "an identifier that is not a keyword", so the GBNF grammar accepts a little more
than the language (an identifier named like a keyword): the compiler, run after generation,
rejects those.

The annotations come from grammar/orchestration.nl.md: under a heading `## rule`, each bullet is a
way a user says it (`# @nl:`), each ```orch block an example of the rule (`# @example:`), the `>`
line above it the request it answers (`# @ask:`), and the first paragraph the rule's description
(`# @doc:`).  tests: tools/nl2orch/test_nl2orch.py.

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

import gbnf  # noqa: E402

G4_FILE = REPO / "grammar" / "Orchestration.g4"
NL = REPO / "grammar" / "orchestration.nl.md"
OUT = REPO / "grammar" / "orchestration.gbnf"

WORD = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")

# ---------------------------------------------------------------- reading ANTLR 4


def _tokens(src: str):
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
        elif src.startswith("//", i):
            i = src.index("\n", i) if "\n" in src[i:] else n
        elif src.startswith("/*", i):
            i = src.index("*/", i) + 2
        elif c == "'":
            j = i + 1
            out = []
            while src[j] != "'":
                if src[j] == "\\":
                    out.append({"n": "\n", "r": "\r", "t": "\t"}.get(src[j + 1], src[j + 1]))
                    j += 2
                else:
                    out.append(src[j])
                    j += 1
            yield ("lit", "".join(out))
            i = j + 1
        elif c == "[":
            j = i + 1
            while src[j] != "]":
                j += 2 if src[j] == "\\" else 1
            yield ("set", src[i + 1 : j])
            i = j + 1
        elif src.startswith("->", i):
            yield ("op", "->")
            i += 2
        elif src.startswith("*?", i) or src.startswith("+?", i) or src.startswith("??", i):
            yield ("op", src[i : i + 2])
            i += 2
        elif c in ":;|()?*+~.=":
            yield ("op", c)
            i += 1
        elif re.match(r"[A-Za-z_]", c):
            m = re.match(r"[A-Za-z_][A-Za-z_0-9]*", src[i:])
            yield ("id", m.group(0))
            i += len(m.group(0))
        else:
            raise SyntaxError(f"g4: unexpected {src[i:i + 20]!r}")


def _set_ranges(body: str) -> list[tuple[str, str]]:
    chars, i = [], 0
    while i < len(body):
        if body[i] == "\\":
            d = body[i + 1]
            chars.append({"n": "\n", "r": "\r", "t": "\t"}.get(d, d))
            i += 2
        else:
            chars.append(body[i])
            i += 1
    out, i = [], 0
    raw = body
    # ranges a-z (a '-' between two characters)
    j = 0
    k = 0
    while k < len(raw):
        if raw[k] == "\\":
            c = {"n": "\n", "r": "\r", "t": "\t"}.get(raw[k + 1], raw[k + 1])
            k += 2
        else:
            c = raw[k]
            k += 1
        if k < len(raw) - 1 and raw[k] == "-":
            k += 1
            if raw[k] == "\\":
                d = {"n": "\n", "r": "\r", "t": "\t"}.get(raw[k + 1], raw[k + 1])
                k += 2
            else:
                d = raw[k]
                k += 1
            out.append((c, d))
        else:
            out.append((c, c))
    return out


class G4:
    """The rules of an ANTLR 4 grammar: name -> (expression, lexer?, fragment?, skip?)."""

    def __init__(self, src: str):
        self.t = list(_tokens(src))
        self.i = 0
        self.rules: dict[str, tuple] = {}
        self.order: list[str] = []
        self._read()

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ("eof", "")

    def take(self, kind=None, val=None):
        tok = self.peek()
        if (kind and tok[0] != kind) or (val and tok[1] != val):
            raise SyntaxError(f"g4: expected {kind} {val}, found {tok}")
        self.i += 1
        return tok

    def _read(self):
        self.take("id", "grammar")
        self.take("id")
        self.take("op", ";")
        while self.peek()[0] != "eof":
            fragment = False
            if self.peek() == ("id", "fragment"):
                self.take()
                fragment = True
            name = self.take("id")[1]
            self.take("op", ":")
            e = self.alt()
            skip = False
            if self.peek() == ("op", "->"):
                self.take()
                skip = self.take("id")[1] == "skip"
            self.take("op", ";")
            self.rules[name] = (e, name[0].isupper(), fragment, skip)
            self.order.append(name)

    def alt(self):
        alts = [self.seq()]
        while self.peek() == ("op", "|"):
            self.take()
            alts.append(self.seq())
        return alts[0] if len(alts) == 1 else ("alt", alts)

    def seq(self):
        items = []
        while True:
            k, v = self.peek()
            if (k == "op" and v in ("|", ")", ";", "->")) or k == "eof":
                break
            items.append(self.postfix(self.atom()))
        return items[0] if len(items) == 1 else ("seq", items)

    def postfix(self, e):
        k, v = self.peek()
        if k == "op" and v in ("?", "*", "+", "*?", "+?", "??"):
            self.take()
            lo, hi = {"?": (0, 1), "*": (0, None), "+": (1, None), "*?": (0, None), "+?": (1, None), "??": (0, 1)}[v]
            return ("rep", e, lo, hi, v.endswith("?") and len(v) == 2)
        return e

    def atom(self):
        k, v = self.peek()
        if k == "lit":
            self.take()
            return ("lit", v)
        if k == "set":
            self.take()
            return ("cls", False, _set_ranges(v))
        if (k, v) == ("op", "~"):
            self.take()
            inner = self.atom()
            if inner[0] == "lit" and len(inner[1]) == 1:
                return ("cls", True, [(inner[1], inner[1])])
            if inner[0] == "cls":
                return ("cls", not inner[1], inner[2])
            raise SyntaxError("g4: ~ of something not a set")
        if (k, v) == ("op", "."):
            self.take()
            return ("any",)
        if (k, v) == ("op", "("):
            self.take()
            e = self.alt()
            self.take("op", ")")
            return e
        if k == "id":
            self.take()
            if self.peek() == ("op", "="):  # a label: template=ID
                self.take()
                return self.atom()
            if v == "EOF":
                return ("seq", [])
            return ("ref", v)
        raise SyntaxError(f"g4: unexpected {self.peek()}")


# ---------------------------------------------------------------- the translation


def gbnf_name(g4name: str, lexer: bool) -> str:
    if lexer:
        return g4name.replace("_", "-")
    return re.sub(r"(?<!^)(?=[A-Z])", "-", g4name).lower()


class Translator:
    def __init__(self, g: G4):
        self.g = g
        self.names = {n: ("root" if n == "specification" else gbnf_name(n, g.rules[n][1])) for n in g.order}
        self.skip = [n for n in g.order if g.rules[n][3]]
        self._first_word: dict[str, bool] = {}
        self._last_word: dict[str, bool] = {}
        self._nullable: dict[str, bool] = {}
        self._fix()

    # properties of the expressions: can they start / end with a word character, be empty
    def _fix(self):
        names = [n for n in self.g.order if not self.g.rules[n][3]]
        for n in names:
            self._first_word[n] = self._last_word[n] = self._nullable[n] = False
        changed = True
        while changed:
            changed = False
            for n in names:
                e = self.g.rules[n][0]
                for table, f in ((self._first_word, self.first_word), (self._last_word, self.last_word), (self._nullable, self.nullable)):
                    v = f(e)
                    if v != table[n]:
                        table[n] = v
                        changed = True

    def nullable(self, e) -> bool:
        k = e[0]
        if k == "lit":
            return e[1] == ""
        if k in ("cls", "any"):
            return False
        if k == "ref":
            return self._nullable.get(e[1], False)
        if k == "seq":
            return all(self.nullable(x) for x in e[1])
        if k == "alt":
            return any(self.nullable(x) for x in e[1])
        if k == "rep":
            return e[2] == 0 or self.nullable(e[1])
        raise ValueError(e)

    def _cls_word(self, e) -> bool:
        if e[0] == "any":
            return True
        neg, ranges = e[1], e[2]
        inside = any(any(lo <= c <= hi for lo, hi in ranges) for c in WORD)
        return True if neg else inside

    def first_word(self, e) -> bool:
        k = e[0]
        if k == "lit":
            return bool(e[1]) and e[1][0] in WORD
        if k in ("cls", "any"):
            return self._cls_word(e)
        if k == "ref":
            return self._first_word.get(e[1], False)
        if k == "seq":
            for x in e[1]:
                if self.first_word(x):
                    return True
                if not self.nullable(x):
                    return False
            return False
        if k == "alt":
            return any(self.first_word(x) for x in e[1])
        if k == "rep":
            return self.first_word(e[1])
        raise ValueError(e)

    def last_word(self, e) -> bool:
        k = e[0]
        if k == "lit":
            return bool(e[1]) and e[1][-1] in WORD
        if k in ("cls", "any"):
            return self._cls_word(e)
        if k == "ref":
            return self._last_word.get(e[1], False)
        if k == "seq":
            for x in reversed(e[1]):
                if self.last_word(x):
                    return True
                if not self.nullable(x):
                    return False
            return False
        if k == "alt":
            return any(self.last_word(x) for x in e[1])
        if k == "rep":
            return self.last_word(e[1])
        raise ValueError(e)

    # ---- lexer rules: over characters
    def lexical(self, e):
        k = e[0]
        if k == "lit":
            return ("lit", e[1])
        if k == "cls":
            return e
        if k == "any":
            return ("cls", True, [])
        if k == "ref":
            return ("ref", self.names[e[1]])
        if k == "alt":
            return ("alt", [self.lexical(x) for x in e[1]])
        if k == "seq":
            items = e[1]
            out = []
            i = 0
            while i < len(items):
                x = items[i]
                # .*? up to a literal terminator: everything that does not complete the terminator
                if x[0] == "rep" and len(x) > 4 and x[4] and x[1][0] == "any" and i + 1 < len(items) and items[i + 1][0] == "lit":
                    out.extend(self._until(items[i + 1][1]))
                    i += 2
                    continue
                out.append(self.lexical(x))
                i += 1
            return out[0] if len(out) == 1 else ("seq", out)
        if k == "rep":
            return ("rep", self.lexical(e[1]), e[2], e[3])
        raise ValueError(e)

    @staticmethod
    def _until(term: str):
        """Any text up to and including the first occurrence of a one- or two-character terminator."""
        if len(term) == 1:
            return [("rep", ("cls", True, [(term, term)]), 0, None), ("lit", term)]
        if len(term) == 2:
            a, b = term
            # ( [^a] | a+ [^a b] )* a+ b
            body = ("alt", [("cls", True, [(a, a)]), ("seq", [("rep", ("lit", a), 1, None), ("cls", True, [(a, a), (b, b)])])])
            return [("rep", body, 0, None), ("rep", ("lit", a), 1, None), ("lit", b)]
        raise ValueError("a terminator of more than two characters: " + term)

    # ---- parser rules: tokens separated by whitespace
    def parser(self, e, prev_word: bool, lead: bool):
        """The expression with its separators; `lead`: one goes before it (after what precedes,
        which may end with a word character when prev_word).  Returns (expr, may end with a word
        character, consumed anything for sure)."""
        k = e[0]
        if k in ("lit", "ref"):
            if k == "ref" and self.g.rules[e[1]][3]:
                return ("seq", []), prev_word
            sep = self._sep(prev_word, self.first_word(e), self.nullable(e)) if lead else None
            x = ("lit", e[1]) if k == "lit" else ("ref", self.names[e[1]])
            out = ("seq", [sep, x]) if sep else x
            return out, self.last_word(e) or (self.nullable(e) and prev_word)
        if k == "seq":
            out, w, first = [], prev_word, True
            for x in e[1]:
                y, w = self.parser(x, w, lead or not first)
                first = False
                if y != ("seq", []):
                    out.append(y)
            return (out[0] if len(out) == 1 else ("seq", out)), w
        if k == "alt":
            alts, w = [], False
            for x in e[1]:
                y, wx = self.parser(x, prev_word, lead)
                alts.append(y)
                w = w or wx
            return ("alt", alts), w
        if k == "rep":
            first, w1 = self.parser(e[1], prev_word, lead)
            if e[3] == 1:
                return ("rep", first, e[2], 1), w1 or prev_word
            # later iterations follow the body itself (and what preceded, if the body can be empty)
            later_prev = self.last_word(e[1]) or (self.nullable(e[1]) and prev_word)
            again, w2 = self.parser(e[1], later_prev, True)
            if again == first:
                return ("rep", first, e[2], e[3]), w1 or w2 or prev_word
            unrolled = ("seq", [first, ("rep", again, max(e[2] - 1, 0), None)])
            return (unrolled if e[2] >= 1 else ("rep", unrolled, 0, 1)), w1 or w2 or prev_word
        raise ValueError(e)

    @staticmethod
    def _sep(prev_word: bool, next_word: bool, nullable: bool):
        return ("ref", "sp") if prev_word and next_word and not nullable else ("ref", "ws")

    def rules(self) -> dict[str, gbnf.Rule]:
        out: dict[str, gbnf.Rule] = {}
        for n in self.g.order:
            e, lexer, fragment, skip = self.g.rules[n]
            if skip:
                continue
            if lexer:
                expr = self.lexical(e)
            else:
                expr = self._left_recursion(n, e)
                expr, _ = self.parser(expr, False, False)
                if n == "specification":
                    expr = ("seq", [("ref", "ws"), expr, ("ref", "ws")])
            out[self.names[n]] = gbnf.Rule(self.names[n], _simplify(expr))
        # whitespace and comments: the skipped lexer rules
        # (a one-or-more inside the zero-or-more is one: the grammar stays unambiguous)
        skipped = [self.lexical(self.g.rules[n][0]) for n in self.skip]
        skipped = [x[1] if x[0] == "rep" and x[2] == 1 and x[3] is None else x for x in skipped]
        out["ws"] = gbnf.Rule("ws", ("rep", ("alt", skipped), 0, None))
        out["sp"] = gbnf.Rule("sp", ("seq", [("alt", skipped), ("ref", "ws")]))
        for r in out.values():
            r.expr = _simplify(r.expr)
        return out

    def _left_recursion(self, n, e):
        """A ::= A α | β  becomes  A ::= β α*  (direct left recursion)."""
        alts = e[1] if e[0] == "alt" else [e]
        rec, base = [], []
        for a in alts:
            items = a[1] if a[0] == "seq" else [a]
            if items and items[0] == ("ref", n):
                rec.append(("seq", items[1:]) if len(items) > 2 else items[1])
            else:
                base.append(a)
        if not rec:
            return e
        b = base[0] if len(base) == 1 else ("alt", base)
        r = rec[0] if len(rec) == 1 else ("alt", rec)
        return ("seq", [b, ("rep", r, 0, None)])


def _simplify(e):
    k = e[0]
    if k == "seq":
        items = []
        for x in e[1]:
            x = _simplify(x)
            if x == ("seq", []) or x is None:
                continue
            if x[0] == "seq":
                items.extend(x[1])
            else:
                items.append(x)
        # ws ws -> ws ; ws sp / sp ws -> sp
        merged = []
        for x in items:
            if merged and x[0] == "ref" and merged[-1][0] == "ref" and {x[1], merged[-1][1]} <= {"ws", "sp"}:
                merged[-1] = ("ref", "sp") if "sp" in (x[1], merged[-1][1]) else ("ref", "ws")
                continue
            merged.append(x)
        return merged[0] if len(merged) == 1 else ("seq", merged)
    if k == "alt":
        return ("alt", [_simplify(x) for x in e[1]])
    if k == "rep":
        return ("rep", _simplify(e[1]), e[2], e[3])
    return e


# ---------------------------------------------------------------- the annotations


def read_annotations(path: Path) -> dict[str, dict[str, list[str]]]:
    """## `rule` headings; bullets: @nl; ```orch blocks: @example; the first paragraph: @doc."""
    out: dict[str, dict[str, list[str]]] = {}
    ask: list[str] = []
    if not path.exists():
        return out
    cur = None
    lines = path.read_text(encoding="utf-8").split("\n")
    i = 0
    para: list[str] = []

    def flush():
        if cur is not None and para and not out[cur]["doc"]:
            out[cur]["doc"].append(" ".join(x.strip() for x in para))
        para.clear()

    while i < len(lines):
        line = lines[i]
        m = re.match(r"^##\s+`([a-z0-9-]+)`", line)
        if m:
            flush()
            cur = m.group(1)
            out.setdefault(cur, {"nl": [], "example": [], "doc": [], "ask": []})
        elif cur is None:
            pass
        elif line.startswith("```"):
            flush()
            block = []
            i += 1
            while i < len(lines) and not lines[i].startswith("```"):
                block.append(lines[i])
                i += 1
            out[cur]["example"].append("\n".join(block).strip())
            out[cur]["ask"].append(" ".join(ask))
            ask.clear()
        elif line.startswith(">"):
            flush()
            ask.append(line[1:].strip())
        elif re.match(r"^\s*[-*]\s+", line):
            flush()
            out[cur]["nl"].append(re.sub(r"^\s*[-*]\s+", "", line).strip())
        elif line.strip():
            para.append(line)
        else:
            flush()
        i += 1
    flush()
    return out


def build() -> str:
    g = G4(G4_FILE.read_text(encoding="utf-8"))
    rules = Translator(g).rules()
    notes = read_annotations(NL)
    unknown = sorted(set(notes) - set(rules))
    if unknown:
        raise SystemExit(f"{NL.name}: annotations of rules that do not exist: {', '.join(unknown)}")
    lines = [
        "# The orchestration language, in GBNF (llama.cpp, XGrammar, Outlines), with natural-language annotations.",
        "# Generated from grammar/Orchestration.g4 and grammar/orchestration.nl.md by tools/nl2orch/g4_to_gbnf.py:",
        "# do not edit; edit those and run it.  # @nl: how a user says it; # @ask: a request, # @example: its answer (\\n: a new line).",
        "",
    ]
    for name, r in rules.items():
        n = notes.get(name, {})
        for d in n.get("doc", []):
            lines.append(f"# @doc: {d}")
        for x in n.get("nl", []):
            lines.append(f"# @nl: {x}")
        for q, x in zip(n.get("ask", []), n.get("example", [])):
            if q:
                lines.append(f"# @ask: {q}")
            lines.append("# @example: " + x.replace("\n", "\\n"))
        lines.append(r.text())
        if n:
            lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true", help="fail if grammar/orchestration.gbnf is not up to date")
    ap.add_argument("--out", default=str(OUT))
    a = ap.parse_args()
    text = build()
    if a.check:
        if not Path(a.out).exists() or Path(a.out).read_text(encoding="utf-8") != text:
            print(f"{a.out} is not up to date: run python3 tools/nl2orch/g4_to_gbnf.py", file=sys.stderr)
            sys.exit(1)
        print(f"{a.out}: up to date")
        return
    Path(a.out).write_text(text, encoding="utf-8")
    print(f"wrote {a.out}")


if __name__ == "__main__":
    main()
