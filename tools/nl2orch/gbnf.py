"""GBNF: the grammars of llama.cpp (and XGrammar, Outlines), with natural-language annotations.

A GBNF grammar is a set of rules `name ::= alternatives`, over characters: literals "…", classes
[a-z] and [^…], references, groups ( … ), and ? * +.  The annotations are comments:

    # @nl: Declare a variable {name} of type {type}        an intent, as a user would say it
    # @ask: The stock goes from 0 to 100, starting at 10.  the request the next example answers
    # @example: var stock : INTEGER = 10 in [0, 100];      an instance of the rule

which a generator ignores and the data preparation (prepare_data.py) reads.

This module parses a GBNF file into rules (`parse`), prints them back (`Rule.text`), reads the
annotations (`annotations`), and recognises a text from any rule (`Recogniser`): an Earley
recogniser whose terminals are the literals and classes, and in which every rule that is regular
(not recursive) is matched at once as a Python regular expression -- identifiers, numbers,
strings, whitespace -- so that whole specifications are checked in a fraction of a second.

GNU GPL v3 or later (see COPYING).
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field

# ---------------------------------------------------------------- the grammar

# expressions: ("lit", str) ("cls", negated, [(lo, hi)]) ("ref", name) ("seq", [e]) ("alt", [e])
# ("rep", e, min, max)   (max None: unbounded)
Expr = tuple


@dataclass
class Rule:
    name: str
    expr: Expr
    nl: list[str] = field(default_factory=list)
    examples: list[str] = field(default_factory=list)
    doc: list[str] = field(default_factory=list)
    asks: list[str] = field(default_factory=list)  # per example: the request it answers ("" if none)

    def text(self) -> str:
        return f"{self.name} ::= {show(self.expr, top=True)}"


def _esc_lit(s: str) -> str:
    out = []
    for c in s:
        if c == "\\":
            out.append("\\\\")
        elif c == '"':
            out.append('\\"')
        elif c == "\n":
            out.append("\\n")
        elif c == "\r":
            out.append("\\r")
        elif c == "\t":
            out.append("\\t")
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def _esc_cls(c: str) -> str:
    return {"\\": "\\\\", "]": "\\]", "^": "\\^", "-": "\\-", "[": "\\[", "\n": "\\n", "\r": "\\r", "\t": "\\t"}.get(c, c)


def show(e: Expr, top: bool = False) -> str:
    k = e[0]
    if k == "lit":
        return _esc_lit(e[1])
    if k == "cls":
        body = "".join(_esc_cls(lo) if lo == hi else _esc_cls(lo) + "-" + _esc_cls(hi) for lo, hi in e[2])
        return "[" + ("^" if e[1] else "") + body + "]"
    if k == "ref":
        return e[1]
    if k == "seq":
        if not e[1]:
            return '""'
        return " ".join(show(x) if x[0] != "alt" else "(" + show(x, True) + ")" for x in e[1])
    if k == "alt":
        s = " | ".join(show(x, True) for x in e[1])
        return s if top else "(" + s + ")"
    if k == "rep":
        inner = show(e[1])
        if e[1][0] in ("seq", "alt") and not inner.startswith("("):
            inner = "(" + inner + ")"
        if e[1][0] == "seq" and len(e[1][1]) > 1 and not (inner.startswith("(") and inner.endswith(")") and _balanced(inner[1:-1])):
            inner = "(" + inner + ")"
        suffix = {(0, 1): "?", (0, None): "*", (1, None): "+"}.get((e[2], e[3]))
        if suffix is None:
            suffix = "{%d,%s}" % (e[2], "" if e[3] is None else e[3])
        return inner + suffix
    raise ValueError(e)


def _balanced(s: str) -> bool:
    depth, i, n = 0, 0, len(s)
    while i < n:
        c = s[i]
        if c == '"':
            i += 1
            while i < n and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
        elif c == "[":
            i += 1
            while i < n and s[i] != "]":
                i += 2 if s[i] == "\\" else 1
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth < 0:
                return False
        i += 1
    return depth == 0


# ---------------------------------------------------------------- parsing GBNF

_ESC = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "]": "]", "[": "[", "-": "-", "^": "^"}


class GbnfError(ValueError):
    pass


def parse(text: str) -> dict[str, Rule]:
    """The rules of a GBNF text, with their annotations (the @nl/@example/@doc comments right above)."""
    rules: dict[str, Rule] = {}
    pending: dict[str, list[str]] = {"nl": [], "example": [], "doc": [], "ask": []}
    ask = ""
    # a rule continues on the next lines while its parentheses are open
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        i += 1
        if not s:
            continue
        if s.startswith("#"):
            m = re.match(r"#\s*@(nl|example|doc|ask):\s?(.*)$", s)
            if m and m.group(1) == "ask":
                ask = m.group(2)
            elif m:
                pending[m.group(1)].append(m.group(2).replace("\\n", "\n") if m.group(1) == "example" else m.group(2))
                if m.group(1) == "example":
                    pending["ask"].append(ask)
                    ask = ""
            continue
        if "::=" not in s:
            raise GbnfError(f"line {i}: not a rule: {s}")
        name, body = s.split("::=", 1)
        name = name.strip()
        while not _balanced(_strip_comment(body)) and i < len(lines):
            body += "\n" + lines[i]
            i += 1
        p = _Parser(_strip_comment(body), name)
        rules[name] = Rule(name, p.parse(), pending["nl"], pending["example"], pending["doc"], pending["ask"])
        pending = {"nl": [], "example": [], "doc": [], "ask": []}
    return rules


def _strip_comment(body: str) -> str:
    out, i, n = [], 0, len(body)
    while i < n:
        c = body[i]
        if c == '"' or c == "[":
            close = '"' if c == '"' else "]"
            j = i + 1
            while j < n and body[j] != close:
                j += 2 if body[j] == "\\" else 1
            out.append(body[i : j + 1])
            i = j + 1
        elif c == "#":
            while i < n and body[i] != "\n":
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


class _Parser:
    def __init__(self, s: str, rule: str):
        self.s, self.i, self.rule = s, 0, rule

    def err(self, msg: str):
        raise GbnfError(f"rule {self.rule}, at {self.i}: {msg}: {self.s[self.i:self.i + 30]!r}")

    def space(self):
        while self.i < len(self.s) and self.s[self.i] in " \t\r\n":
            self.i += 1

    def parse(self) -> Expr:
        e = self.alt()
        self.space()
        if self.i != len(self.s):
            self.err("unexpected")
        return e

    def alt(self) -> Expr:
        alts = [self.seq()]
        self.space()
        while self.i < len(self.s) and self.s[self.i] == "|":
            self.i += 1
            alts.append(self.seq())
            self.space()
        return alts[0] if len(alts) == 1 else ("alt", alts)

    def seq(self) -> Expr:
        items = []
        while True:
            self.space()
            if self.i >= len(self.s) or self.s[self.i] in "|)":
                break
            items.append(self.postfix(self.atom()))
        return items[0] if len(items) == 1 else ("seq", items)

    def postfix(self, e: Expr) -> Expr:
        while self.i < len(self.s):
            c = self.s[self.i]
            if c == "?":
                e = ("rep", e, 0, 1)
            elif c == "*":
                e = ("rep", e, 0, None)
            elif c == "+":
                e = ("rep", e, 1, None)
            elif c == "{":
                m = re.match(r"\{(\d+)(,(\d*))?\}", self.s[self.i :])
                if not m:
                    self.err("bad repetition")
                lo = int(m.group(1))
                hi = lo if m.group(2) is None else (int(m.group(3)) if m.group(3) else None)
                e = ("rep", e, lo, hi)
                self.i += len(m.group(0)) - 1
            else:
                break
            self.i += 1
        return e

    def char(self, close: str) -> str:
        c = self.s[self.i]
        if c == "\\":
            self.i += 1
            d = self.s[self.i]
            self.i += 1
            if d == "x":
                v = int(self.s[self.i : self.i + 2], 16)
                self.i += 2
                return chr(v)
            if d == "u":
                v = int(self.s[self.i : self.i + 4], 16)
                self.i += 4
                return chr(v)
            return _ESC.get(d, d)
        self.i += 1
        return c

    def atom(self) -> Expr:
        c = self.s[self.i]
        if c == '"':
            self.i += 1
            out = []
            while self.s[self.i] != '"':
                out.append(self.char('"'))
            self.i += 1
            return ("lit", "".join(out))
        if c == "[":
            self.i += 1
            neg = self.s[self.i] == "^"
            if neg:
                self.i += 1
            ranges = []
            while self.s[self.i] != "]":
                lo = self.char("]")
                if self.s[self.i] == "-" and self.s[self.i + 1] != "]":
                    self.i += 1
                    hi = self.char("]")
                else:
                    hi = lo
                ranges.append((lo, hi))
            self.i += 1
            return ("cls", neg, ranges)
        if c == "(":
            self.i += 1
            e = self.alt()
            self.space()
            if self.i >= len(self.s) or self.s[self.i] != ")":
                self.err("')' expected")
            self.i += 1
            return e if e[0] != "seq" else ("seq", e[1])
        if c == ".":
            self.i += 1
            return ("cls", True, [])
        m = re.match(r"[a-zA-Z0-9-]+", self.s[self.i :])
        if not m:
            self.err("unexpected")
        self.i += len(m.group(0))
        return ("ref", m.group(0))


def annotations(rules: dict[str, Rule]) -> list[Rule]:
    """The annotated rules, in order."""
    return [r for r in rules.values() if r.nl or r.examples or r.doc]


def clean(rules: dict[str, Rule]) -> str:
    """The grammar without annotations: what a constrained generator is given."""
    return "\n".join(r.text() for r in rules.values()) + "\n"


# ---------------------------------------------------------------- recognising

def _refs(e: Expr, out: set):
    k = e[0]
    if k == "ref":
        out.add(e[1])
    elif k in ("seq", "alt"):
        for x in e[1]:
            _refs(x, out)
    elif k == "rep":
        _refs(e[1], out)


def _cls_regex(e: Expr) -> str:
    if e[1] and not e[2]:
        return r"[\s\S]"
    body = "".join(re.escape(lo) if lo == hi else re.escape(lo) + "-" + re.escape(hi) for lo, hi in e[2])
    return "[" + ("^" if e[1] else "") + body + "]"


class Recogniser:
    """An Earley recogniser of a GBNF grammar, from any rule.  The regular rules (that refer to no
    rule that refers back to them) are compiled to regular expressions and scanned at once,
    greedily and atomically, as a lexer would: that is how the grammar is meant (an identifier
    is followed by something that is not part of an identifier)."""

    def __init__(self, rules: dict[str, Rule], lexical: set[str] | None = None):
        self.rules = rules
        self.regex: dict[str, re.Pattern] = {}
        for name in lexical if lexical is not None else self._regular():
            src = self._to_regex(rules[name].expr, set())
            if src is not None:
                self.regex[name] = re.compile(src)
        # productions: each rule's expression, flattened into alternatives of symbol sequences;
        # groups and repetitions become fresh rules
        self.prods: dict[str, list[list]] = {}
        self._n = 0
        for name, r in rules.items():
            if name not in self.regex:
                self.prods[name] = self._alts(r.expr)

    def _regular(self) -> set[str]:
        deps = {}
        for n, r in self.rules.items():
            s: set = set()
            _refs(r.expr, s)
            deps[n] = s
        regular, changed = set(), True
        while changed:
            changed = False
            for n, d in deps.items():
                if n not in regular and all(x in regular for x in d):
                    regular.add(n)
                    changed = True
        return regular

    def _to_regex(self, e: Expr, seen: set) -> str | None:
        k = e[0]
        if k == "lit":
            return re.escape(e[1])
        if k == "cls":
            return _cls_regex(e)
        if k == "ref":
            if e[1] in seen:
                return None
            sub = self._to_regex(self.rules[e[1]].expr, seen | {e[1]})
            return None if sub is None else "(?:" + sub + ")"
        if k == "seq":
            parts = [self._to_regex(x, seen) for x in e[1]]
            return None if any(p is None for p in parts) else "".join(parts)
        if k == "alt":
            parts = [self._to_regex(x, seen) for x in e[1]]
            return None if any(p is None for p in parts) else "(?:" + "|".join(parts) + ")"
        if k == "rep":
            p = self._to_regex(e[1], seen)
            if p is None:
                return None
            q = {(0, 1): "?", (0, None): "*", (1, None): "+"}.get((e[2], e[3]), "{%d,%s}" % (e[2], "" if e[3] is None else e[3]))
            # possessive-like: greedy, and the recogniser takes the longest match only
            return "(?:" + p + ")" + q
        raise ValueError(e)

    def _fresh(self, alts: list[list]) -> str:
        self._n += 1
        name = f"_g{self._n}"
        self.prods[name] = alts
        return name

    def _alts(self, e: Expr) -> list[list]:
        if e[0] == "alt":
            return [self._seq(x) for x in e[1]]
        return [self._seq(e)]

    def _seq(self, e: Expr) -> list:
        items = e[1] if e[0] == "seq" else [e]
        return [self._sym(x) for x in items]

    def _sym(self, e: Expr):
        k = e[0]
        if k in ("lit", "cls"):
            return e
        if k == "ref":
            return e[1]
        if k in ("seq", "alt"):
            return self._fresh(self._alts(e))
        if k == "rep":
            body = self._sym(e[1])
            lo, hi = e[2], e[3]
            if (lo, hi) == (0, 1):
                return self._fresh([[], [body]])
            if hi is None:
                star = self._fresh([])
                self.prods[star] = [[], [body, star]]
                if lo == 0:
                    return star
                return self._fresh([[body] * lo + [star]])
            return self._fresh([[body] * n for n in range(lo, hi + 1)])
        raise ValueError(e)

    # Earley, with the regular rules as atomic tokens
    def accepts(self, text: str, start: str = "root") -> bool:
        return self.longest(text, start) == len(text)

    def longest(self, text: str, start: str = "root") -> int:
        """The longest prefix of the text derived from the rule (-1: none).  `self.farthest` is
        then the farthest position any derivation reached: where an error is."""
        n = len(text)
        self.farthest = 0
        if start in self.regex:
            m = self.regex[start].match(text)
            self.farthest = m.end() if m else 0
            return m.end() if m else -1
        items: list[set] = [set() for _ in range(n + 1)]
        waiting: list[dict] = [dict() for _ in range(n + 1)]  # symbol -> the items expecting it there
        best = -1
        prods = self.prods

        def add(i, item, agenda):
            if item not in items[i]:
                items[i].add(item)
                if agenda is not None:
                    agenda.append(item)

        for a in range(len(prods[start])):
            items[0].add((start, a, 0, 0))
        for i in range(n + 1):
            if not items[i]:
                continue
            self.farthest = i
            agenda = list(items[i])
            nulled: set = set()
            while agenda:
                item = agenda.pop()
                lhs, a, dot, origin = item
                rhs = prods[lhs][a]
                if dot == len(rhs):
                    if lhs == start and origin == 0:
                        best = max(best, i)
                    if origin == i:
                        nulled.add(lhs)
                    for l2, a2, d2, o2 in list(waiting[origin].get(lhs, ())):
                        add(i, (l2, a2, d2 + 1, o2), agenda)
                    continue
                sym = rhs[dot]
                nxt = (lhs, a, dot + 1, origin)
                if isinstance(sym, str):
                    if sym in self.regex:
                        m = self.regex[sym].match(text, i)
                        if m:
                            j = m.end()
                            add(j, nxt, agenda if j == i else None)
                        continue
                    w = waiting[i].setdefault(sym, [])
                    w.append(item)
                    if len(w) == 1:
                        for b in range(len(prods[sym])):
                            add(i, (sym, b, 0, i), agenda)
                    if sym in nulled:
                        add(i, nxt, agenda)
                    continue
                if sym[0] == "lit":
                    if text.startswith(sym[1], i):
                        j = i + len(sym[1])
                        add(j, nxt, agenda if j == i else None)
                    continue
                if i < n:
                    c = text[i]
                    if any(lo <= c <= hi for lo, hi in sym[2]) != sym[1]:
                        add(i + 1, nxt, None)
        return best
