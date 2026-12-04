#!/usr/bin/env python3
"""Numbered references for the documentation, in the manner of al-folio.

A page cites with [@key] or [@key1; @key2]. This script numbers the works a page cites by
the order of its References (alphabetical by authors, then year), turns each citation into
links such as [[3](#ref-key)], and rewrites the page's last section, "## References", with
the full entries in the ACM reference format, each anchored at #ref-key. Rendered citations
keep their keys, so running the script again renumbers them after any edit.

    python3 tools/docs/references.py            # render README.md and docs/**/*.md
    python3 tools/docs/references.py --check    # exit 1 if a page is not up to date
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from bibliography import ENTRIES  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
KEY = r"[A-Za-z0-9_-]+"
SOURCE = re.compile(rf"\[@{KEY}(?:;\s*@{KEY})*\]")
RENDERED = re.compile(rf"\[\[\d+\]\(#ref-{KEY}\)(?:, \[\d+\]\(#ref-{KEY}\))*\]")
HEADING = "## References"


def pages():
    yield ROOT / "README.md"
    yield from sorted((ROOT / "docs").rglob("*.md"))


def keys_of(citation):
    if citation.startswith("[@"):
        return re.findall(rf"@({KEY})", citation)
    return re.findall(rf"#ref-({KEY})", citation)


def split_code(text):
    """Split into (is_code, chunk): citations are not rewritten inside fenced or inline code."""
    out, pos = [], 0
    for m in re.finditer(r"```.*?```|`[^`\n]*`", text, re.S):
        out.append((False, text[pos:m.start()]))
        out.append((True, m.group(0)))
        pos = m.end()
    out.append((False, text[pos:]))
    return out


def render(text, path):
    # standard-readme keeps "## License" last: the References go just before it.
    text, lsep, license_ = text.partition("\n## License\n")
    if lsep:
        out = render(text.rstrip("\n") + "\n", path)
        return out.rstrip("\n") + "\n" + lsep + license_
    body, sep, _ = text.partition("\n" + HEADING + "\n")
    if not sep and text.startswith(HEADING + "\n"):
        body = ""
    chunks = split_code(body)
    cited = []
    for code, chunk in chunks:
        if code:
            continue
        for m in re.finditer(f"{SOURCE.pattern}|{RENDERED.pattern}", chunk):
            for k in keys_of(m.group(0)):
                if k not in ENTRIES:
                    raise SystemExit(f"{path.relative_to(ROOT)}: unknown reference {k}")
                if k not in cited:
                    cited.append(k)
    if not cited:
        if sep:
            raise SystemExit(f"{path.relative_to(ROOT)}: a References section but no citation")
        return text
    order = sorted(cited, key=lambda k: (ENTRIES[k][0], k))
    number = {k: i + 1 for i, k in enumerate(order)}

    def cite(m):
        ks = sorted(dict.fromkeys(keys_of(m.group(0))), key=number.get)
        return "[" + ", ".join(f"[{number[k]}](#ref-{k})" for k in ks) + "]"

    pattern = re.compile(f"{SOURCE.pattern}|{RENDERED.pattern}")
    body = "".join(c if code else pattern.sub(cite, c) for code, c in chunks)
    refs = "\n\n".join(f'<a id="ref-{k}"></a>\\[{number[k]}\\] {ENTRIES[k][1]}' for k in order)
    return body.rstrip("\n") + "\n\n" + HEADING + "\n\n" + refs + "\n"


def main():
    check = "--check" in sys.argv[1:]
    stale = []
    for path in pages():
        old = path.read_text(encoding="utf-8")
        new = render(old, path)
        if new != old:
            stale.append(path.relative_to(ROOT))
            if not check:
                path.write_text(new, encoding="utf-8")
    if check and stale:
        print("references not up to date (run tools/docs/references.py):")
        for p in stale:
            print("  ", p)
        return 1
    if not check:
        for p in stale:
            print("rendered", p)
    return 0


if __name__ == "__main__":
    sys.exit(main())
