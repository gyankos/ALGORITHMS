#!/bin/sh
# formallogic -- conformance of the orchestration grammar: generate the parser
# with the ANTLR 4 tool, compile it with the Java runtime, and parse every
# example specification (no syntax error allowed), plus one bad specification
# (an error required).  The C++ parser (src/spec/parser.cpp) follows the same
# rules; spec_tests checks it on the same files.
# GNU GPL v3 or later (see COPYING).
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
J=/usr/share/java
CP="$J/antlr4-4.9.2.jar:$J/antlr4-runtime-4.9.2.jar:$J/antlr3-runtime.jar:$J/stringtemplate4.jar:$J/treelayout.jar:$J/icu4j.jar:$J/javax.json.jar"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root/grammar/Orchestration.g4" "$work/"
(cd "$work" && java -cp "$CP" org.antlr.v4.Tool Orchestration.g4 && javac -nowarn -cp "$CP" Orchestration*.java) 2>&1 | grep -v "^Picked up" || true
status=0
# the files with @inject "file": their expansion (orchestrate --expand), as the parser reads them
orch=""
for o in "$ORCHESTRATE" "$root/build/orchestrate" "$root/build-rel/orchestrate"; do
    if [ -n "$o" ] && [ -x "$o" ] && "$o" "$root/examples/specs/records.orch" --expand >/dev/null 2>&1; then orch="$o"; break; fi
done
if [ -n "$orch" ]; then
    for f in "$root"/examples/specs/*/*.orch; do
        grep -q '@inject' "$f" || continue
        mkdir -p "$work/expanded"
        "$orch" "$f" --expand > "$work/expanded/$(basename "$f")"
    done
fi
for f in "$root"/examples/specs/*.orch "$root"/examples/guide/*.orch "$work"/expanded/*.orch; do
    [ -f "$f" ] || continue
    errs=$(cd "$work" && java -cp "$CP:." org.antlr.v4.gui.TestRig Orchestration specification "$f" 2>&1 >/dev/null | grep -v "^Picked up" || true)
    if [ -n "$errs" ]; then
        echo "FAIL $f"; echo "$errs"; status=1
    else
        echo "ok   $f"
    fi
done
printf 'architecture Bad;\nlocation L { var call : INTEGER; }\n' > "$work/bad.orch"
errs=$(cd "$work" && java -cp "$CP:." org.antlr.v4.gui.TestRig Orchestration specification "$work/bad.orch" 2>&1 >/dev/null | grep -v "^Picked up" || true)
if [ -z "$errs" ]; then echo "FAIL: a keyword accepted as an identifier"; status=1; else echo "ok   a keyword is not an identifier"; fi
exit $status
