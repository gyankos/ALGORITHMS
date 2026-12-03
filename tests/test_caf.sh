#!/bin/sh
# formallogic -- "Generate CAF (C++)": for each specification in examples/specs, the generated C++
# project must build, and its clients must answer as the simulation (orchestrate) does, within
# their CerCo bounds.
# GNU GPL v3 or later (see COPYING).
#
# usage: test_caf.sh ORCHESTRATE EXAMPLES_DIR [WORK_DIR]
#   CAF=submodule    also build the actors and run the terminal through them, with CAF built once
#                    from formallogic's submodule (submodules/actor-framework) and installed in WORK_DIR
#   CAF=subdir       the same, each project building the CAF of its own caf/ subdirectory (slow)
#   CAF_ROOT=prefix  the same, with an installed CAF
#   (none of these)  the project's local variant: the same generated code, no actors
#   ONLY=name        a single specification
set -eu
orchestrate=$1
examples=$2
work=${3:-${TMPDIR:-/tmp}/formallogic-caf-test}
jobs=${JOBS:-2}
mkdir -p "$work"
here=$(cd "$(dirname "$0")/.." && pwd)
if [ "${CAF:-}" = submodule ] && [ -z "${CAF_ROOT:-}" ]; then
    CAF_ROOT="$work/caf-install"
    if [ ! -f "$CAF_ROOT/lib/cmake/CAF/CAFConfig.cmake" ]; then
        echo "building CAF from $here/submodules/actor-framework"
        cmake -S "$here/submodules/actor-framework" -B "$work/caf-build" -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX="$CAF_ROOT" \
            -DCAF_ENABLE_EXAMPLES=OFF -DCAF_ENABLE_TESTING=OFF -DCAF_ENABLE_NET_MODULE=OFF -DCAF_ENABLE_OPENSSL_MODULE=OFF > "$work/caf.log" 2>&1 &&
            cmake --build "$work/caf-build" -j "$jobs" >> "$work/caf.log" 2>&1 && cmake --install "$work/caf-build" >> "$work/caf.log" 2>&1 ||
            { echo "FAIL: CAF does not build (see $work/caf.log)"; exit 1; }
    fi
fi
fail=0
total=0
for spec in "$examples"/*.orch "$examples"/*/*.orch; do
    name=$(basename "$spec" .orch)
    [ -n "${ONLY:-}" ] && [ "$ONLY" != "$name" ] && continue
    # (the injected fragments are not architectures)
    grep -q '^architecture' "$spec" || continue
    total=$((total + 1))
    dir="$work/$name"
    rm -rf "$dir"
    if ! "$orchestrate" "$spec" --caf "$dir" > "$work/$name.report" 2>&1; then
        # (not certified is fine, as long as the project was written)
        [ -f "$dir/CMakeLists.txt" ] || { echo "FAIL $name: no project generated"; tail -3 "$work/$name.report"; fail=1; continue; }
    fi
    project=$(sed -n 's/^project(\([A-Za-z_0-9]*\) .*/\1/p' "$dir/CMakeLists.txt")
    if [ -n "${CAF_ROOT:-}" ]; then
        flags="-D${project}_SYSTEM_CAF=ON -DCMAKE_PREFIX_PATH=$CAF_ROOT"
        bin="$dir/build/$project"
    elif [ "${CAF:-}" = subdir ]; then
        flags=""
        bin="$dir/build/$project"
    else
        flags="-D${project}_WITH_CAF=OFF"
        bin="$dir/build/${project}_local"
    fi
    if ! { cmake -S "$dir" -B "$dir/build" $flags > "$work/$name.build" 2>&1 && cmake --build "$dir/build" -j "$jobs" >> "$work/$name.build" 2>&1; }; then
        echo "FAIL $name: the project does not build"
        grep -m5 error "$work/$name.build" || tail -5 "$work/$name.build"
        fail=1
        continue
    fi
    out=$(cd "$dir/build" && printf 'check\n' | "$bin")
    summary=$(printf '%s\n' "$out" | tail -1)
    n=$(printf '%s\n' "$summary" | sed -n 's/^check: \([0-9]*\) of \([0-9]*\) .*/\1 \2/p')
    same=${n% *}
    all=${n#* }
    if [ -z "$n" ] || [ "$same" != "$all" ] || [ "$all" = 0 ]; then
        echo "FAIL $name: $summary"
        printf '%s\n' "$out"
        fail=1
        continue
    fi
    # every client within its prediction, every simulated answer list non-empty
    clients=$(cd "$dir/build" && printf 'list\n' | "$bin" | sed -n 's/^  client \([A-Za-z_0-9]*\) .*/\1/p')
    for c in $clients; do
        line=$(cd "$dir/build" && printf '%s\n' "$c" | "$bin")
        if printf '%s\n' "$line" | grep -q 'above the prediction\|runtime errors: [0-9]'; then
            echo "FAIL $name: client $c"
            printf '%s\n' "$line"
            fail=1
        fi
    done
    if grep -q '{"[A-Za-z_0-9]*", {}}' "$dir/src/architecture.cpp"; then
        echo "FAIL $name: a client without simulated answers"
        fail=1
    fi
    echo "ok   $name: $summary"
done
[ "$total" -gt 0 ] || { echo "no specification in $examples"; exit 1; }
exit $fail
