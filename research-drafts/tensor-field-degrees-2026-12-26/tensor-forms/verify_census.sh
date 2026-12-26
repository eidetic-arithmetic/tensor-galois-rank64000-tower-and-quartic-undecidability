#!/bin/sh
# Full subgroup classification. Needs Python 3.11+ and GAP with SmallGrp,
# PrimGrp and TransGrp. To use a local installation set GAP=/path/to/gap.
set -eu
cd "$(dirname "$0")"
mkdir -p .build
capped() {
    if command -v leancap-run >/dev/null 2>&1; then
        leancap-run "$@"
    else
        "$@"
    fi
}
capped python3 -B trace_groups.py
for check in small eight; do
    capped "${GAP:-gap}" -A -r -q -b -T "trace_$check.g" > ".build/trace-$check.txt"
    diff -u "trace-$check.txt" ".build/trace-$check.txt"
    cat ".build/trace-$check.txt"
done
