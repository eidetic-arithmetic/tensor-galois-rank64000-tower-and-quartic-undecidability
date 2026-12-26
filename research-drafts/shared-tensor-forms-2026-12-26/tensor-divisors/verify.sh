#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
leancap-run python3 -B check_divisors.py > .build/checks.txt
diff -u checks.txt .build/checks.txt
lean -o .build/SliceLaw.olean SliceLaw.lean
LEAN_PATH="$PWD/.build${LEAN_PATH:+:$LEAN_PATH}" leanchecker --fresh SliceLaw
