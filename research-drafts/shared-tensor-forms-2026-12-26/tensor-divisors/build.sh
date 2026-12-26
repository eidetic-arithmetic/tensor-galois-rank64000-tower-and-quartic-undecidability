#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for f in Tensor-Divisors; do
  latexmk -pdf -outdir=.build -interaction=nonstopmode -halt-on-error "$f.tex"
  cp ".build/$f.pdf" .
done
