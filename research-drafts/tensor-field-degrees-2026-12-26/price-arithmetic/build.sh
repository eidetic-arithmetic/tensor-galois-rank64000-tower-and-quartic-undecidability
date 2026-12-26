#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for f in Whole-Prices; do
  latexmk -pdf -outdir=.build -interaction=nonstopmode -halt-on-error "$f.tex"
  cp ".build/$f.pdf" .
done
