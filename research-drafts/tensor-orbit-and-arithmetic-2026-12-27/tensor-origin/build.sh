#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
latexmk -pdf -outdir=.build -interaction=nonstopmode -halt-on-error -file-line-error Tensor-Origin.tex
if grep -Eq 'LaTeX Warning: (Reference|Citation)|There were undefined|There were multiply-defined|Overfull' .build/Tensor-Origin.log; then
  grep -E 'Warning:|Overfull' .build/Tensor-Origin.log
  exit 1
fi
cp .build/Tensor-Origin.pdf .
