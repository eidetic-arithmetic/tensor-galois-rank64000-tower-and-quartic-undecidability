#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
for f in Tensor-Forms Tensor-Localization Tensor-Powers Tensor-Genus Tensor-Action Tensor-Degrees Tensor-Orbits Tensor-Traces Tensor-Lattices Tensor-Spectra Tensor-Filters Tensor-Bounds Tensor-Connected Tensor-Comparisons Tensor-Realization; do
  latexmk -pdf -outdir=.build -interaction=nonstopmode -halt-on-error "$f.tex"
  cp ".build/$f.pdf" .
done
