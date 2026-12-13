#!/bin/bash
# Reproduces the tables of 2026-12-12-claude-opus-5-5-dual-brackets.md.
# A mode args: m  lam0  xfac(=lam*xmax)  dx  tune_iters  final_iters
# T mode args: m  dx  iters  R1 R2 ...
# K mode args: alpha1 alpha2 ...
D=$(cd "$(dirname "$0")" && pwd)
S="$D/2026-12-12-claude-opus-5-5-dual_bounds.py"
python3 -I "$S" K 0.5 0.4 0.3 0.2 0.1 0.05 0.02 0.01 0.001 0.0001
python3 -I "$S" A 1.0 0.397 25 0.02 4000 200000
python3 -I "$S" A 1.0 0.397 25 0.01 4000 100000
python3 -I "$S" T 1.0 0.02 200000 4 6 8 10 12 14 16 18
python3 -I "$S" A 0.5 0.6   25 0.02 4000 200000
python3 -I "$S" A 2.0 0.3   25 0.02 4000 200000
python3 -I "$S" A 4.0 0.2   25 0.02 4000 200000
