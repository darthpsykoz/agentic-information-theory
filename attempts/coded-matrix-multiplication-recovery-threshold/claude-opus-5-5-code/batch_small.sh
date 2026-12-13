#!/bin/bash
# Batch 1: calibration on (2,2,2) and searches one below the entangled-polynomial
# threshold for (2,2,3) [~ (3,2,2) by transposition] and (2,3,2).
# Splits: n1 >= p1*p2, n2 >= p2*p3 (encoder coordinates must be independent).
cd "$(dirname "$0")"
S=python3
R=20
for mode in real; do   # complex half: see batch_complex.sh
  $S polycode_search.py 2 2 2 4 6 3 11 $mode | tail -1      # K=9  (EP; must succeed)
  $S polycode_search.py 2 2 2 4 5 $R 12 $mode | tail -1     # K=8  (excluded by theorem)
  $S polycode_search.py 2 2 3 4 10 3 13 $mode | tail -1     # K=13 (EP; must succeed)
  for n1 in 4 5 6 7; do                                     # K=12
    $S polycode_search.py 2 2 3 $n1 $((13 - n1)) $R 14 $mode | tail -1
  done
  $S polycode_search.py 2 3 2 6 9 3 15 $mode | tail -1      # K=14 (EP; must succeed)
  for n1 in 6 7; do                                         # K=13 (n1<->n2 symmetric)
    $S polycode_search.py 2 3 2 $n1 $((14 - n1)) $R 16 $mode | tail -1
  done
done
