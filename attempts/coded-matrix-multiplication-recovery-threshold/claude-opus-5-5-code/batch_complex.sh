#!/bin/bash
# Batch 2 (complex unknowns, fewer restarts): replaces the complex half of
# batch_small.sh, which was stopped after its real half for time reasons.
cd "$(dirname "$0")"
R=3
python3 polycode_search.py 2 2 3 4 10 2 23 complex | tail -1      # K=13 (EP; must succeed)
python3 polycode_search.py 2 2 2 4 5 $R 22 complex | tail -1      # K=8
for n1 in 4 5 6 7; do                                             # K=12
  python3 polycode_search.py 2 2 3 $n1 $((13 - n1)) $R 24 complex | tail -1
done
