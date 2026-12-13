#!/bin/bash
# exact independent cross-check with the integer branch-and-bound solver, 300 s cap per instance
for job in "3 2 0" "4 2 0" "5 2 0" "6 2 0" "7 2 0" "3 2 1" "4 2 1" "5 2 1" "6 2 1" "7 2 1" "8 2 1" \
           "4 3 0" "5 3 0" "6 3 0" "7 3 0" "8 3 0" "9 3 0" "4 3 1" "5 3 1" "6 3 1" "7 3 1" "8 3 1" "9 3 1" \
           "5 4 0" "6 4 0" "7 4 0" "8 4 0" "9 4 0" "10 4 0" "5 4 1" "6 4 1" "7 4 1" "8 4 1" "9 4 1" "10 4 1"; do
  perl -e 'alarm shift; exec @ARGV' 300 ./mis $job | cut -c1-90 || echo "$job TIMEOUT"
done
