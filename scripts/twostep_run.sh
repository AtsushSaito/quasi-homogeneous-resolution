#!/bin/sh
# T028: two-step weighted blow-up example; one process per case, with a time limit.
# usage (from the repository root):  sh scripts/twostep_run.sh
# logs: results/twostep/
cd "$(dirname "$0")/.." || exit 1
T=${TIMEOUT:-600}
mkdir -p results/twostep
for a in 5 6; do for p in 0 2 3 5; do
  out=results/twostep/twostep_p${p}_a${a}.log
  timeout "$T" M2 --script scripts/twostep_curve.m2 -- p=$p a=$a > "$out" 2>&1 || echo "NOT-COMPUTED (exit $?, limit ${T}s)" >> "$out"
done; done
