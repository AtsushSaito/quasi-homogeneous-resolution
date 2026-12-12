#!/bin/sh
# T030: run every reembed_* computation; one process per case, with a time limit (a timeout is "not computed").
# usage (from the repository root):  sh scripts/reembed_run.sh [curve|surf|all|surfnewton]
#   surfnewton: only step (c) with the Newton-product fan, for the surfaces where "surf" hit its limit
#   (2026-12-09: i = 1, 3, 4 with TIMEOUT=1500); logs surf_<i>_newton.log, limit NEWTON_TIMEOUT (default 3000 s).
# logs: results/reembed/
cd "$(dirname "$0")/.." || exit 1
what=${1:-all}
T=${TIMEOUT:-1800}
mkdir -p results/reembed
if [ "$what" = curve ] || [ "$what" = all ]; then
  for a in 5 6; do for p in 0 2 3 5; do
    out=results/reembed/curve_p${p}_a${a}.log
    timeout "$T" M2 --script scripts/reembed_curve.m2 -- p=$p a=$a > "$out" 2>&1 || echo "NOT-COMPUTED (exit $?, limit ${T}s)" >> "$out"
  done; done
fi
if [ "$what" = surf ] || [ "$what" = all ]; then
  for i in 0 1 2 3 4 5; do
    out=results/reembed/surf_${i}.log
    timeout "$T" M2 --script scripts/reembed_surf.m2 -- i=$i > "$out" 2>&1 || echo "NOT-COMPUTED (exit $?, limit ${T}s)" >> "$out"
  done
fi
if [ "$what" = surfnewton ]; then
  NT=${NEWTON_TIMEOUT:-3000}
  for i in ${SURFS:-1 3 4}; do
    out=results/reembed/surf_${i}_newton.log
    timeout "$NT" M2 --script scripts/reembed_surf_newton.m2 -- i=$i > "$out" 2>&1 || echo "NOT-COMPUTED (exit $?, limit ${NT}s)" >> "$out"
  done
fi
