#!/bin/bash
# run_one.sh EX P [TIMELIMIT_SEC=600] [BMAX=6]
# One example, one M2 process, hard limits on wall time and on memory (QH_MAXRSS_MB, default 6000).
# Log: results/qh_tests/EX.pP.log (M2 output followed by the counts and the verdict of qh_count.py).
cd "$(dirname "$0")/../.."
EX=$1; P=$2; TL=${3:-600}; BM=${4:-6}; MAXRSS=${QH_MAXRSS_MB:-6000}
mkdir -p results/qh_tests
LOG=results/qh_tests/$EX.p$P.log
QH_EX=$EX QH_P=$P QH_BMAX=$BM bash scripts/qh_tests/limit.sh "$TL" "$MAXRSS" "$LOG" M2 --script scripts/qh_tests/qh_run.m2
python3 scripts/qh_tests/qh_count.py "$LOG" > "$LOG.count" 2>&1
cat "$LOG.count" >> "$LOG"; rm -f "$LOG.count"
grep -E "^(VERDICT|STATUS)" "$LOG"; grep "^ROW" "$LOG" | tail -1
