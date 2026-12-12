#!/bin/bash
# ratc_review_run2.sh EX [BMAX] [TIMELIMIT_SEC]      (several relations; see scripts/ratc_review_run2.m2)
cd "$(dirname "$0")/.."
EX=$1; BMAX=${2:-4}; TL=${3:-900}
LOG=results/ratc_review/$EX.run2.log
RC_EX=$EX RC_BMAX=$BMAX RC_LO=${RC_LO:--3} RC_HI=${RC_HI:-6} M2 --script scripts/ratc_review_run2.m2 > "$LOG" 2>&1 &
PID=$!
( sleep "$TL"; kill $PID 2>/dev/null && echo "TIME LIMIT $TL s reached: the M2 run was stopped; POINC lines above are partial" >> "$LOG" ) >/dev/null 2>&1 &
W=$!
wait $PID 2>/dev/null
{ kill $W; wait $W; } 2>/dev/null
python3 scripts/ratc_review_count.py "$LOG" > "$LOG.count" 2>&1
cat "$LOG.count" >> "$LOG"; rm -f "$LOG.count"
grep -E "^(TAG|VERDICT|   MISMATCH|NOT COMPUTED|TIME LIMIT)|error|Error" "$LOG"
