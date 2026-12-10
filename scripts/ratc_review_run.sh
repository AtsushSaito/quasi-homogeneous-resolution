#!/bin/bash
# ratc_review_run.sh EX P [BMAX] [TIMELIMIT_SEC] [MODE] [PICK] [SEED]     (window: env RC_LO, RC_HI)
# Runs scripts/ratc_review_run.m2 with a wall-clock limit, then scripts/ratc_review_count.py on the log.
cd "$(dirname "$0")/.."
EX=$1; P=$2; BMAX=${3:-4}; TL=${4:-900}; MODE=${5:-prime}; PICK=${6:-first}; SEED=${7:-}
LOG=results/ratc_review/$EX.p$P.$MODE.$PICK${SEED:+.$SEED}.log
RC_EX=$EX RC_P=$P RC_BMAX=$BMAX RC_MODE=$MODE RC_PICK=$PICK RC_SEED=$SEED RC_LO=${RC_LO:--3} RC_HI=${RC_HI:-6} \
  M2 --script scripts/ratc_review_run.m2 > "$LOG" 2>&1 &
PID=$!
( sleep "$TL"; kill $PID 2>/dev/null && echo "TIME LIMIT $TL s reached: the M2 run was stopped; POINC lines above are partial" >> "$LOG" ) >/dev/null 2>&1 &
W=$!
wait $PID 2>/dev/null
{ kill $W; wait $W; } 2>/dev/null
python3 scripts/ratc_review_count.py "$LOG" > "$LOG.count" 2>&1
cat "$LOG.count" >> "$LOG"; rm -f "$LOG.count"
grep -E "^(TAG|VERDICT|   MISMATCH|NOT COMPUTED|TIME LIMIT)|error|Error" "$LOG"
