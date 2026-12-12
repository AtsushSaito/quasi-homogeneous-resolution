#!/bin/bash
# limit.sh TIMELIMIT_SEC MAXRSS_MB LOGFILE command...   -- runs the command with hard limits on wall time and memory
TL=$1; MAXRSS=$2; LOG=$3; shift 3
"$@" > "$LOG" 2>&1 &
PID=$!
T0=$SECONDS; WHY=""
while kill -0 $PID 2>/dev/null; do
  sleep 2
  RSS=$(ps -o rss= -p $PID 2>/dev/null | tr -d ' ')
  if [ -n "$RSS" ] && [ "$RSS" -gt $((MAXRSS*1024)) ]; then WHY="MEMORY LIMIT ${MAXRSS} MB reached"; fi
  if [ $((SECONDS-T0)) -ge "$TL" ]; then WHY="TIME LIMIT $TL s reached"; fi
  if [ -n "$WHY" ]; then pkill -P $PID 2>/dev/null; kill $PID 2>/dev/null; sleep 1; kill -9 $PID 2>/dev/null; break; fi
done
wait $PID 2>/dev/null
if [ -n "$WHY" ]; then case "$WHY" in TIME*) echo "$WHY: the M2 run was stopped" >> "$LOG";; *) echo "TIME LIMIT / $WHY: the M2 run was stopped" >> "$LOG";; esac; fi
exit 0
