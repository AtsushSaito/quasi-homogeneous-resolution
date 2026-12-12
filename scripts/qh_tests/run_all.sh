#!/bin/bash
# run_all.sh [--force]  -- runs every line "EX P TIMELIMIT [cone|-] [BMAX]" of qh_list.txt, ONE M2 process at a time, then writes
# results/qh_tests/summary.tsv and summary.md.  Examples that already have a finished log are skipped unless --force.
cd "$(dirname "$0")/../.."
FORCE=$1
grep -v '^#' scripts/qh_tests/qh_list.txt | while read EX P TL CONE BM; do
  [ -z "$EX" ] && continue
  LOG=results/qh_tests/$EX.p$P.log
  if [ "$FORCE" != "--force" ] && grep -q "^ROW" "$LOG" 2>/dev/null; then :; else
    bash scripts/qh_tests/run_one.sh "$EX" "$P" "${TL:-600}" "${BM:-6}" | grep "^ROW"
  fi
  if [ "$CONE" = "cone" ] && ! grep -q "^ROW.*REJECTED" "$LOG"; then
    C=results/qh_tests/$EX.p$P.cone
    if [ "$FORCE" = "--force" ] || ! grep -q "^CONE" "$C" 2>/dev/null; then
      CT=${TL:-600}; [ "$CT" -gt 300 ] && CT=300
      QH_EX=$EX QH_P=$P bash scripts/qh_tests/limit.sh "$CT" "${QH_MAXRSS_MB:-6000}" "$C" M2 --script scripts/qh_tests/qh_cone.m2
      grep "^CONETOT" "$C" || { echo "CONE no result (limit $CT s or error)" >> "$C"; echo "cone check: no result for $EX p=$P"; }
    fi
  fi
done
python3 scripts/qh_tests/qh_summary.py
