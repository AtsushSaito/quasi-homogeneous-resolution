#!/bin/sh
# T027: one M2 process per (sample, p) of scripts/filt_gr.m2, each with a time limit.
# usage (repo root or anywhere):  LIMIT=120 OUT=results/filt/T027_gr.log sh scripts/filt_run.sh
cd "$(dirname "$0")/.." || exit 1
LIMIT=${LIMIT:-120}
OUT=${OUT:-results/filt/T027_gr.log}
TO=$(command -v timeout || command -v gtimeout) || { echo "need timeout or gtimeout" >&2; exit 1; }
: > "$OUT"
M2 --script scripts/filt_gr.m2 -- list=1 2>/dev/null | grep '^JOB' | while read -r _ name p; do
    tmp=$(mktemp)
    "$TO" "$LIMIT" M2 --script scripts/filt_gr.m2 -- only="$name" p="$p" > "$tmp" 2>&1
    rc=$?
    if grep -q '^FILT' "$tmp"; then grep '^FILT' "$tmp" >> "$OUT"; fi
    if [ "$rc" -ne 0 ]; then
        if [ "$rc" -eq 124 ]; then printf 'NOTCOMPUTED\t%s\tp=%s\ttime limit %s s\n' "$name" "$p" "$LIMIT" >> "$OUT"
        else printf 'NOTCOMPUTED\t%s\tp=%s\texit code %s: %s\n' "$name" "$p" "$rc" "$(grep -i -m1 error "$tmp" | cut -c1-200)" >> "$OUT"; fi
    fi
    rm -f "$tmp"
done
awk -F'\t' '
/^FILT/ { rows++; if ($3=="CI") ci++; else ng++;
          if ($0 !~ /local==rees:true/) dis++;
          ok = ($0 ~ /gr==J0:true/ && $0 ~ /A4gr=true/);
          if ($3=="CI" && ok) ciok++;
          if ($3!="CI" && ok && $0 ~ /CM:true/ && $0 !~ /type=1\t/) ngok++;
          if ($0 ~ /naiveLowestForms==gr:false/) naive++ }
/^NOTCOMPUTED/ { nc++ }
END { printf "SUMMARY\trows=%d\tCIrows=%d\tCI: gr==J0 and A4(gr)=%d\tnonCIrows=%d\tnonCI: gr==J0, CM, type!=1 and A4(gr)=%d\trows where the generators lowest forms do not generate gr=%d\trows where the two gr computations disagree=%d\tNOTCOMPUTED=%d\n", rows, ci, ciok, ng, ngok, naive, dis, nc }' "$OUT" >> "$OUT"
