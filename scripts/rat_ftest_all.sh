#!/bin/sh
# T019: run scripts/rat_ftest.m2 on every row of results/summary.tsv with verdict CONFIRM (all dimensions).
# usage (from the repository root): sh scripts/rat_ftest_all.sh [jobs]
# Writes results/rat/T019_ftest.log (one FTEST line per sample, in summary.tsv order), then runs scripts/rat_ftable.py.
cd "$(dirname "$0")/.."
JOBS=${1:-4}
TMP=${TMPDIR:-/tmp}/rat_ftest.$$
mkdir -p "$TMP" results/rat
awk -F'\t' 'NR>1 && $10=="CONFIRM"{print $1}' results/summary.tsv > "$TMP/names"
xargs -P "$JOBS" -I{} sh -c 'M2 --script scripts/rat_ftest.m2 -- "$1" > "$2/$1.txt" 2>&1' _ {} "$TMP" < "$TMP/names"
: > results/rat/T019_ftest.log
while read -r name; do
  line=$(grep '^FTEST' "$TMP/$name.txt" | head -1)
  if [ -z "$line" ]; then line="FTESTFAIL	$name	$(grep -m1 error "$TMP/$name.txt" | head -c 200)"; fi
  echo "$line" >> results/rat/T019_ftest.log
done < "$TMP/names"
rm -rf "$TMP"
python3 scripts/rat_ftable.py
