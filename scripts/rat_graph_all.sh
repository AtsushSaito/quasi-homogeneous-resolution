#!/bin/sh
# T015: recompute the resolution graph of every surface row with verdict CONFIRM in results/summary.tsv.
# usage (from the repository root): sh scripts/rat_graph_all.sh [jobs]     (about 25 CPU-minutes)
# Writes results/rat/T015_graphs.log (the graph-relevant lines of every run) and results/rat/T015_newton.log,
# then runs scripts/rat_artin.py.
cd "$(dirname "$0")/.."
JOBS=${1:-6}
TMP=${TMPDIR:-/tmp}/rat_graph.$$
mkdir -p "$TMP" results/rat
awk -F'\t' 'NR>1 && $4==3 && $10=="CONFIRM"{print $1}' results/summary.tsv > "$TMP/names"
xargs -P "$JOBS" -I{} sh -c 'M2 --script scripts/rat_graph.m2 -- "$1" > "$2/$1.txt" 2>&1' _ {} "$TMP" < "$TMP/names"
: > results/rat/T015_graphs.log
while read -r name; do
  echo "#### $name" >> results/rat/T015_graphs.log
  grep -E '^(char k|weights w|predicted:|\(strata have|  C_[0-9]+:|central curve|arms from|verdict:|GRAPH|.*error)' "$TMP/$name.txt" >> results/rat/T015_graphs.log
done < "$TMP/names"
# auxiliary: Newton polygons of the torus-visible exceptional curves (Baker's genus bound)
xargs -P "$JOBS" -I{} sh -c 'M2 --script scripts/rat_newton.m2 -- "$1" > "$2/$1.newton" 2>&1' _ {} "$TMP" < "$TMP/names"
: > results/rat/T015_newton.log
while read -r name; do
  if ! grep -q '^NEWTON' "$TMP/$name.newton"; then echo "NEWTONFAIL	$name" >> results/rat/T015_newton.log; fi
  grep '^NEWTON' "$TMP/$name.newton" >> results/rat/T015_newton.log
done < "$TMP/names"
rm -rf "$TMP"
python3 scripts/rat_artin.py
