#!/bin/sh
# T049: experiments on "route C" (lean/PLAN-scheme-M.md §3).  One M2 process per (sample, phase), each
# with a time limit; a run that exceeds it is recorded as NOTCOMPUTED.
# usage (repo root or anywhere):  sh scripts/routec_run.sh            # everything
#                                 ONLY=E8_p5 sh scripts/routec_run.sh # one sample
#                                 LIMIT=300 LIMIT_HB=120 sh scripts/routec_run.sh  # seconds per process (defaults)
# logs: results/routec/<sample>.<phase>.log, results/routec/summary.tsv
cd "$(dirname "$0")/.." || exit 1
LIMIT=${LIMIT:-300}
LIMIT_HB=${LIMIT_HB:-120}   # Hilbert-basis phases (charts, control0)
OUT=results/routec
mkdir -p "$OUT"
[ -n "$PHASES" ] && PHASES=" $PHASES "    # optional: PHASES="deg0 exc1" runs only those logs
TO=$(command -v timeout || command -v gtimeout) || { echo "need timeout or gtimeout" >&2; exit 1; }

run() {  # run <logname> <sample> <args...>
    if [ -n "$PHASES" ]; then case "$PHASES" in *" ${1#*.} "*) ;; *) return 0;; esac; fi
    log="$OUT/$1.log"; shift
    lim=$LIMIT; case "$log" in *.charts.log|*.control0.log) lim=$LIMIT_HB;; esac
    "$TO" "$lim" M2 --script scripts/routec_run.m2 -- name="$@" > "$log" 2>&1
    rc=$?
    if [ "$rc" -eq 124 ]; then printf 'NOTCOMPUTED\t%s\ttime limit %s s\n' "$1" "$lim" >> "$log"
    elif [ "$rc" -ne 0 ]; then printf 'NOTCOMPUTED\t%s\texit code %s\n' "$1" "$rc" >> "$log"; fi
}

names=$(M2 --script scripts/routec_run.m2 -- list=1 2>/dev/null | awk '/^JOB/ {print $2}')
for n in $names; do
    if [ -n "$ONLY" ] && [ "$ONLY" != "$n" ]; then continue; fi
    run "$n.iter" "$n" phase=iter                    # the loop + final charts (slice, or Hilbert basis where no slice)
    run "$n.charts" "$n" phase=charts                # all final charts by Hilbert basis
    run "$n.control0" "$n" phase=charts stopat=0     # control: charts of Proj B_{>=0} before any step
    run "$n.exc1" "$n" phase=exc ext=1               # fibre over the vertex, components over F_p
    run "$n.exc2" "$n" phase=exc ext=2               # the same over F_{p^2}
    run "$n.elim" "$n" phase=iter elim=1             # every step also by elimination
    run "$n.var_prime" "$n" phase=iter rchoice=prime # variants of the unspecified choices of the plan
    run "$n.var_u2" "$n" phase=iter umult=-1
    run "$n.var_last" "$n" phase=iter pick=last
    run "$n.prunecert" "$n" phase=iter prunecert=1   # not in the plan: smaller certificate family (see routec_run.m2)
    run "$n.deg0" "$n" phase=deg0 prunecert=1        # degree-0 monomials of the final ring (A_0 = R)
done
# the second hand example of the plan (§3.6)
if [ -z "$ONLY" ] || [ "$ONLY" = "toy" ]; then
    "$TO" "$LIMIT" M2 --script scripts/routec_toy_mu3.m2 -- p=3 > "$OUT/toy_mu3_p3.txt" 2>&1
    "$TO" "$LIMIT" M2 --script scripts/routec_toy_mu3.m2 -- p=2 > "$OUT/toy_mu3_p2.txt" 2>&1
fi

# summary: one line per (sample, log).  NOSUM=1 skips it (used when several samples run in parallel:
#   M2 --script scripts/routec_run.m2 -- list=1 | awk '/^JOB/{print $2}' | xargs -P 4 -I{} env ONLY={} NOSUM=1 sh scripts/routec_run.sh
#   sh scripts/routec_run.sh with ONLY=none then writes the summary only)
if [ -n "$NOSUM" ]; then exit 0; fi
# one long run: BP2235_p5 does not finish within LIMIT with the plan's certificate family (2^(k+1)-1 elements
# after k steps); with prunecert=1 it does.  ONLY=BP2235_long runs just this (and the summary).
if [ -z "$ONLY" ] || [ "$ONLY" = "BP2235_long" ]; then
    log="$OUT/BP2235_p5.prunecert_long.log"
    "$TO" "${LIMIT_LONG:-2400}" M2 --script scripts/routec_run.m2 -- name=BP2235_p5 phase=iter prunecert=1 maxsteps=60 > "$log" 2>&1 \
        || printf 'NOTCOMPUTED\tBP2235_p5\texit code %s (limit %s s)\n' "$?" "${LIMIT_LONG:-2400}" >> "$log"
fi
{
printf 'sample\tlog\tsteps\tfree\tcharts\tallChartsSmooth\tmeasureAlwaysDropped\tLemma1\tGinUchi\tI4\tsingOnGoodAnyStage\tI3failAnyStage\trList\tanyP|r\tcurves\tvalencies\tsec\tnote\n'
for f in "$OUT"/*.log; do
    b=$(basename "$f" .log); n=${b%%.*}; ph=${b#*.}
    awk -F'\t' -v n="$n" -v ph="$ph" '
        function val(key,   i, k) { for (i = 1; i <= NF; i++) { k = index($i, key "="); if (k == 1) return substr($i, length(key) + 2) } return "" }
        /^STAGE/ { if (val("singOnGood") != "none") sing = "yes"; if (val("I3withoutCertificate") != "0") i3 = "yes" }
        /^A4/ { if ($0 ~ /false$/) note = note " A4 FAILS (not an isolated singularity)" }
        /^FINAL/ { steps = val("steps"); free = val("free"); md = val("measureAlwaysDropped"); l1 = val("Lemma1(I3 and lambda(chi)>0)");
                   gu = val("G in U_chi"); i4 = val("I4 units"); rl = val("rList"); pr = val("anyP|r") }
        /^RESULT\t/ { charts = val("charts"); sm = val("allChartsSmooth"); sec = val("sec") }
        /^RESULTHB/ { hb = "HB: smooth " val("smooth") "/" val("charts") }
        /^EXCGRAPH/ { curves = val("curves"); va = val("valencies") }
        /^DEG0/ { note = note " deg0 HilbertBasis==tracked:" (($0 ~ /hilbertBasis==tracked:true/) ? "true" : "false") }
        /^ELIM/ { ne++; if ($0 ~ /elimination:true/) neok++ }
        /^END/ { sec = val("sec") }
        /^FAIL/ { note = note " FAIL:" $3 }
        /^STOPAT/ { note = note " " $3 }
        /^NOTCOMPUTED/ { note = note " NOTCOMPUTED:" $3 }
        /error/ { if (!err) { note = note " ERROR"; err = 1 } }
        END { if (sing == "") sing = "no"; if (i3 == "") i3 = "no";
              if (ne > 0) note = note " elim==sat " neok "/" ne; if (hb != "") note = note " " hb;
              printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", n, ph, steps, free, charts, sm, md, l1, gu, i4, sing, i3, rl, pr, curves, va, sec, note }' "$f"
done
} > "$OUT/summary.tsv"
echo "wrote $OUT/summary.tsv"
