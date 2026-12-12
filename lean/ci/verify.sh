#!/bin/sh
# Verification gate for lean/.
#   sh lean/scripts/verify.sh           draft mode: everything must build and pass the audits;
#                                       unreviewed spec files are reported, not fatal.
#   sh lean/scripts/verify.sh --strict  additionally every spec file must be listed in spec.lock.
# "Verified" means: --strict exits 0, run from a clean checkout (CI), on a commit of main.
#   REPLAY=0        skip step 7 (kernel replay of the project's modules; on by default)
#   REPLAY_FRESH=1  step 7 also replays every import, Mathlib included (slow; CI on main and weekly)
set -eu
cd "$(dirname "$0")/.."
STRICT=0; [ "${1:-}" = "--strict" ] && STRICT=1

# 0. Dependencies: every package must be at the commit recorded in lake-manifest.json, unmodified.
python3 - <<'PY'
import json, subprocess, sys, os
man = json.load(open('lake-manifest.json'))
bad = []
for pkg in man['packages']:
    d = os.path.join('.lake', 'packages', pkg['name'])
    if not os.path.isdir(d):
        bad.append(f"{pkg['name']}: not fetched"); continue
    head = subprocess.run(['git', '-C', d, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    if head != pkg['rev']:
        bad.append(f"{pkg['name']}: at {head[:12]}, manifest says {pkg['rev'][:12]}")
    dirty = subprocess.run(['git', '-C', d, 'status', '--porcelain', '--untracked-files=no'],
                           capture_output=True, text=True).stdout.strip()
    if dirty:
        bad.append(f"{pkg['name']}: tracked files modified")
if bad:
    print('FAIL: dependencies differ from lake-manifest.json:'); print('\n'.join('  ' + b for b in bad)); sys.exit(1)
print(f"dependencies: {len(man['packages'])} packages at their manifest revisions, unmodified")
PY

spec_files=$(find QHKernels -path 'QHKernels/Spec*' -name '*.lean' | sort)
proof_files=$(find QHKernels -name '*.lean' ! -path 'QHKernels/Spec*' | sort)

# 1. Reviewed spec files must be byte-identical to the reviewed version.
unreviewed=""
for f in $spec_files; do
  want=$(grep -E "^[0-9a-f]{64}  $f\$" spec.lock | cut -d' ' -f1 || true)
  have=$(sha256sum "$f" | cut -d' ' -f1)
  if [ -n "$want" ] && [ "$want" != "$have" ]; then echo "FAIL: $f changed since review"; exit 1; fi
  if [ -z "$want" ]; then
    if grep -qE "  $f\$" spec.lock; then echo "FAIL: $f changed since review"; exit 1; fi
    unreviewed="$unreviewed $f"
  fi
done
for f in $(grep -vE '^#|^$' spec.lock | awk '{print $2}'); do
  [ -f "$f" ] || { echo "FAIL: reviewed spec file $f was deleted"; exit 1; }
done

# 2. Spec files: no proofs and no escape hatches (definitions and Prop statements only).
SPEC_BANNED='^\s*(theorem|lemma|axiom|macro|syntax|elab|unsafe|opaque|run_cmd|initialize)\b|sorry|admit|native_decide|implemented_by|extern|set_option|^\s*(scoped )?(notation|infixl?|infixr|prefix|postfix)\b|macro_rules|binder_predicate|declare_syntax_cat'
if grep -nE "$SPEC_BANNED" $spec_files; then echo "FAIL: banned construct in a spec file"; exit 1; fi

# 2b. Spec files should import only Mathlib and other spec files: a definition taken from a proof
#     file is not covered by the review recorded in spec.lock.  Reported in draft mode, fatal in --strict.
spec_imports=$(grep -nE '^(public )?import ' $spec_files | grep -vE 'import (Mathlib|QHKernels\.Spec)(\.|$)' || true)
if [ -n "$spec_imports" ]; then
  echo "SPEC IMPORTS OUTSIDE Mathlib AND QHKernels.Spec:"; echo "$spec_imports"
  [ "$STRICT" -eq 0 ] || { echo "FAIL (--strict): a spec file imports a non-spec file"; exit 1; }
fi

# 3. Proof files: no escape hatches.
PROOF_BANNED='sorry|admit|native_decide|ofReduceBool|^\s*axiom\b|unsafe|implemented_by|extern|^\s*opaque\b|csimp|skipKernelTC|run_cmd|run_meta|#eval|^\s*initialize\b|^\s*(macro|syntax|elab)\b|addDecl|Lean\.Elab|Lean\.Meta|open Lean|^\s*(scoped )?(notation|infixl?|infixr|prefix|postfix)\b|macro_rules|binder_predicate|declare_syntax_cat'
if [ -n "$proof_files" ] && grep -nE "$PROOF_BANNED" $proof_files; then
  echo "FAIL: banned construct in a proof file"; exit 1
fi

# 4. Build with warnings as errors.
lake build --wfail QHKernels

# 5. For each target: the theorem must have exactly the Spec type, and only standard axioms.
audit=scripts/.Audit.generated.lean
{ echo "import QHKernels"; } > "$audit"
n=0
grep -vE '^#|^$' targets.txt | while read -r thm prop; do
  echo "example : $prop := $thm" >> "$audit"
  echo "#print axioms $thm" >> "$audit"
done
n=$(grep -cvE '^#|^$' targets.txt)
lake env lean "$audit" > audit.out
cat audit.out
got=$(grep -c "depends on axioms\|does not depend on any axioms" audit.out || true)
[ "$got" -eq "$n" ] || { echo "FAIL: expected $n audited theorems, got $got"; exit 1; }
bad=$(grep -oE '\[[^]]*\]' audit.out | tr -d '[] ' | tr ',' '\n' | sort -u \
      | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
[ -z "$bad" ] || { echo "FAIL: non-standard axioms: $bad"; exit 1; }

# 6. Every Prop stated in a spec file should eventually have a target; report coverage.
stated=$(grep -hoE '^def [A-Za-z0-9_]+ : Prop' $spec_files | wc -l)
echo "coverage: $n targets proved / $stated propositions stated"

# 7. Independent kernel replay with the toolchain's leanchecker.  `#print axioms` does not see a
#    declaration whose kernel check was skipped; the replay does.
if [ "${REPLAY:-1}" != 0 ]; then
  # Modules = the root and everything it imports from this project.  A file under QHKernels/ that the
  # root does not import is not built and not checked: it is listed, and it fails --strict.
  mods=$( { echo QHKernels; sed -n 's/^import \(QHKernels\.[A-Za-z0-9_.]*\).*/\1/p' QHKernels.lean; } | sort -u)
  stray=$(find QHKernels -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort | comm -23 - "$(printf '%s\n' $mods | sort > .replay-mods.tmp; echo .replay-mods.tmp)")
  rm -f .replay-mods.tmp
  if [ -n "$stray" ]; then
    echo "NOT IMPORTED by QHKernels.lean (not built, not checked): $(echo $stray)"
    [ "$STRICT" -eq 1 ] && { echo "FAIL: files outside the root module in strict mode"; exit 1; }
  fi
  # `leanchecker X` replays X and every module named X.*; several arguments are replayed in parallel,
  # each loading its own environment (measured: about 3 GB per module, 12 GB for 4 at once).
  # So `leanchecker QHKernels` replays everything at once (19.3 GB, more than a hosted runner has),
  # and calling it once per module replays QHKernels.Spec.* and QHKernels.StackyFan.* twice.
  # Here every module is replayed exactly once: a module with children is replayed together with
  # them, the other modules REPLAY_BATCH at a time (default 2).  The root module QHKernels has no
  # declarations of its own (imports only), so it is not replayed.
  sub=$(printf '%s\n' $mods | grep '^QHKernels\.')
  nmods=$(printf '%s\n' $sub | wc -l | tr -d ' ')
  parents=$(for m in $sub; do printf '%s\n' $sub | grep -q "^$m\." && echo "$m"; done; true)
  leaves=$sub
  for p in $parents; do leaves=$(printf '%s\n' $leaves | grep -v -e "^$p\$" -e "^$p\." || true); done
  for p in $parents; do
    lake env leanchecker "$p" || { echo "FAIL: leanchecker rejected $p or a module under it"; exit 1; }
  done
  printf '%s\n' $leaves | xargs -n "${REPLAY_BATCH:-2}" lake env leanchecker \
    || { echo "FAIL: leanchecker rejected a module (see the message above)"; exit 1; }
  echo "replay: leanchecker accepted $nmods modules"
  if [ "${REPLAY_FRESH:-0}" = 1 ]; then
    lake env leanchecker --fresh QHKernels || { echo "FAIL: leanchecker --fresh rejected QHKernels"; exit 1; }
    echo "replay: leanchecker --fresh accepted QHKernels with all its imports"
  fi
else
  echo "replay: SKIPPED (REPLAY=0)"
fi

# 8. Non-vacuity.  A statement `∀ x…, H… → C` is true for free if nothing satisfies its hypotheses.
#    For every target proposition with at least one hypothesis (a binder that is a proof),
#    witnesses.txt must name a theorem of type `nonvacuous% P` (scripts/Nonvacuous.lean): one choice
#    of all the binders that satisfies all the hypotheses.  The witness may use only standard axioms.
#    A target without its witness does not count: a missing or wrong witness fails in every mode.
nv=scripts/.Nonvacuous.generated.lean
props=$(grep -vE '^#|^$' targets.txt | awk '{print $2}' | sort -u)
{ echo "import QHKernels"; echo "import Lean"; cat scripts/Nonvacuous.lean
  for p in $props; do echo "#needs_witness $p"; done; } > "$nv"
lake env lean "$nv" > nonvacuous.out || { cat nonvacuous.out; echo "FAIL: non-vacuity scan did not run"; exit 1; }
need=$(sed -n 's/.*NEEDS-WITNESS \([^ ]*\).*/\1/p' nonvacuous.out | sort -u)
nneed=$(printf '%s\n' $need | grep -c . || true)
scanned=$(grep -cE 'NEEDS-WITNESS|NO-HYPOTHESIS' nonvacuous.out || true)
[ "$scanned" -eq "$(printf '%s\n' $props | grep -c .)" ] || { echo "FAIL: non-vacuity scan incomplete"; exit 1; }
touch witnesses.txt
{ echo "import QHKernels"; echo "import Lean"; cat scripts/Nonvacuous.lean; } > "$nv"
missing=""; nwit=0
for p in $need; do
  w=$(grep -vE '^#|^$' witnesses.txt | awk -v p="$p" '$2 == p {print $1}' | head -1)
  if [ -z "$w" ]; then missing="$missing $p"; continue; fi
  echo "example : True := by have := ($w : nonvacuous% $p); trivial" >> "$nv"
  echo "#print axioms $w" >> "$nv"
  nwit=$((nwit + 1))
done
if [ "$nwit" -gt 0 ]; then
  lake env lean "$nv" > nonvacuous.out || { cat nonvacuous.out; echo "FAIL: a witness does not have type nonvacuous% of its proposition"; exit 1; }
  got=$(grep -c "depends on axioms\|does not depend on any axioms" nonvacuous.out || true)
  [ "$got" -eq "$nwit" ] || { echo "FAIL: expected $nwit audited witnesses, got $got"; exit 1; }
  bad=$(grep -oE '\[[^]]*\]' nonvacuous.out | tr -d '[] ' | tr ',' '\n' | sort -u \
        | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
  [ -z "$bad" ] || { echo "FAIL: non-standard axioms in a witness: $bad"; exit 1; }
fi
echo "non-vacuity: $nwit witnesses / $nneed target propositions with hypotheses"
if [ -n "$missing" ]; then
  echo "NO WITNESS ($((nneed - nwit))):$missing"
  echo "FAIL: a target whose proposition has hypotheses counts only together with a non-vacuity witness"; exit 1
fi

if [ -n "$unreviewed" ]; then
  echo "UNREVIEWED spec files:$unreviewed"
  [ "$STRICT" -eq 0 ] || { echo "FAIL (--strict): unreviewed spec files"; exit 1; }
  echo "DRAFT PASS: $n targets (not yet 'verified': spec review pending)"
else
  echo "PASS: $n targets, all spec files reviewed"
fi
