#!/bin/sh
# Verification gate for lean/.  Exit status 0 is the only meaning of "verified".
# Run from anywhere:  sh lean/scripts/verify.sh
set -eu
cd "$(dirname "$0")/.."

# 1. The reviewed statement file must be byte-identical to the reviewed version.
#    Fill in after a human has reviewed QHKernels/Spec.lean:  sha256sum QHKernels/Spec.lean
SPEC_SHA256="UNREVIEWED"
actual=$(sha256sum QHKernels/Spec.lean | cut -d' ' -f1)
if [ "$SPEC_SHA256" = "UNREVIEWED" ]; then
  echo "FAIL: Spec.lean has not been reviewed (no pinned hash). Current hash: $actual"; exit 1
fi
[ "$actual" = "$SPEC_SHA256" ] || { echo "FAIL: Spec.lean changed since review"; exit 1; }

# 2. Spec.lean may contain definitions of propositions only.
if grep -nE '^\s*(theorem|lemma|instance|axiom|notation|macro|syntax|elab|attribute|open|local|set_option|unsafe|opaque)\b' QHKernels/Spec.lean; then
  echo "FAIL: Spec.lean contains something other than Prop definitions"; exit 1
fi

# 3. Banned constructs in the proof file (escape hatches and ways to change meaning).
BANNED='sorry|admit|native_decide|ofReduceBool|^\s*axiom\b|unsafe|implemented_by|extern|opaque|csimp|skipKernelTC|notation|macro|syntax|elab\b|local instance|scoped instance|^\s*instance\b|run_cmd|#eval|initialize|set_option'
if grep -nE "$BANNED" QHKernels/Solution.lean; then
  echo "FAIL: banned construct in Solution.lean"; exit 1
fi

# 4. Build with warnings as errors (a leftover `sorry` is a warning).
lake build --wfail QHKernels

# 5. Axiom audit: only the three standard axioms are allowed.
lake env lean scripts/Audit.lean > audit.out
cat audit.out
n=$(grep -c "QHKernels.k" audit.out)
[ "$n" -eq 6 ] || { echo "FAIL: expected 6 audited theorems, got $n"; exit 1; }
bad=$(grep -oE '\[[^]]*\]' audit.out | tr -d '[] ' | tr ',' '\n' | sort -u \
      | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
[ -z "$bad" ] || { echo "FAIL: non-standard axioms: $bad"; exit 1; }

# 6. Independent replay (recommended; add the tools as dependencies first, see docs/HANDOFF.md):
#    lake exe lean4checker QHKernels.Solution
#    comparator  (challenge = Spec propositions, solution = Solution.lean)

echo "PASS: 6 kernel lemmas, Spec hash $actual"
