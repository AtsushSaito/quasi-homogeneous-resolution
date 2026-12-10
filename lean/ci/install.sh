#!/bin/sh
# Install the CI proposals of lean/ci/ into the human-only locations.
# Run by a human, from anywhere inside the repository:
#     sh lean/ci/install.sh          show what would change, change nothing
#     sh lean/ci/install.sh --apply  copy the files
# Agents must not run this with --apply: the destinations are human-only (lean/CLAUDE.md).
set -eu
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
cd "$root"
APPLY=0; [ "${1:-}" = "--apply" ] && APPLY=1

changed=0
for pair in "lean/ci/lean.yml:.github/workflows/lean.yml" "lean/ci/verify.sh:lean/scripts/verify.sh" "lean/ci/Nonvacuous.lean:lean/scripts/Nonvacuous.lean"; do
  src=${pair%%:*}; dst=${pair##*:}
  if [ -f "$dst" ] && diff -q "$src" "$dst" >/dev/null; then
    echo "up to date: $dst"
    continue
  fi
  changed=1
  echo "=== $dst  <-  $src"
  if [ -f "$dst" ]; then diff -u "$dst" "$src" || true; else echo "(new file)"; fi
  if [ "$APPLY" -eq 1 ]; then
    mkdir -p "$(dirname "$dst")"
    cp "$src" "$dst"
    echo "installed: $dst"
  fi
done

if [ "$changed" -eq 0 ]; then echo "Nothing to install."; exit 0; fi
if [ "$APPLY" -eq 0 ]; then
  echo
  echo "Nothing was changed.  After reading the diff above:  sh lean/ci/install.sh --apply"
  echo "Then commit the installed files yourself; in a pull request add the label 'human-reviewed'."
fi
