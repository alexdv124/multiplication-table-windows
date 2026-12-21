#!/bin/sh
# Run from a clean checkout. No global Lean configuration changes are needed.
set -eu
cd "$(dirname "$0")"

echo '[1/4] Lean toolchain and mathlib dependencies'
lean --version
if [ "${SKIP_CACHE:-0}" != 1 ]; then
    # Pass only the directly imported mathlib modules. The cache follows imports.
    modules=$(awk '/^import Mathlib[.]/ {print $2}' Window/*.lean Window/Middle/*.lean | sort -u)
    lake exe cache get $modules
fi

echo '[2/4] Building the proof'
lake build

echo '[3/4] Checking the statement and printing the axiom dependencies'
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if ! lake env lean -DwarningAsError=true Audit.lean >"$log"; then
    cat "$log"
    exit 1
fi
cat "$log"
for theorem in Window.middle_input Window.all_windows multiplication_window; do
    if ! grep -Fqx "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"; then
        echo "Unexpected axiom report for $theorem. See Audit.lean output above." >&2
        exit 1
    fi
done

echo '[4/4] Replaying the project declarations in the Lean kernel'
lake env sh replay.sh
echo 'Verified multiplication_window.'
