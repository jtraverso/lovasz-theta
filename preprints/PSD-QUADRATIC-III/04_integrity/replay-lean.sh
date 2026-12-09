#!/usr/bin/env bash
# Recompile the two frozen modules and replay their proof terms individually and together.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "Usage: bash replay-lean.sh OUTPUT_DIRECTORY" >&2
  exit 2
fi
mkdir -p "$1"
output=$(cd "$1" && pwd)
edition=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R "$edition/05_formalization/lean/." "$work/"
cd "$work"
sha256sum -c "$edition/04_integrity/FROZEN-LEAN-SHA256.txt" > "$output/source-hashes.txt"
cat > PaperIII/Verification.lean <<'LEAN'
import PaperIII.TriangleScalar
import PaperIII.PrismThreshold

/-! Joint import target for replaying the eleven named declarations. -/
LEAN
if [[ -n ${PAPERIII_LEAN_PACKAGES:-} ]]; then
  mkdir -p .lake
  ln -s "$PAPERIII_LEAN_PACKAGES" .lake/packages
else
  lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.SplitIfs
fi
lake build PaperIII.Verification > "$output/build.txt" 2>&1
for module in TriangleScalar PrismThreshold; do
  lake env lean -DwarningAsError=true "PaperIII/$module.lean" > "$output/$module.axioms.txt"
  python3 "$edition/03_reproducibility/recheck-axioms.py" "PaperIII/$module.lean" "$output/$module.axioms.txt"
done
for module in TriangleScalar PrismThreshold Verification; do
  if [[ $module == Verification ]]; then
    sources=(PaperIII/TriangleScalar.lean PaperIII/PrismThreshold.lean)
  else
    sources=("PaperIII/$module.lean")
  fi
  mapfile -t names < <(sed -n 's/^#print axioms //p' "${sources[@]}")
  lake env leanchecker --fresh --verbose "PaperIII.$module" > "$output/$module.kernel.txt" 2>&1
  lake env leanexport "PaperIII.$module" -- "${names[@]}" > "$work/$module.export"
  lake env lean4lean --import "$work/$module.export" > "$output/$module.lean4lean.txt" 2>&1
  sha256sum "$work/$module.export" | cut -d' ' -f1 > "$output/$module.export.sha256"
done
printf '%s\n' 'PASS: 11 named declarations. Kernel and independent replay passed individually and jointly.'
