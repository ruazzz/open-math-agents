#!/usr/bin/env bash
# Run in the pinned formal-conjectures checkout after lake exe cache get.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
repo=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/7dc1622f43b6dbb31de41b37b14b90feb1f31891
mkdir -p "$root"/{OMAStatements,OMAReductions}
export LEAN_PATH="$root"
compile() {
  lake env lean -R "$root" -o "$root/$1.olean" "$root/$1.lean"
}
fetch() {
  curl -fsSL "$repo/$1.lean" -o "$root/$2.lean"
  compile "$2"
}
fetch statements/mo-513823 OMAStatements/S_mo_513823
fetch reductions/mo-513823.R1 OMAReductions/R_mo_513823_R1
fetch reductions/mo-513823.R1.H1.R1 OMAReductions/R_mo_513823_R1_H1_R1
fetch proofs/mo-513823 Original
cp "$here/RefuteH2.lean" "$root/"
compile RefuteH2
lake env lean "$here/Audit.lean" | tee "$root/audit"
grep -Fxq "'OMA.refuteH2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$root/audit"
