#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
here="$(dirname "$(readlink -f "$0")")"

if grep -rnwE 'sorry|admit|axiom|unsafe' --include='*.lean' "$here/PavanSegalToikkaDynamicMechanism" "$here/PavanSegalToikkaDynamicMechanism.lean"; then
  echo "ERROR: Forbidden token (sorry, admit, axiom, unsafe) found in Lean sources." >&2
  exit 1
fi

env -C "$here" lake build

tmp="$(mktemp /tmp/audit_pavan_segal_toikka_XXXXXX.lean)"
trap 'rm -f "$tmp"' EXIT

cat > "$tmp" <<'EOF'
import PavanSegalToikkaDynamicMechanism
import Lean

open Lean Elab Command

private def allowedAxioms : NameSet :=
  NameSet.empty
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound

elab "#audit_all" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : Nat := 0
  for (name, cinfo) in env.constants.map₁ do
    if Name.isPrefixOf `PavanSegalToikkaDynamicMechanism name then
      count := count + 1
      if cinfo.isUnsafe then
        logError m!"Unsafe declaration: {name}"
        bad := bad + 1
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        if !allowedAxioms.contains ax then
          logError m!"Declaration {name} uses disallowed axiom: {ax}"
          bad := bad + 1
  if count == 0 then
    logError m!"No declarations found with prefix PavanSegalToikkaDynamicMechanism"
  logInfo m!"Audited {count} declarations under PavanSegalToikkaDynamicMechanism ({bad} errors)."

#audit_all
EOF

env -C "$here" lake env lean "$tmp"
