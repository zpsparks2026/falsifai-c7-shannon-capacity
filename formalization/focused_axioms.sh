#!/usr/bin/env bash
# Re-audit directly from the just-built .olean environment, not replayed build logs.
set -euo pipefail
mode="$1"
tmp=$(mktemp "$PWD/.c7-axiom-audit-XXXXXX.lean")
trap 'rm -f "$tmp"' EXIT
node focused_axioms.cjs emit "$mode" "$tmp"
lake env lean "$tmp" 2>&1 | tee "/tmp/c7-focused-${mode}.log"
node focused_axioms.cjs audit "$mode" "/tmp/c7-focused-${mode}.log"
