#!/usr/bin/env bash
# X002 standalone Lean reproduction driver (prepared for release).
# This script does not assume that the supplied proof commit has passed CI.
# It runs and audits the exact unconditional theorem in a new detached checkout.
set -euo pipefail
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: bash reproduce-lean.sh <40-character proof commit SHA> [new-output-directory]" >&2
  exit 2
fi
proof_sha="$1"
[[ "$proof_sha" =~ ^[0-9a-f]{40}$ ]] || { echo "Use an exact, immutable commit SHA." >&2; exit 2; }
for tool in git python3 node lean lake; do
  command -v "$tool" >/dev/null || { echo "Required command missing: $tool" >&2; exit 2; }
done
if [ "$#" -eq 2 ]; then
  mkdir -- "$2" # fail rather than overwrite an existing directory
  out="$(cd "$2" && pwd -P)"
else
  out="$(mktemp -d -t c7-x002-lean.XXXXXXXX)"
fi
echo "Reproduction directory (retained for inspection): $out"
git init "$out/source"
git -C "$out/source" remote add origin https://github.com/zpsparks2026/falsifai-c7-shannon-capacity.git
git -C "$out/source" fetch --no-tags --depth=1 origin "$proof_sha"
git -C "$out/source" checkout --detach FETCH_HEAD
test "$(git -C "$out/source" rev-parse HEAD)" = "$proof_sha"
cd "$out/source"
python3 - <<'PY'
import hashlib,pathlib
p=pathlib.Path("updates/2026-12-07/certificate.json")
assert hashlib.sha256(p.read_bytes()).hexdigest()=="e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1"
assert pathlib.Path("formalization/lean-toolchain").read_text().strip()=="leanprover/lean4:v4.32.2"
PY
cd formalization
{
  lean --version
  lake update
  test "$(git -C .lake/packages/ShannonBounds rev-parse HEAD)" = aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65
  lake exe cache get
  node test_focused_axioms.cjs
  bash evidence/scalar_overlay_gate.sh
  python3 generate_x002_cross.py
  python3 generate_x002_histograms.py
  python3 generate_x002_independent_arithmetic.py
  python3 generate_x002_side_integration.py
  python3 generate_x002_fast_terminal.py
  python3 generate_x002_physical_dag.py
  python3 generate_x002_fast_scan.py --factors
  python3 prepare_x002_legacy_factor_transport.py
  lake build FalsifaiC7.X002.ReleaseGate
} 2>&1 | tee "$out/build.log"
lake env lean FalsifaiC7/X002/ReleaseGate.lean 2>&1 | tee "$out/axioms.log"
python3 - "$out" "$proof_sha" <<'PY'
import json,pathlib,re,sys
out=pathlib.Path(sys.argv[1]); sha=sys.argv[2]
s=(out/"axioms.log").read_text()
allowed={"propext","Classical.choice","Quot.sound"}
names=["FalsifaiC7.X002.GeneratedDAG.c7LowerBound","FalsifaiC7.X002.certifiedLowerBound"]
result={}
for name in names:
    matches=re.findall(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s)
    assert matches,name
    for m in matches:
        axioms={a.strip() for a in m.split(",") if a.strip()}
        assert axioms==allowed,(name,axioms)
    result[name]=sorted(allowed)
record={"scope":"fresh checkout, local proof build, standard-only transitive axioms; external dependency cache permitted",
        "proof_commit":sha,"candidate_sha256":"e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1",
        "strict_lower_bound":"3.258840746644975107662540776574","theorems":result}
(out/"result.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record,indent=2))
PY
echo "Unconditional X002 theorem compiled and audited. Logs and checkout: $out"
