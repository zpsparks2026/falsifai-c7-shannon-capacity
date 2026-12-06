#!/usr/bin/env python3
"""Generate physical Q obligations directly from the already checked side-book Code.
The original generators are untouched; row independence and the new geometry
theorem are imported, not replaced with asserted numerical Q values.
"""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
cert = json.loads((root / "certificate.json").read_text())
out = root / "formalization/FalsifaiC7/GeneratedPhysical"
out.mkdir(parents=True, exist_ok=True)
imports = []
for k in range(3,10):
    ns = f"FalsifaiC7.GeneratedPhysical.Side{k}"
    prev = f"FalsifaiC7.Generated.Side{k}"
    q = cert["sideCounts"][str(k)][1]
    proof = 'decide +kernel' if k <= 7 else 'native_decide'
    lines = [
        f"import {prev}",
        "import FalsifaiC7.PhysicalParity",
        f"namespace {ns}",
        "open ShannonBounds SimpleGraph FalsifaiC7.PhysicalParity FalsifaiC7.FactorMasks FalsifaiC7.Parity",
        f"open {prev}",
        "open ShannonBounds.BaseC7",
        "open scoped BigOperators",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "set_option synthInstance.maxSize 8000",
        f"set_option maxHeartbeats {(8000000 if k == 3 else 32000000 if k <= 5 else 64000000) if k <= 7 else 0} in",
        f"theorem physicalQArithmetic : (∑ x ∈ code.C, (rowProfile {k-1} x).avoid) = {q} := by {proof}",
        f"theorem physicalQ : (far (strongPower G5 {k}) (codeSet transformedRealisation code)",
        f"    (paritySet evenBase oddBase {k} false)).card = {q} := by",
        f"  rw [codeFarCard {k-1},physicalQArithmetic]",
        "#print axioms physicalQ",
        f"end {ns}",
    ]
    if k == 7:
        lines.insert(1, f"import {prev}QParts")
        old = f"theorem physicalQArithmetic : (∑ x ∈ code.C, (rowProfile {k-1} x).avoid) = {q} := by {proof}"
        lines[lines.index(old)] = old.replace(f"by {proof}", f"{prev}.side7QChecked")
    if k == 8:
        lines.insert(1, f"import {prev}QParts")
        old = f"theorem physicalQArithmetic : (∑ x ∈ code.C, (rowProfile {k-1} x).avoid) = {q} := by {proof}"
        lines[lines.index(old)] = old.replace(f"by {proof}", f"{prev}.side8QChecked")
    if k == 9:
        lines.insert(1, f"import {prev}QParts")
        old = f"theorem physicalQArithmetic : (∑ x ∈ code.C, (rowProfile {k-1} x).avoid) = {q} := by {proof}"
        lines[lines.index(old)] = old.replace(f"by {proof}", f"{prev}.side9QChecked")
    (out / f"Side{k}.lean").write_text("\n".join(lines)+"\n")
    imports.append(f"import {ns}")
(root / "formalization/FalsifaiC7/GeneratedPhysical.lean").write_text("\n".join(imports)+"\n")
print("Generated physical Q obligations for all seven checked side codes.")
