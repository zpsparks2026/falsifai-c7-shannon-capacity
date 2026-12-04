#!/usr/bin/env python3
"""Generate only arithmetic Q checks for the public C7 side books.
The geometric meaning of the histogram is addressed separately in Parity and
FactorMasks. Final recursive gadget integration remains an open obligation.
"""
import gzip
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
cert = json.loads((root / "certificate.json").read_text())
with gzip.open(root / "upstream/data/side_codes.json.gz", "rt") as f:
    src = json.load(f)
out = root / "formalization/FalsifaiC7/GeneratedParity"
out.mkdir(parents=True, exist_ok=True)
imports = []
for k in range(3, 10):
    rows = [["BNADOHVZ".index(x) for x in row] for row in src[str(k)]]
    for i, j, a in cert["edits"][str(k)]:
        assert 0 <= i < len(rows) and 0 <= j < k and 0 <= a < 21
        rows[i][j] = a
    assert all(len(row) == k and all(0 <= x < 21 for x in row) for row in rows)
    nums = [sum(x * 21**j for j, x in enumerate(row)) for row in rows]
    assert len(set(nums)) == len(nums)
    chunks = [nums[i:i+128] for i in range(0, len(nums), 128)]
    ns = f"FalsifaiC7.GeneratedParity.Side{k}"
    lines = [
        "import FalsifaiC7.FactorMasks",
        "import FalsifaiC7.WordCheck",
        f"namespace {ns}",
        "open FalsifaiC7.FactorMasks FalsifaiC7.WordCheck",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "set_option synthInstance.maxSize 8000",
    ]
    for i, chunk in enumerate(chunks):
        lines.append(f"def raw{i} : List Nat := [" + ", ".join(map(str,chunk)) + "]")
    lines += [
        "def raw : List Nat := " + " ++ ".join(f"raw{i}" for i in range(len(chunks))),
        f"def row (z : Nat) : List (Fin 21) := (List.finRange {k}).map (decode 21 {k} (by decide) z)",
        f"theorem qArithmetic : raw.foldl (fun n z => n + rowFar (row z)) 0 = {cert['sideCounts'][str(k)][1]} := by native_decide",
        "#print axioms qArithmetic",
        f"end {ns}",
    ]
    (out / f"Side{k}.lean").write_text("\n".join(lines) + "\n")
    imports.append(f"import {ns}")
(root / "formalization/FalsifaiC7/GeneratedParity.lean").write_text("\n".join(imports) + "\n")
print("Generated seven public side-code Q arithmetic proof obligations.")
