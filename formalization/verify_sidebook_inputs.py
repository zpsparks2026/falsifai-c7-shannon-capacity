#!/usr/bin/env python3
"""Independent exact-integer input audit; not a Lean proof or axiom audit."""
import gzip
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
cert = json.loads((root / "certificate.json").read_text())
with gzip.open(root / "upstream/data/side_codes.json.gz", "rt") as f:
    upstream = json.load(f)
factors = (root / "formalization/FalsifaiC7/Factors.lean").read_text()
separation_data = (root / "formalization/FalsifaiC7/SeparationData.lean").read_text()
matrix_source = separation_data.split("def separation :", 1)[1]
bits = re.findall(r"\b(?:true|false)\b", matrix_source)
assert len(bits) == 441
sep = [[bits[21*i+j] == "true" for j in range(21)] for i in range(21)]
assert all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(21)) for i in range(21))
sizes_match = re.search(r"def expectedSizes : Fin 21 → Nat := !\[([^\]]+)\]", factors)
assert sizes_match is not None
sizes = [int(s) for s in sizes_match.group(1).split(",")]
assert len(sizes) == 21
expected_rows = [21, 59, 166, 493, 1383, 4104, 14189]
total_pairs = 0
for k, expected in zip(range(3, 10), expected_rows):
    rows = [["BNADOHVZ".index(x) for x in row] for row in upstream[str(k)]]
    assert len(rows) == expected
    for i, j, a in cert["edits"][str(k)]:
        assert 0 <= i < len(rows) and 0 <= j < k and 0 <= a < 21
        rows[i][j] = a
    assert all(len(row) == k and all(0 <= a < 21 for a in row) for row in rows)
    assert len(set(map(tuple, rows))) == len(rows)
    masks = [[0] * 21 for _ in range(k)]
    weight = 0
    for i, row in enumerate(rows):
        product = 1
        for j, a in enumerate(row):
            masks[j][a] |= 1 << i
            product *= sizes[a]
        weight += product
    assert weight == int(cert["sideCounts"][str(k)][0])
    columns = [[sum(mask[b] for b in range(21) if not sep[a][b])
                for a in range(21)] for mask in masks]
    # Each label mask at a coordinate is disjoint, so sum is OR.
    for i, row in enumerate(rows):
        bit = 1 << i
        conflict = (1 << len(rows)) - 1
        for j, a in enumerate(row):
            assert masks[j][a] & bit
            conflict &= columns[j][a]
        assert conflict == bit, (k, i)
    pairs = len(rows) * (len(rows) - 1) // 2
    total_pairs += pairs
    print(f"Side{k}: {len(rows)} rows; {pairs} pairs; exact weight {weight}; all masks pass")
assert total_pairs == 110168669
print(f"Input audit passed: {total_pairs} side-book pairs; no Lean verification claimed.")
