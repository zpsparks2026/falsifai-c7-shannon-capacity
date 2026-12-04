#!/usr/bin/env python3
"""Read only public certificate data and emit Lean side-book obligations.
No search. All separations and J values are rechecked by Lean, not assumed.
New code MIT; side-code data retain LVfa/Inan CC BY 4.0 attribution.
"""
import gzip, json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
c = json.loads((root / 'certificate.json').read_text())
with gzip.open(root / 'upstream/data/side_codes.json.gz', 'rt') as f:
    upstream = json.load(f)
out = root / 'formalization/FalsifaiC7/Generated'
out.mkdir(parents=True, exist_ok=True)
imports = []
for k in range(3, 10):
    rows = [[ 'BNADOHVZ'.index(x) for x in row ] for row in upstream[str(k)]]
    for i, j, a in c['edits'][str(k)]:
        assert 0 <= i < len(rows) and 0 <= j < k and 0 <= a < 21
        rows[i][j] = a
    assert all(len(row) == k and all(0 <= x < 21 for x in row) for row in rows)
    nums = [sum(x * 21**j for j, x in enumerate(row)) for row in rows]
    assert len(nums) == len(set(nums))
    j = c['sideCounts'][str(k)][0]
    ns = f'FalsifaiC7.Generated.Side{k}'
    lines = [
        '/- Generated solely from the public C7 certificate and pinned LVfa/Inan side lists.',
        '   Data CC BY 4.0; see ATTRIBUTION.md and upstream notices. New proof code MIT. -/',
        'import FalsifaiC7.Factors',
        'import FalsifaiC7.FastCheck',
        f'namespace {ns}',
        'open ShannonBounds FalsifaiC7.Factors FalsifaiC7.WordCheck',
        'open scoped BigOperators',
        'set_option maxRecDepth 1000000',
        'set_option maxHeartbeats 0',
        'set_option synthInstance.maxSize 8000',
        'set_option exponentiation.threshold 30000',
        'theorem sepIrrefl : ∀ a : Fin 21, separation a a = false := by native_decide',
    ]
    chunks = [nums[i:i+128] for i in range(0, len(nums), 128)]
    for i, chunk in enumerate(chunks):
        lines.append(f'def raw{i} : List Nat := [' + ', '.join(map(str,chunk)) + ']')
    lines += [
        'def raw : List Nat := ' + ' ++ '.join(f'raw{i}' for i in range(len(chunks))),
        f'def rows : List (Fin {k} → Fin 21) := raw.map (decode 21 {k} (by decide))',
        f'theorem rowCount : rows.length = {len(nums)} := by native_decide',
        f'def rowsVector : Vector (Fin {k} → Fin 21) rows.length := ⟨rows.toArray, by simp⟩',
        'theorem checked : FalsifaiC7.FastCheck.fastCheck separation rowsVector = true := by native_decide',
        f'def code : ShannonBounds.Code (Fin 21) separation {k} := FalsifaiC7.FastCheck.codeOfVector separation sepIrrefl rowsVector checked',
        f'theorem weightSum : (∑ x ∈ code.C, ∏ i, expectedSizes (x i)) = {j} := by native_decide',
        f'theorem physicalSize : (codeSet realisation code).card = {j} := by',
        '  rw [card_codeSet]',
        '  simpa [Realisation.w, realisation, allSizes] using weightSum',
        'theorem physicalIndependence :',
        f'    (SimpleGraph.strongPower ShannonBounds.BaseC7.G5 {k}).IsIndepSet ↑(codeSet realisation code) :=',
        '  isIndepSet_codeSet realisation code',
        '#print axioms physicalSize',
        '#print axioms physicalIndependence',
        f'end {ns}',
    ]
    (out / f'Side{k}.lean').write_text('\n'.join(lines) + '\n')
    imports.append(f'import {ns}')
(root / 'formalization/FalsifaiC7/GeneratedSides.lean').write_text('\n'.join(imports) + '\n')
print('Generated seven exact side-book proof obligations; no verification claimed by generator.')
