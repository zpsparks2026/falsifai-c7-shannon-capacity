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
    m = len(nums)
    ns = f'FalsifaiC7.Generated.Side{k}'
    header = [
        '/- Generated solely from the frozen public C7 certificate and LVfa/Inan inputs.',
        '   Data CC BY 4.0; see ATTRIBUTION.md and upstream notices. New proof code MIT. -/',
    ]
    options = [
        'set_option maxRecDepth 1000000',
        'set_option maxHeartbeats 0',
        'set_option synthInstance.maxSize 8000',
        'set_option exponentiation.threshold 30000',
    ]
    # Explicit, checked vector length. Do not put a 14,189-element reducible
    # list-length computation in the type of every downstream proof term.
    data = header + [
        'import FalsifaiC7.WordCheck',
        f'namespace {ns}',
        'open FalsifaiC7.WordCheck',
    ] + options
    chunks = [nums[i:i+128] for i in range(0, m, 128)]
    for i, chunk in enumerate(chunks):
        data.append(f'def raw{i} : Array Nat := #[' + ', '.join(map(str,chunk)) + ']')
    data += [
        'opaque raw : Array Nat := ' + ' ++ '.join(f'raw{i}' for i in range(len(chunks))),
        f'theorem rowCount : raw.size = {m} := by native_decide',
        f'def rowsVector : Vector (Fin {k} → Fin 21) {m} :=',
        f'  ⟨raw.map (decode 21 {k} (by decide)), by simpa only [Array.size_map] using rowCount⟩',
        f'end {ns}',
    ]
    (out / f'Side{k}Data.lean').write_text('\n'.join(data) + '\n')
    # Each stage is independently compiled and logged; only the validated
    # checker constructs the Code. The generator supplies no separation axiom.
    sep = header + [
        f'import {ns}Data',
        'import FalsifaiC7.Factors',
        'import FalsifaiC7.FastCheck',
        f'namespace {ns}',
        'open ShannonBounds FalsifaiC7.Factors',
    ] + options + [
        'theorem sepIrrefl : ∀ a : Fin 21, separation a a = false := by native_decide',
        'theorem checked : FalsifaiC7.FastCheck.fastCheck separation rowsVector = true := by native_decide',
        f'def code : ShannonBounds.Code (Fin 21) separation {k} := FalsifaiC7.FastCheck.codeOfVector separation sepIrrefl rowsVector checked',
        '#print axioms checked',
        '#print axioms code',
        f'end {ns}',
    ]
    (out / f'Side{k}Separation.lean').write_text('\n'.join(sep) + '\n')
    weight = header + [
        f'import {ns}Separation',
        f'namespace {ns}',
        'open ShannonBounds FalsifaiC7.Factors',
        'open scoped BigOperators',
    ] + options + [
        f'theorem weightSum : (∑ x ∈ code.C, ∏ i, expectedSizes (x i)) = {j} := by native_decide',
        f'theorem physicalSize : (codeSet realisation code).card = {j} := by',
        '  rw [card_codeSet]',
        '  simpa only [Realisation.w, realisation, allSizes] using weightSum',
        'theorem physicalIndependence :',
        f'    (SimpleGraph.strongPower ShannonBounds.BaseC7.G5 {k}).IsIndepSet ↑(codeSet realisation code) :=',
        '  isIndepSet_codeSet realisation code',
        '#print axioms physicalSize',
        '#print axioms physicalIndependence',
        f'end {ns}',
    ]
    (out / f'Side{k}.lean').write_text('\n'.join(weight) + '\n')
    imports.append(f'import {ns}')
(root / 'formalization/FalsifaiC7/GeneratedSides.lean').write_text('\n'.join(imports) + '\n')
print('Generated seven exact side-book obligations in independently compiled data, separation and weight stages.')
