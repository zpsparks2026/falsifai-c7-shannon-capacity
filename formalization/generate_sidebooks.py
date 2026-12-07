#!/usr/bin/env python3
"""Read only public certificate data and emit Lean side-book obligations.
No search. All separations and J values are rechecked by Lean, not assumed.
New code MIT; side-code data retain LVfa/Inan CC BY 4.0 attribution.
"""
import gzip, json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
certificate = json.loads((root / 'certificate.json').read_text())
with gzip.open(root / 'upstream/data/side_codes.json.gz', 'rt') as f:
    upstream = json.load(f)
out = root / 'formalization/FalsifaiC7/Generated'
out.mkdir(parents=True, exist_ok=True)
imports = []
for k in range(3, 10):
    rows = [[ 'BNADOHVZ'.index(x) for x in row ] for row in upstream[str(k)]]
    for i, j, a in certificate['edits'][str(k)]:
        assert 0 <= i < len(rows) and 0 <= j < k and 0 <= a < 21
        rows[i][j] = a
    assert all(len(row) == k and all(0 <= x < 21 for x in row) for row in rows)
    nums = [sum(x * 21**j for j, x in enumerate(row)) for row in rows]
    assert len(nums) == len(set(nums))
    j = certificate['sideCounts'][str(k)][0]
    m = len(nums)
    # Runs 25/26 established the per-row kernel method on Side3/4/5.
    # Side6 keeps its successful run-29 proofs unchanged. Side7 uses the
    # run-29 kernel-checked conflict-column table for every original row.
    # Preserve the verified first 16-row batch and stage the rest in 32s.
    kernel = k <= 9
    decl = 'def' if kernel else 'opaque'
    proof = 'decide +kernel' if kernel else 'native_decide'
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
    if kernel:
        options += [f'set_option maxHeartbeats {8000000 if k == 3 else 32000000 if k <= 5 else 64000000}']
    data = header + [
        'import FalsifaiC7.WordCheck',
        'import FalsifaiC7.BatchCheck',
        f'namespace {ns}',
        'open FalsifaiC7.WordCheck FalsifaiC7.BatchCheck',
    ] + options
    chunk_size = m if kernel else 128
    chunks = [nums[i:i+chunk_size] for i in range(0, m, chunk_size)]
    for i, chunk in enumerate(chunks):
        data.append(f'def raw{i} : Array Nat := #[' + ', '.join(map(str,chunk)) + ']')
    data += [
        f'{decl} raw : Array Nat := ' + ' ++ '.join(f'raw{i}' for i in range(len(chunks))),
        f'theorem rowCount : raw.size = {m} := by {proof}',
    ]
    if kernel:
        # Same encoded rows, same order; avoid well-founded Array.map reduction
        # on the kernel-checked books. The bound follows from the exact raw count.
        data += [
            f'def rowsVector : Vector (Fin {k} → Fin 21) {m} :=',
            f'  Vector.ofFn (fun i => decode 21 {k} (by decide) (raw[i.val]\' (by rw [rowCount]; exact i.isLt)))',
        ]
    else:
        data += [
            f'def rowsVector : Vector (Fin {k} → Fin 21) {m} :=',
            f'  ⟨raw.map (decode 21 {k} (by decide)), by simpa only [Array.size_map] using rowCount⟩',
        ]
    # Untrusted label-mask hints. Lean checks actual membership at every
    # index before using them. An extra bit cannot hide a conflict.
    masks = [[0] * 21 for _ in range(k)]
    for i, row in enumerate(rows):
        for coord, a in enumerate(row):
            masks[coord][a] |= 1 << i
    def packed(bits):
        if kernel:
            # Direct Nat literals are exactly the same mask as packBits.
            # Side7 exceeds one 512-bit chunk; no bits are discarded.
            assert bits.bit_length() <= m
            return str(bits)
        words = []
        while bits:
            words.append(bits & ((1 << 512) - 1))
            bits >>= 512
        return 'packBits [' + ', '.join(map(str, words)) + ']'
    data += [
        f'{decl} labelBits : Vector (Vector Nat 21) {k} :=',
        '  #v[' + ',\n    '.join('#v[' + ', '.join(packed(x) for x in col) + ']' for col in masks) + ']',
        f'end {ns}',
    ]
    (out / f'Side{k}Data.lean').write_text('\n'.join(data) + '\n')
    # Each batch proves a distinct, adjacent index interval against the whole
    # codebook. Its theorem, not a Boolean claim supplied by the generator,
    # must be imported by the final coverage proof.
    batch_size = 32 if kernel and k > 3 else 512
    ranges = [(lo, min(batch_size, m-lo)) for lo in range(0, m, batch_size)]
    if k in (7, 8, 9):
        # Literal conflict masks are merely hints. The exact vector equality
        # below must be proved by Lean before any kernel batch uses them.
        # The matrix is copied from Factors.separation; a mismatch fails CI.
        sep = [[0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,1,1,1,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1],[0,1,0,1,0,1,0,1,1,1,0,1,1,0,1,1,1,0,0,1,0],[0,1,1,0,0,0,1,1,0,0,1,1,0,1,0,0,0,1,1,0,1],[1,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,1,1,1,1,1,1,0,0,0,0,0,0,0,0],[1,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,1,1,0,1,0,0,0,0,0,0,0,0,1,1,1,0,1,1,1],[0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1],[0,0,0,1,1,1,1,0,0,0,0,0,0,0,1,1,1,0,0,1,0],[0,0,1,1,0,1,0,0,0,0,0,0,0,0,1,1,1,0,1,1,1],[0,0,1,0,1,1,1,0,0,0,0,0,0,1,0,0,0,1,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,0,0,0],[0,1,1,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,0,0,0],[0,1,1,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,1],[0,1,0,1,0,0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,0],[0,1,0,1,0,0,0,1,1,1,0,1,1,0,0,0,1,0,0,1,0],[0,1,1,0,0,0,0,1,0,0,1,1,0,0,0,0,0,1,1,0,0],[0,1,0,1,0,0,0,1,1,1,0,1,1,0,0,0,1,0,0,0,0]]
        cols = []
        for coord in range(k):
            col = []
            for a in range(21):
                bits = 0
                for z in range(21):
                    if not sep[a][z]:
                        bits |= masks[coord][z]
                assert bits.bit_length() <= m
                col.append(bits)
            cols.append(col)
        # Exact integer preflight: every row still has only its own
        # nonseparated index against the entire original book.
        for i, row in enumerate(rows):
            bits = (1 << m) - 1
            for coord, a in enumerate(row):
                assert masks[coord][a] & (1 << i)
                bits &= cols[coord][a]
            assert bits == 1 << i
        colsrc = header + [
            f'import {ns}Data',
            'import FalsifaiC7.SeparationData',
            f'namespace {ns}',
            'open FalsifaiC7.Factors FalsifaiC7.BatchCheck',
        ] + options + [
            f'def checkedColumns : Vector (Vector Nat 21) {k} :=',
            '  #v[' + ',\n    '.join('#v[' + ', '.join(map(str, col)) + ']' for col in cols) + ']',
            'theorem columnsEq : columnsFromLabels separation labelBits = checkedColumns := by decide +kernel',
            '#print axioms columnsEq',
            f'end {ns}',
        ]
        (out / f'Side{k}Columns.lean').write_text('\n'.join(colsrc) + '\n')
        if k == 7:
            ranges = [(0, 16)] + [(lo, min(32, m-lo)) for lo in range(16, m, 32)]
    assert sum(length for _, length in ranges) == m
    assert ranges[0][0] == 0 and all(a + n == b for (a,n),(b,_) in zip(ranges,ranges[1:]))
    assert ranges[-1][0] + ranges[-1][1] == m
    for b, (lo, length) in enumerate(ranges):
        hi = lo + length
        part = header + [
            f'import {ns}Data',
            'import FalsifaiC7.SeparationData',
            f'namespace {ns}',
            'open FalsifaiC7.Factors FalsifaiC7.BatchCheck',
        ] + options
        if k in (7, 8, 9):
            part.insert(len(header)+1, f'import {ns}Columns')
        if (k == 7 and b >= 9) or k in (8, 9):
            # Avoid repeatedly reducing Vector.ofFn at a high global row index.
            # Prove the raw lookup once and transport both original checks to
            # the same literal decoded word. No unchecked row hints.
            # Decide closed literal propositions OUTSIDE the dependent
            # rewrite context (run 32: free variables in the rewritten goal).
            decode = f'FalsifaiC7.WordCheck.decode 21 {k} (by decide)'
            for idx in range(lo, hi):
                z = nums[idx]
                part += [
                    f'private theorem literalCover{idx} : (List.finRange {k}).all (fun c : Fin {k} => labelBits[c.val][({decode} {z} c).val].testBit {idx}) = true := by decide +kernel',
                    f'private theorem literalMask{idx} : FalsifaiC7.FastCheck.rowMask {m} checkedColumns ({decode} {z}) = 2 ^ {idx} := by decide +kernel',
                ]
            part += [
                f'theorem batchCheck{b} : checkRange separation rowsVector labelBits {lo} {length} (by decide) = true := by',
                '  unfold checkRange',
                '  rw [columnsEq]',
                '  apply List.all_eq_true.mpr',
                '  intro t ht',
                '  clear ht',
                '  fin_cases t',
            ]
            for idx in range(lo, hi):
                z = nums[idx]
                decode = f'FalsifaiC7.WordCheck.decode 21 {k} (by decide)'
                part += [
                    f'  · change checkAt rowsVector labelBits checkedColumns (⟨{idx}, by decide⟩ : Fin {m}) = true',
                    f"    have hraw : raw[{idx}]'(by rw [rowCount]; decide) = {z} := by decide +kernel",
                    f'    have hword : rowsVector[{idx}] = {decode} {z} := by',
                    '      simp only [rowsVector, Vector.getElem_ofFn] <;>',
                    f'        exact congrArg ({decode}) hraw',
                    f'    change ((List.finRange {k}).all (fun c => labelBits[c.val][(rowsVector[{idx}] c).val].testBit {idx}) &&',
                    f'      (FalsifaiC7.FastCheck.rowMask {m} checkedColumns rowsVector[{idx}] == 2 ^ {idx})) = true',
                    '    simp only [hword, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>',
                    f'      exact ⟨literalCover{idx}, literalMask{idx}⟩',
                ]
        elif kernel:
            part += [
                f'theorem batchCheck{b} : checkRange separation rowsVector labelBits {lo} {length} (by decide) = true := by',
                '  unfold checkRange',
                *(['  rw [columnsEq]'] if k == 7 else []),
                '  apply List.all_eq_true.mpr',
                '  intro t ht',
                '  clear ht',
                '  fin_cases t <;>',
                '    simp only [checkAt, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>',
                '    constructor <;> decide +kernel',
            ]
        else:
            part += [
                f'theorem batchCheck{b} : checkRange separation rowsVector labelBits {lo} {length} (by decide) = true := by native_decide',
            ]
        part += [
            f'theorem batchCovered{b} : RangeOK separation rowsVector labelBits {lo} {hi} :=',
            f'  checkRange_sound separation rowsVector labelBits {lo} {length} (by decide) batchCheck{b}',
            f'#print axioms batchCovered{b}',
            f'end {ns}',
        ]
        (out / f'Side{k}Batch{b}.lean').write_text('\n'.join(part) + '\n')
    sep = header + [
        f'import {ns}Batch{b}' for b in range(len(ranges))
    ] + [
        f'namespace {ns}',
        'open ShannonBounds FalsifaiC7.Factors FalsifaiC7.BatchCheck',
    ] + options + [
        'theorem sepIrrefl : ∀ a : Fin 21, separation a a = false := by decide',
        f'theorem covered0 : RangeOK separation rowsVector labelBits 0 {ranges[0][1]} := batchCovered0',
    ]
    for b, (lo, length) in enumerate(ranges[1:], 1):
        sep += [
            f'theorem covered{b} : RangeOK separation rowsVector labelBits 0 {lo+length} :=',
            f'  joinRanges separation rowsVector labelBits covered{b-1} batchCovered{b}',
        ]
    sep += [
        f'theorem allCovered : RangeOK separation rowsVector labelBits 0 {m} := covered{len(ranges)-1}',
        f'def code : ShannonBounds.Code (Fin 21) separation {k} := codeOfRanges separation sepIrrefl rowsVector labelBits allCovered',
        '#print axioms allCovered',
        '#print axioms code',
        f'end {ns}',
    ]
    (out / f'Side{k}Separation.lean').write_text('\n'.join(sep) + '\n')
    weight = header + [
        f'import {ns}Separation',
        'import FalsifaiC7.FactorMasks',
        f'namespace {ns}',
        'open ShannonBounds FalsifaiC7.Factors FalsifaiC7.FactorMasks',
        'open scoped BigOperators',
    ] + options + [
        f'theorem weightSum : (∑ x ∈ code.C, ∏ i, expectedSizes (x i)) = {j} := by {proof}',
        f'theorem physicalSize : (codeSet realisation code).card = {j} := by',
        '  rw [card_codeSet]',
        '  simpa only [Realisation.w, realisation, allSizes] using weightSum',
        'theorem physicalIndependence :',
        f'    (SimpleGraph.strongPower ShannonBounds.BaseC7.G5 {k}).IsIndepSet ↑(codeSet realisation code) :=',
        '  isIndepSet_codeSet realisation code',
        f'theorem transformedPhysicalSize : (codeSet transformedRealisation code).card = {j} := by',
        '  rw [card_codeSet]',
        '  simpa only [Realisation.w, transformedRealisation, transformedSize] using weightSum',
        'theorem transformedPhysicalIndependence :',
        f'    (SimpleGraph.strongPower ShannonBounds.BaseC7.G5 {k}).IsIndepSet ↑(codeSet transformedRealisation code) :=',
        '  isIndepSet_codeSet transformedRealisation code',
        '#print axioms physicalSize',
        '#print axioms physicalIndependence',
        '#print axioms transformedPhysicalSize',
        '#print axioms transformedPhysicalIndependence',
        f'end {ns}',
    ]
    if k == 7:
        from generate_side7_arithmetic import emit_side7
        emit_side7(root, out, rows, nums, certificate)
        weight.insert(len(header)+1, f'import {ns}WeightParts')
        old = f'theorem weightSum : (∑ x ∈ code.C, ∏ i, expectedSizes (x i)) = {j} := by {proof}'
        weight[weight.index(old)] = old.replace(f'by {proof}', 'side7WeightChecked')
    if k == 8:
        from generate_side8_arithmetic import emit_side8
        emit_side8(root, out, rows, nums, certificate)
        weight.insert(len(header)+1, f'import {ns}WeightParts')
        old = f'theorem weightSum : (∑ x ∈ code.C, ∏ i, expectedSizes (x i)) = {j} := by {proof}'
        weight[weight.index(old)] = old.replace(f'by {proof}', 'side8WeightChecked')
    if k == 9:
        from generate_side9_arithmetic import emit_side9
        emit_side9(root, out, rows, nums, certificate)
        weight.insert(len(header)+1, f'import {ns}WeightParts')
        old = f'theorem weightSum : (∑ x ∈ code.C, ∏ i, expectedSizes (x i)) = {j} := by {proof}'
        weight[weight.index(old)] = old.replace(f'by {proof}', 'side9WeightChecked')
    (out / f'Side{k}.lean').write_text('\n'.join(weight) + '\n')
    imports.append(f'import {ns}')
    print(f'Side{k}: {m} rows; {len(ranges)} independently checked intervals, {m*(m-1)//2} unordered pairs')
(root / 'formalization/FalsifaiC7/GeneratedSides.lean').write_text('\n'.join(imports) + '\n')
print('Generated batched exact side-book proof obligations. No Lean verification claimed by generator.')
