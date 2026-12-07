#!/usr/bin/env python3
"""Emit exact Side9 weight and physical-Q chunk proofs; all hints checked in Lean.
No optimization, new input, or unchecked numerical assumption.
"""
import math
import re


def emit_side9(root, out, rows, nums, certificate):
    assert len(rows) == len(nums) == 14189
    assert all(len(row) == 9 for row in rows)
    fs = (root / 'formalization/FalsifaiC7/Factors.lean').read_text()
    ms = (root / 'formalization/FalsifaiC7/FactorMasks.lean').read_text()
    sizes = [int(x) for x in re.search(
        r'def expectedSizes : Fin 21 → Nat := !\[([^\]]+)\]', fs).group(1).split(',')]
    hs = ms.split('def expected :', 1)[1].split('theorem histMatches', 1)[0]
    hist = [tuple(map(int, g)) for g in re.findall(
        r'⟨\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\s*⟩', hs)]
    assert len(sizes) == len(hist) == 21

    def mul(a, b):
        c = [0, 0, 0, 0]
        for i in range(4):
            for j in range(4):
                e = bool((i & 1 and j & 1) or (i & 2 and j & 2))
                o = bool((i & 1 and j & 2) or (i & 2 and j & 1))
                c[int(e) + 2*int(o)] += a[i]*b[j]
        return c

    weights, qs = [], []
    for row in rows:
        weights.append(math.prod(sizes[a] for a in row))
        h = hist[row[0]]
        for a in row[1:]:
            h = mul(h, hist[a])
        qs.append(h[0] + h[2])
    total_w, total_q = map(int, certificate['sideCounts']['9'])
    assert sum(weights) == total_w and sum(qs) == total_q
    # Literal chunk lists are hints. Lean proves their exact concatenation
    # equals raw.toList and proves each arithmetic subtotal.
    chunks = [(i, min(i+32, len(nums))) for i in range(0, len(nums), 32)]
    assert len(chunks) == 444
    ns = 'FalsifaiC7.Generated.Side9'
    opt = ['set_option maxRecDepth 1000000', 'set_option maxHeartbeats 64000000',
           'set_option synthInstance.maxSize 8000', 'set_option exponentiation.threshold 30000']
    def write(suffix, imports, body):
        lines = ['/- Frozen Side9 arithmetic; generated proof code MIT. -/']
        lines += [f'import {x}' for x in imports]
        lines += [f'namespace {ns}',
                  'open FalsifaiC7.WordCheck FalsifaiC7.BatchCheck FalsifaiC7.Factors',
                  'open FalsifaiC7.PhysicalParity FalsifaiC7.Parity',
                  'open scoped BigOperators'] + opt + body + [f'end {ns}']
        (out / f'Side9{suffix}.lean').write_text('\n'.join(lines) + '\n')

    body = [
        'private theorem decodedList {α : Type*} {m : Nat} (a : Array Nat)',
        '    (ha : a.size = m) (f : Nat → α) :',
        "    (Vector.ofFn (fun i : Fin m => f (a[i.val]'(by rw [ha]; exact i.isLt)))).toList =",
        '      a.toList.map f := by',
        '  apply List.ext_getElem',
        '  · simp [ha]',
        '  · intro i hi hj',
        '    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, Array.getElem_toList]',
        'private theorem rowsToRawList : rowsVector.toList = raw.toList.map (decode 21 9 (by decide)) :=',
        '  decodedList raw rowCount (decode 21 9 (by decide))',
        'private theorem sumCodeRows {n k m : Nat} (sep : Fin n → Fin n → Bool)',
        '    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)',
        '    (labels : Vector (Vector Nat n) k) (h : RangeOK sep rows labels 0 m)',
        '    (f : (Fin k → Fin n) → Nat) :',
        '    (∑ x ∈ (codeOfRanges sep hirr rows labels h).C, f x) = (rows.toList.map f).sum := by',
        '  change (Multiset.map f (rows.toList : Multiset (Fin k → Fin n))).sum = _',
        '  rw [Multiset.map_coe, Multiset.sum_coe]',
        'theorem side9SumRaw (f : (Fin 9 → Fin 21) → Nat) :',
        '    (∑ x ∈ code.C, f x) = (raw.toList.map (fun z => f (decode 21 9 (by decide) z))).sum := by',
        '  calc',
        '    (∑ x ∈ code.C, f x) = (rowsVector.toList.map f).sum :=',
        '      sumCodeRows separation sepIrrefl rowsVector labelBits allCovered f',
        '    _ = _ := by simp only [rowsToRawList, List.map_map, Function.comp_def]',
        'def side9WeightAt (z : Nat) : Nat := ∏ i : Fin 9, expectedSizes (decode 21 9 (by decide) z i)',
        'def side9QAt (z : Nat) : Nat := (rowProfile 8 (decode 21 9 (by decide) z)).avoid',
    ]
    body += ['#print axioms side9SumRaw']
    write('ArithmeticTransport', [ns+'Separation', 'FalsifaiC7.PhysicalParity'], body)
    # Keep the exact original raw array and row proofs. The 444 literal lists
    # are checked against bounded extracts, then joined symbolically.
    body = []
    for b, (lo, hi) in enumerate(chunks):
        body.append(f'def arithmeticChunk{b} : List Nat := [' + ', '.join(map(str, nums[lo:hi])) + ']')
    write('RawChunkData', [ns+'ArithmeticTransport'], body)
    groups = []
    for g, start in enumerate(range(0, len(chunks), 8)):
        body = []
        suffix = f'RawPart{g}'
        groups.append(ns+suffix)
        for b in range(start, min(start+8, len(chunks))):
            lo, hi = chunks[b]
            if 34 <= g <= 54:
                # Avoid reducing the full extract loop. Kernel checks each
                # indexed equality against the same raw array and literal list.
                body += [
                    f'theorem side9RawPart{b} : (raw.extract {lo} {hi}).toList = arithmeticChunk{b} := by',
                    '  apply List.ext_getElem',
                    f'  · rw [Array.length_toList, Array.size_extract_of_le (by rw [rowCount]; decide : {hi} ≤ raw.size)]',
                    '    rfl',
                    '  · intro i hi hj',
                    f'    have hlt : i < {hi-lo} := hj',
                    '    simp only [Array.getElem_toList, Array.getElem_extract]',
                    '    interval_cases i <;> rfl',
                    f'#print axioms side9RawPart{b}',
                ]
            else:
                body += [
                    f'theorem side9RawPart{b} : (raw.extract {lo} {hi}).toList = arithmeticChunk{b} := by decide +kernel',
                    f'#print axioms side9RawPart{b}',
                ]
        write(suffix, [ns+'RawChunkData'], body)
    body = [
        'private theorem joinRawSlices (a : Array Nat) (lo mid hi : Nat)',
        '    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (xs ys : List Nat)',
        '    (hx : (a.extract lo mid).toList = xs) (hy : (a.extract mid hi).toList = ys) :',
        '    (a.extract lo hi).toList = xs ++ ys := by',
        '  have h : a.extract lo mid ++ a.extract mid hi = a.extract lo hi := by',
        '    simpa only [Nat.min_eq_left h1, Nat.max_eq_right h2] using',
        '      (Array.extract_append_extract (as := a) (i := lo) (j := mid) (k := hi))',
        '  rw [← h, Array.toList_append, hx, hy]',
    ]
    def join(lo, hi):
        if hi == lo+1:
            return f'arithmeticChunk{lo}', f'side9RawPart{lo}'
        mid = (lo+hi)//2
        left, lt = join(lo, mid)
        right, rt = join(mid, hi)
        expr = f'({left} ++ {right})'
        a, b, c = chunks[lo][0], chunks[mid][0], chunks[hi-1][1]
        name = f'rawJoin{lo}_{hi}'
        body.extend([
            f'private theorem {name} : (raw.extract {a} {c}).toList = {expr} :=',
            f'  joinRawSlices raw {a} {b} {c} (by decide) (by decide) _ _ {lt} {rt}',
        ])
        return expr, name
    expr, name = join(0, len(chunks))
    body += [
        f'theorem side9RawChunks : raw.toList = {expr} := by',
        '  have h : raw.extract 0 14189 = raw := Array.extract_eq_self_of_le (by rw [rowCount])',
        f'  simpa only [h] using {name}',
        '#print axioms side9RawChunks',
    ]
    # Preserve the previously verified indexed construction as a fallback.
    write('ArithmeticIndexedFallback', groups,
          [line.replace('side9RawChunks', 'side9RawChunksIndexed') for line in body])
    # The same ordered literal list and balanced append are definitionally
    # equal, as in the successful terminal structural proof in run 40.
    write('ArithmeticData', [ns+'RawChunkData'], [
        f'theorem side9RawChunks : raw.toList = {expr} := by',
        '  rfl',
        '#print axioms side9RawChunks',
    ])
    for kind, values, func, total, rowfunc, theorem in [
        ('Weight', weights, 'side9WeightAt', total_w, 'fun x => ∏ i : Fin 9, expectedSizes (x i)', 'side9WeightChecked'),
        ('Q', qs, 'side9QAt', total_q, 'fun x => (rowProfile 8 x).avoid', 'side9QChecked'),
    ]:
        names = []
        groups = []
        for g, start in enumerate(range(0, len(chunks), 8)):
            lines = []
            suffix = f'{kind}Part{g}'
            groups.append(ns+suffix)
            for b in range(start, min(start+8, len(chunks))):
                lo, hi = chunks[b]
                name = f'side9{kind}Part{b}'
                names.append(name)
                lines += [
                    f'theorem {name} : (arithmeticChunk{b}.map {func}).sum = {sum(values[lo:hi])} := by decide +kernel',
                    f'#print axioms {name}',
                ]
            write(suffix, [ns+'ArithmeticData'], lines)
        summand = rowfunc.removeprefix('fun x => ')
        lines = [
            f'theorem {theorem} : (∑ x ∈ code.C, {summand}) = {total} := by',
            f'  rw [side9SumRaw ({rowfunc})]',
            f'  change (raw.toList.map {func}).sum = {total}',
            '  simp only [side9RawChunks, List.map_append, List.sum_append,',
            '    ' + ', '.join(names) + '] <;> decide +kernel',
            f'#print axioms {theorem}',
        ]
        write(kind+'Parts', groups, lines)
    print(f'Side9 arithmetic preflight: 444 chunks, {len(rows)} exact rows, weight {total_w}, Q {total_q}. Lean checks remain required.')
