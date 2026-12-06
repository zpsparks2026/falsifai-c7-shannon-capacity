#!/usr/bin/env python3
"""Candidate kernel-only terminal checker for the unchanged frozen C7 certificate.

Uses generate_recursive.reconstruct for the same rows, token relation and mass.
No search, new numerical claims, weakened checks or external validation claims.
The Side9 strategy is extended to sparse, interned literal conflict masks with
independently kernel-checked column equalities. All generated hints are untrusted.
New proof code MIT; original upstream attribution and licenses retained.
"""
import sys
from generate_recursive import ROOT, WIDTHS, load, reconstruct, product


def emit_terminal_kernel(spec):
    out = ROOT / "formalization/FalsifaiC7/GeneratedTerminal"
    out.mkdir(parents=True, exist_ok=True)
    rows, ports, masks, reasons = (spec[x] for x in ("rows", "ports", "masks", "reasons"))
    n, m, k = len(ports), len(rows), len(WIDTHS)
    assert (n, m, k) == (87, 22001, 10)
    assert sum(WIDTHS) == 700
    assert m * (m - 1) // 2 == 242011000
    assert len(masks) == k and all(len(col) == n for col in masks)
    # A 22001-bit Nat requires at most 6623 decimal digits. Explicitly bound
    # conversion for Python >=3.11; do not globally disable the safety limit.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(7000)

    ns = "FalsifaiC7.GeneratedTerminal"
    opt = ["set_option maxRecDepth 1000000", "set_option maxHeartbeats 0",
           "set_option synthInstance.maxSize 8000", "set_option exponentiation.threshold 50000"]
    kernel_opt = opt + ["set_option maxHeartbeats 64000000"]
    nums = [sum(a * n**j for j, a in enumerate(row)) for row in rows]
    assert len(set(nums)) == m
    assert all(len(row) == k and all(0 <= a < n for a in row) for row in rows)

    def table(xs):
        return "#v[" + ", ".join(map(str, xs)) + "]"

    def emit_module(name, imports, body, *, kernel=True, extra=()):
        # Metadata modules preserve the original generated source formatting.
        lines = ["import " + p for p in imports] + [
            f"namespace {ns}", "open FalsifaiC7.BatchCheck FalsifaiC7.WordCheck"
        ] + list(extra) + (kernel_opt if kernel else opt) + body + [f"end {ns}"]
        (out / (name + ".lean")).write_text("\n".join(lines) + "\n")

    widths = [p["width"] for p in ports]
    values = [p["w"] for p in ports]
    relation = [sum(1 << b for b in range(n) if (a,b) in reasons) for a in range(n)]
    assert all((a,a) not in reasons for a in range(n))
    assert all((b,a) in reasons and widths[a] == widths[b] for a,b in reasons)
    assert len(reasons) == 496
    emit_module("TokenWidths", ["FalsifaiC7.BatchCheck"], [
        f"def tokenWidthTable : Vector Nat {n} := " + table(widths),
        f"def tokenWidth (a : Fin {n}) : Nat := tokenWidthTable[a.val]'a.isLt",
        f"example : tokenWidth 0 = {widths[0]} := by rfl",
        f"example : tokenWidth {n-1} = {widths[-1]} := by rfl",
    ], kernel=False)
    emit_module("TokenWeights", ["FalsifaiC7.BatchCheck"], [
        f"def tokenWeightTable : Vector Nat {n} := " + table(values),
        f"def tokenWeight (a : Fin {n}) : Nat := tokenWeightTable[a.val]'a.isLt",
        f"example : tokenWeight 0 = {values[0]} := by rfl",
        f"example : tokenWeight {n-1} = {values[-1]} := by rfl",
    ], kernel=False)
    emit_module("TokenMasks", ["FalsifaiC7.BatchCheck"], [
        f"def sepMasksTable : Vector Nat {n} := " + table(relation),
        f"def sepMasks (a : Fin {n}) : Nat := sepMasksTable[a.val]'a.isLt",
        f"def sep (a b : Fin {n}) : Bool := (sepMasks a).testBit b.val",
    ], kernel=False)
    emit_module("Tokens", [ns+".TokenWidths", ns+".TokenWeights", ns+".TokenMasks",
                           "FalsifaiC7.TerminalBridge"], [
        f"def alignedWeight (i : Fin 10) (a : Fin {n}) : Nat :=",
        "  if tokenWidth a = FalsifaiC7.widths i then tokenWeight a else 0",
        "theorem sepIrrefl : ∀ a, sep a a = false := by decide +kernel",
        "#print axioms sepIrrefl",
    ])

    # Same little-endian base-87 numerals, same order. Transparent literal
    # array, then the already accepted Vector.ofFn lookup transport.
    emit_module("Raw0", ["FalsifaiC7.BatchCheck"], [
        "def raw : Array Nat := #[" + ", ".join(map(str, nums)) + "]",
    ])
    for c, col in enumerate(masks):
        assert all(0 <= z < 1 << m for z in col)
        emit_module(f"Masks{c}", ["FalsifaiC7.BatchCheck"], [
            f"def column{c} : Vector Nat {n} := " + table(col),
        ])
    emit_module("Data", [ns+".Tokens", ns+".Raw0"] +
                [ns+f".Masks{c}" for c in range(k)], [
        f"theorem rowCount : raw.size = {m} := by decide +kernel",
        f"def rowsVector : Vector (Fin {k} → Fin {n}) {m} :=",
        f"  Vector.ofFn (fun i => decode {n} {k} (by decide) (raw[i.val]'(by rw [rowCount]; exact i.isLt)))",
        f"def labelBits : Vector (Vector Nat {n}) {k} :=",
        "  " + table([f"column{c}" for c in range(k)]),
        "#print axioms rowCount",
    ])

    # Exact bitset preflight. Full-book comparison at every row; sparse
    # storage and sharing duplicate literals do not restrict the pair set.
    cols = []
    for col in masks:
        cc = []
        for a in range(n):
            bits = 0
            for b, z in enumerate(col):
                if (a,b) not in reasons:
                    bits |= z
            cc.append(bits)
        cols.append(cc)
    full = (1 << m) - 1
    for i, row in enumerate(rows):
        b = full
        for c, a in enumerate(row):
            assert masks[c][a] & (1 << i)
            b &= cols[c][a]
        assert b == 1 << i

    # Most of the 870 columns coincide, particularly unused-width tokens.
    # Store each exact Nat only once. Every table entry still checked.
    unique = list(dict.fromkeys(x for col in cols for x in col))
    assert len(unique) == 107
    ids = {x: f"conflictMask{i}" for i, x in enumerate(unique)}
    assert max(len(str(x)) for x in unique) <= 6623
    emit_module("ColumnHints", [ns+".Data"], [
        f"def {ids[x]} : Nat := {x}" for x in unique
    ] + [
        f"def checkedColumns : Vector (Vector Nat {n}) {k} :=",
        "  " + table([table([ids[x] for x in col]) for col in cols]),
    ])
    # Split the much larger 87-label table proof into ten closed coordinate
    # checks. Use Vector.getElem_ofFn before kernel evaluation to avoid
    # reconstructing all ten coordinates at every proof.
    for c in range(k):
        emit_module(f"ColumnCheck{c}", [ns+".ColumnHints"], [
            f"theorem columnEq{c} : (columnsFromLabels sep labelBits)[{c}] = checkedColumns[{c}] := by",
            "  simp only [columnsFromLabels, Vector.getElem_ofFn] <;> decide +kernel",
            f"#print axioms columnEq{c}",
        ])
    emit_module("Columns", [ns+f".ColumnCheck{c}" for c in range(k)], [
        f"private theorem columnsEqFin (c : Fin {k}) :",
        "    (columnsFromLabels sep labelBits)[c.val] = checkedColumns[c.val] := by",
        "  fin_cases c",
        *[f"  · exact columnEq{c}" for c in range(k)],
        "theorem columnsEq : columnsFromLabels sep labelBits = checkedColumns := by",
        "  apply Vector.ext",
        "  intro i hi",
        "  exact columnsEqFin ⟨i, hi⟩",
        "#print axioms columnsEq",
    ])

    # Identical obligations and checked transport as the accepted Side8
    # implementation, now over the original terminal relation.
    batches = [(lo, min(32, m-lo)) for lo in range(0, m, 32)]
    assert len(batches) == 688 and batches[-1] == (21984,17)
    assert all(a+l == b for (a,l),(b,_) in zip(batches, batches[1:]))
    decode = f"FalsifaiC7.WordCheck.decode {n} {k} (by decide)"
    for b, (lo, length) in enumerate(batches):
        hi = lo + length
        lines = []
        for idx in range(lo, hi):
            z = nums[idx]
            lines += [
                f"private theorem literalCover{idx} : (List.finRange {k}).all (fun c : Fin {k} => labelBits[c.val][({decode} {z} c).val].testBit {idx}) = true := by decide +kernel",
                f"private theorem literalMask{idx} : FalsifaiC7.FastCheck.rowMask {m} checkedColumns ({decode} {z}) = 2 ^ {idx} := by decide +kernel",
            ]
        lines += [
            f"theorem batchCheck{b} : checkRange sep rowsVector labelBits {lo} {length} (by decide) = true := by",
            "  unfold checkRange",
            "  rw [columnsEq]",
            "  apply List.all_eq_true.mpr",
            "  intro t ht",
            "  clear ht",
            "  fin_cases t",
        ]
        for idx in range(lo, hi):
            z = nums[idx]
            lines += [
                f"  · change checkAt rowsVector labelBits checkedColumns (⟨{idx}, by decide⟩ : Fin {m}) = true",
                f"    have hraw : raw[{idx}]'(by rw [rowCount]; decide) = {z} := by decide +kernel",
                f"    have hword : rowsVector[{idx}] = {decode} {z} := by",
                "      simp only [rowsVector, Vector.getElem_ofFn] <;>",
                f"        exact congrArg ({decode}) hraw",
                f"    change ((List.finRange {k}).all (fun c => labelBits[c.val][(rowsVector[{idx}] c).val].testBit {idx}) &&",
                f"      (FalsifaiC7.FastCheck.rowMask {m} checkedColumns rowsVector[{idx}] == 2 ^ {idx})) = true",
                "    simp only [hword, Bool.and_eq_true, Nat.beq_eq_true_eq] <;>",
                f"      exact ⟨literalCover{idx}, literalMask{idx}⟩",
            ]
        lines += [
            f"theorem batchCovered{b} : RangeOK sep rowsVector labelBits {lo} {hi} :=",
            f"  checkRange_sound sep rowsVector labelBits {lo} {length} (by decide) batchCheck{b}",
            f"#print axioms batchCovered{b}",
        ]
        emit_module(f"Batch{b}", [ns+".Columns"], lines)
    lines = [f"theorem covered0 : RangeOK sep rowsVector labelBits 0 {batches[0][1]} := batchCovered0"]
    for b, (lo, length) in enumerate(batches[1:], 1):
        lines += [
            f"theorem covered{b} : RangeOK sep rowsVector labelBits 0 {lo+length} :=",
            f"  joinRanges sep rowsVector labelBits covered{b-1} batchCovered{b}",
        ]
    lines += [
        f"theorem allCovered : RangeOK sep rowsVector labelBits 0 {m} := covered{len(batches)-1}",
        f"def code : ShannonBounds.Code (Fin {n}) sep {k} := codeOfRanges sep sepIrrefl rowsVector labelBits allCovered",
        "#print axioms allCovered", "#print axioms code",
    ]
    emit_module("Separation", [ns+f".Batch{b}" for b in range(len(batches))], lines,
                extra=("open ShannonBounds", "open scoped BigOperators"))

    # Exact original alignedWeight sum. Grouped chunks keep final
    # simplification depth small: 688 chunks, 86 groups of eight.
    assert all(widths[a] == WIDTHS[c] for row in rows for c,a in enumerate(row))
    row_weights = [product(values[a] for a in row) for row in rows]
    assert sum(row_weights) == spec["mass"]
    body = [
        "private theorem decodedList {α : Type*} {m : Nat} (a : Array Nat)",
        "    (ha : a.size = m) (f : Nat → α) :",
        "    (Vector.ofFn (fun i : Fin m => f (a[i.val]'(by rw [ha]; exact i.isLt)))).toList =",
        "      a.toList.map f := by",
        "  apply List.ext_getElem",
        "  · simp [ha]",
        "  · intro i hi hj",
        "    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, Array.getElem_toList]",
        f"private theorem rowsToRawList : rowsVector.toList = raw.toList.map (decode {n} {k} (by decide)) :=",
        f"  decodedList raw rowCount (decode {n} {k} (by decide))",
        "private theorem sumCodeRows {n k m : Nat} (sep : Fin n → Fin n → Bool)",
        "    (hirr : ∀ a, sep a a = false) (rows : Vector (Fin k → Fin n) m)",
        "    (labels : Vector (Vector Nat n) k) (h : RangeOK sep rows labels 0 m)",
        "    (f : (Fin k → Fin n) → Nat) :",
        "    (∑ x ∈ (codeOfRanges sep hirr rows labels h).C, f x) = (rows.toList.map f).sum := by",
        "  change (Multiset.map f (rows.toList : Multiset (Fin k → Fin n))).sum = _",
        "  rw [Multiset.map_coe, Multiset.sum_coe]",
        f"theorem terminalSumRaw (f : (Fin {k} → Fin {n}) → Nat) :",
        f"    (∑ x ∈ code.C, f x) = (raw.toList.map (fun z => f (decode {n} {k} (by decide) z))).sum := by",
        "  calc",
        "    (∑ x ∈ code.C, f x) = (rowsVector.toList.map f).sum :=",
        "      sumCodeRows sep sepIrrefl rowsVector labelBits allCovered f",
        "    _ = _ := by simp only [rowsToRawList, List.map_map, Function.comp_def]",
        f"def terminalWeightAt (z : Nat) : Nat := ∏ i : Fin {k}, alignedWeight i (decode {n} {k} (by decide) z i)",
    ]
    body += ["#print axioms terminalSumRaw"]
    emit_module("ArithmeticTransport", [ns+".Separation"], body, extra=("open scoped BigOperators",))
    # Run 38 proved the indexed extract approach. Do not repeat the failed
    # monolithic raw-list decision or the slow full extract evaluation.
    body = []
    chunk_totals = []
    for b, (lo, length) in enumerate(batches):
        body.append(f"def arithmeticChunk{b} : List Nat := [" + ", ".join(map(str, nums[lo:lo+length])) + "]")
        chunk_totals.append(sum(row_weights[lo:lo+length]))
    groups = [list(range(g, min(g+8, len(batches)))) for g in range(0, len(batches), 8)]
    assert len(groups) == 86
    def balanced(xs):
        if len(xs) == 1:
            return xs[0]
        mid = len(xs)//2
        return f"({balanced(xs[:mid])} ++ {balanced(xs[mid:])})"
    for g, ids in enumerate(groups):
        body.append(f"def arithmeticGroup{g} : List Nat := " + balanced([f"arithmeticChunk{b}" for b in ids]))
    emit_module("RawChunkData", [ns+".ArithmeticTransport"], body)
    for g, ids in enumerate(groups):
        body = []
        for b in ids:
            lo, length = batches[b]
            hi = lo + length
            body += [
                f"theorem terminalRawPart{b} : (raw.extract {lo} {hi}).toList = arithmeticChunk{b} := by",
                "  apply List.ext_getElem",
                f"  · rw [Array.length_toList, Array.size_extract_of_le (by rw [rowCount]; decide : {hi} ≤ raw.size)]" + (" <;> rfl" if b == len(batches)-1 else ""),
                *(["    rfl"] if b != len(batches)-1 else []),
                "  · intro i hi hj",
                f"    have hlt : i < {length} := hj",
                "    simp only [Array.getElem_toList, Array.getElem_extract]",
                "    interval_cases i <;> rfl",
                f"#print axioms terminalRawPart{b}",
            ]
        emit_module(f"RawPart{g}", [ns+".RawChunkData"], body)
    body = [
        "private theorem joinRawSlices (a : Array Nat) (lo mid hi : Nat)",
        "    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (xs ys : List Nat)",
        "    (hx : (a.extract lo mid).toList = xs) (hy : (a.extract mid hi).toList = ys) :",
        "    (a.extract lo hi).toList = xs ++ ys := by",
        "  have h : a.extract lo mid ++ a.extract mid hi = a.extract lo hi := by",
        "    simpa only [Nat.min_eq_left h1, Nat.max_eq_right h2] using",
        "      (Array.extract_append_extract (as := a) (i := lo) (j := mid) (k := hi))",
        "  rw [← h, Array.toList_append, hx, hy]",
    ]
    def join(items, prefix):
        # Each item is an exact contiguous interval and a proved list.
        if len(items) == 1:
            return items[0]
        mid = len(items)//2
        lo, mid1, left, lt = join(items[:mid], prefix)
        mid2, hi, right, rt = join(items[mid:], prefix)
        assert mid1 == mid2
        expr = f"({left} ++ {right})"
        name = f"{prefix}{lo}_{hi}"
        body.extend([
            f"private theorem {name} : (raw.extract {lo} {hi}).toList = {expr} :=",
            f"  joinRawSlices raw {lo} {mid1} {hi} (by decide) (by decide) _ _ {lt} {rt}",
        ])
        return lo, hi, expr, name
    group_items = []
    for g, ids in enumerate(groups):
        lo, hi, expr, name = join([
            (batches[b][0], sum(batches[b]), f"arithmeticChunk{b}", f"terminalRawPart{b}")
            for b in ids], "rawJoin")
        group_name = f"rawGroup{g}"
        body += [
            f"private theorem {group_name} : (raw.extract {lo} {hi}).toList = arithmeticGroup{g} := {name}",
        ]
        group_items.append((lo, hi, f"arithmeticGroup{g}", group_name))
    lo, hi, expr, name = join(group_items, "groupJoin")
    assert lo == 0 and hi == m
    body += [
        f"theorem terminalRawGroups : raw.toList = {expr} := by",
        f"  have h : raw.extract 0 {m} = raw := Array.extract_eq_self_of_le (by rw [rowCount])",
        f"  simpa only [h] using {name}",
        "#print axioms terminalRawGroups",
    ]
    # Keep indexed fallback source separate; it is not on the direct proof path.
    emit_module("ArithmeticIndexedFallback", [ns+f".RawPart{g}" for g in range(len(groups))],
                [line.replace("terminalRawGroups", "terminalRawGroupsIndexed") for line in body])
    # Array.toList is the constructor projection in the pinned kernel. The
    # ordered literal and balanced append are definitionally the same list.
    # Unlike decide on list equality, rfl does not call a per-element Decidable.
    emit_module("ArithmeticData", [ns+".RawChunkData"], [
        f"theorem terminalRawGroups : raw.toList = {expr} := by",
        "  rfl",
        "#print axioms terminalRawGroups",
    ])
    for g, ids in enumerate(groups):
        body = []
        for b in ids:
            body += [
                f"theorem weightPart{b} : (arithmeticChunk{b}.map terminalWeightAt).sum = {chunk_totals[b]} := by decide +kernel",
                f"#print axioms weightPart{b}",
            ]
        body += [
            f"theorem weightGroup{g} : (arithmeticGroup{g}.map terminalWeightAt).sum = {sum(chunk_totals[b] for b in ids)} := by",
            f"  simp only [arithmeticGroup{g}, List.map_append, List.sum_append,",
            "    " + ", ".join(f"weightPart{b}" for b in ids) + "] <;> decide +kernel",
            f"#print axioms weightGroup{g}",
        ]
        emit_module(f"WeightPart{g}", [ns+".RawChunkData"], body)
    emit_module("WeightParts", [ns+".ArithmeticData"] + [ns+f".WeightPart{g}" for g in range(len(groups))], [
        "theorem terminalWeightChecked : (∑ x ∈ code.C, ∏ i, alignedWeight i (x i)) = FalsifaiC7.M := by",
        "  rw [terminalSumRaw (fun x => ∏ i, alignedWeight i (x i))]",
        "  change (raw.toList.map terminalWeightAt).sum = FalsifaiC7.M",
        "  simp only [terminalRawGroups, List.map_append, List.sum_append,",
        "    " + ", ".join(f"weightGroup{g}" for g in range(len(groups))) + "] <;> decide +kernel",
        "#print axioms terminalWeightChecked",
    ], extra=("open scoped BigOperators",))
    # Preserve exactly the original theorem and physical-realisation interface.
    emit_module("Final", [ns+".Separation", ns+".WeightParts"], [
        "theorem exactWeight : (∑ x ∈ code.C, ∏ i, alignedWeight i (x i)) = FalsifaiC7.M := terminalWeightChecked",
        "/-- Conditional only on the actual physical token realizations and their weights.",
        "    The finite code, complete pair coverage, exact mass and root are now separate obligations. -/",
        f"theorem capacityFromPhysical (R : (i : Fin 10) → Realisation (Fin {n}) sep",
        "    (strongPower (cycleGraph 7) (FalsifaiC7.widths i)))",
        "    (hweights : ∀ i a, (R i).w a = alignedWeight i a) :",
        "    (3.258840743626256307481363428131 : ℝ) < shannonCapacity (cycleGraph 7) := by",
        "  apply FalsifaiC7.capacity_of_terminal sep R code",
        "  simp only [hweights,exactWeight,Nat.le_refl]",
        "#print axioms exactWeight", "#print axioms capacityFromPhysical",
    ], extra=("open ShannonBounds SimpleGraph", "open scoped BigOperators"))
    print(f"Terminal candidate: {n} tokens, {m} rows, {len(batches)} ranges, "
          f"{m*(m-1)//2} pairs, {len(unique)} shared conflict masks, {len(groups)} weight groups; "
          "external preflight only; Lean acceptance required.")


if __name__ == "__main__":
    emit_terminal_kernel(reconstruct(*load()))
