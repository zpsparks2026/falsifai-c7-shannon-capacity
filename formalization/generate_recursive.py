#!/usr/bin/env python3
"""Reconstruct the frozen LVfa/Sparks certificate as exact Lean obligations.

No search, no optimization, no inferred physical separation. The recursive
frame relation is checked arithmetically here and must be justified by
physical Realisation proofs before the conditional terminal theorem can
be made unconditional.

New code MIT. Adapted from verify_outer.js (LVfa MIT verifier), with pinned
BPZ and LVfa/Inan mathematical data; see ATTRIBUTION.md.
"""
from functools import lru_cache
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALPHABET = "BNADOHV"
REL = set("BO BH BV NA ND NO NH NV AD AH DV".split())
REL |= {x[::-1] for x in REL}
FLIP = str.maketrans("ADHV", "DAVH")
WIDTHS = [40,80,55,40,80,55,175,40,80,55]

def flip(a):
    return a.translate(FLIP)

def load():
    cert = json.loads((ROOT / "certificate.json").read_text())
    rules = json.loads((ROOT / "upstream/data/rules.json").read_text())
    with gzip.open(ROOT / "upstream/data/rectangles.json.gz", "rt") as f:
        rectangles = json.load(f)
    return cert, rules, rectangles

def product(values):
    p = 1
    for v in values:
        p *= v
    return p

def weights(rule, fs):
    return {a: sum(product(fs[j][b] for j,b in enumerate(w)) for w in rule[a])
            for a in ALPHABET}

def reconstruct(cert, rules, c):
    seed = dict(zip(ALPHABET, [359,322,19,26,8,8,8]))
    side = {int(k): tuple(map(int,v)) for k,v in cert["sideCounts"].items()}
    nodes, idx, lookup = [], [], {}
    for i, ins in enumerate(c["nodes"]):
        op, *args = ins
        arity = {"b":0,"f":1,"p":2,"h":3}[op]
        assert len(args) == arity + (2 if op == "h" else 0)
        assert all(type(x) is int and 0 <= x < i for x in args[:arity])
        key = (op, *(idx[x] for x in args[:arity]), *args[arity:])
        if key in lookup:
            idx.append(lookup[key])
            continue
        if op == "b":
            g = dict(key=key, frame=("base",), orientation=False,
                     width=5, ordinary=True, s=seed)
        elif op == "f":
            a = nodes[key[1]]
            g = dict(key=key, frame=a["frame"], orientation=not a["orientation"],
                     width=a["width"], ordinary=a["ordinary"],
                     s={x:a["s"][flip(x)] for x in ALPHABET})
        else:
            l,r = key[1:3]
            a,b = nodes[l],nodes[r]
            s = weights(rules["S2a"], [a["s"],b["s"]])
            if op == "h":
                src,h,v = key[3:]
                x = nodes[src]
                assert (x["width"],x["frame"],x["orientation"]) == (a["width"],a["frame"],a["orientation"])
                def side_pair(mode):
                    assert mode in ("own","flat")
                    if mode == "own":
                        q = a["s"]["A"]+a["s"]["D"]
                        return a["s"]["N"]+q,q
                    assert a["ordinary"] and a["width"] % 5 == 0
                    return side[a["width"]//5]
                jh,qh = side_pair(h)
                jv,qv = side_pair(v)
                s["N"] = x["s"]["N"]*b["s"]["N"]+qh*b["s"]["D"]+qv*b["s"]["A"]
                s["A"] = x["s"]["A"]*b["s"]["N"]+(jh-qh)*b["s"]["D"]
                s["D"] = x["s"]["D"]*b["s"]["N"]+(jv-qv)*b["s"]["A"]
            assert all(v >= 0 for v in s.values())
            g = dict(key=key,frame=("p",l,r),orientation=False,
                     width=a["width"]+b["width"],ordinary=op=="p" and a["ordinary"] and b["ordinary"],s=s)
        lookup[key] = len(nodes)
        idx.append(len(nodes))
        nodes.append(g)
    @lru_cache(None)
    def witness(i,a,j,b):
        if a+b not in REL:
            return None
        if i == j:
            return ("within",i,a,b)
        u,v = nodes[i],nodes[j]
        if (u["width"],u["frame"],u["orientation"]) != (v["width"],v["frame"],v["orientation"]):
            return None
        if a in "BOHV" or b in "BOHV":
            return ("frame",i,a,j,b)
        p,q = u["key"],v["key"]
        if p[0] == q[0] == "f":
            h = witness(p[1],flip(a),q[1],flip(b))
            return ("flip",h) if h is not None else None
        if p[0] not in "ph" or q[0] not in "ph" or p[1:3] != q[1:3]:
            return None
        x,h,v1 = p[3:] if p[0]=="h" else (p[1],"own","own")
        y,h2,v2 = q[3:] if q[0]=="h" else (q[1],"own","own")
        if {a,b} == {"A","N"} and h != h2:
            return None
        if {a,b} == {"D","N"} and v1 != v2:
            return None
        rec = witness(x,a,y,b)
        return ("fibres",i,a,j,b,rec) if rec is not None else None

    reps = []
    for r in c["representations"]:
        assert len(r) in (1,3) and all(0 <= i < len(idx) for i in r)
        ids = tuple(idx[i] for i in r)
        gs = [nodes[i] for i in ids]
        if len(ids) == 3:
            assert [g["width"] for g in gs] == [40,80,55]
        reps.append(dict(ids=ids,width=sum(g["width"] for g in gs),
                         s=gs[0]["s"] if len(ids)==1 else weights(rules["S3b"],[g["s"] for g in gs])))
    ports = []
    for ri,a in c["tokens"]:
        assert 0 <= ri < len(reps) and a in ALPHABET
        r = reps[ri]
        assert r["s"][a] > 0
        ports.append(dict(rep=ri,ids=r["ids"],width=r["width"],a=a,w=r["s"][a]))
    n = len(ports)
    reasons = {}
    for i,u in enumerate(ports):
        for j,v in enumerate(ports):
            if u["ids"] == v["ids"] and u["a"]+v["a"] in REL:
                reasons[i,j] = ("sameRep",u["rep"],v["rep"],u["a"],v["a"])
            elif len(u["ids"])==len(v["ids"])==1:
                w = witness(u["ids"][0],u["a"],v["ids"][0],v["a"])
                if w is not None:
                    reasons[i,j] = w
    assert all((j,i) in reasons for i,j in reasons)
    assert all(i != j for i,j in reasons)
    assert all(ports[i]["width"]==ports[j]["width"] for i,j in reasons)
    rows = []
    for p in c["parents"]:
        assert len(p)==8 and 0<=p[7]<len(c["templates"])
        for q in c["templates"][p[7]]:
            assert 0 <= q < len(c["tail_triples"])
            row = p[:7]+c["tail_triples"][q]
            assert len(row)==10 and all(0<=i<n for i in row)
            assert [ports[i]["width"] for i in row] == WIDTHS
            rows.append(row)
    assert len(rows)==22001 and len({tuple(x) for x in rows})==22001
    expected = {x+y+w[2]+z for w in rules["K4a"] for x in rules["S3b"][w[0]]
                 for y in rules["S3b"][w[1]] for z in rules["S3b"][w[3]]}
    actual = {"".join(ports[i]["a"] for i in row) for row in rows}
    assert len(actual)==len(expected)==len(rows) and actual==expected
    mass = sum(product(ports[i]["w"] for i in row) for row in rows)
    assert mass == int(cert["M"])
    assert len(c["nodes"])==264 and len(reps)==49 and n==87
    # External bitset replay of the exact abstract separation relation. Lean
    # independently checks actual row membership and complete pair coverage.
    masks = [[0]*n for _ in WIDTHS]
    for i,row in enumerate(rows):
        for j,a in enumerate(row):
            masks[j][a] |= 1 << i
    conflict = [[0]*n for _ in WIDTHS]
    for c0,col in enumerate(masks):
        for a in range(n):
            v = 0
            for b,z in enumerate(col):
                if (a,b) not in reasons:
                    v |= z
            conflict[c0][a] = v
    full = (1<<len(rows))-1
    for i,row in enumerate(rows):
        v = full
        for c0,a in enumerate(row):
            v &= conflict[c0][a]
        assert v == 1 << i, ("terminal conflict",i)
    return dict(nodes=nodes,idx=idx,reps=reps,ports=ports,reasons=reasons,
                rows=rows,masks=masks,mass=mass)

def lean_array(xs):
    return "#["+", ".join(map(str,xs))+"]"

def lean_vec(xs):
    return "!["+", ".join(map(str,xs))+"]"

def pack(bits):
    words = []
    while bits:
        words.append(bits & ((1<<512)-1))
        bits >>= 512
    return "packBits ["+", ".join(map(str,words))+"]"

def emit_terminal(spec):
    out = ROOT / "formalization/FalsifaiC7/GeneratedTerminal"
    out.mkdir(parents=True,exist_ok=True)
    rows,ports,masks,reasons = (spec[x] for x in ("rows","ports","masks","reasons"))
    n,m,k = len(ports),len(rows),10
    ns = "FalsifaiC7.GeneratedTerminal"
    opt = ["set_option maxRecDepth 1000000", "set_option maxHeartbeats 0",
           "set_option synthInstance.maxSize 8000","set_option exponentiation.threshold 50000"]
    nums = [sum(a*n**j for j,a in enumerate(row)) for row in rows]
    assert len(set(nums)) == m
    # Store exact decimal rows and hexadecimal masks as compact strings.
    # The decoder is not trusted for separation: the existing Lean checker
    # checks every actual decoded row against all actual decoded masks.
    def emit_module(name, imports, body):
        lines = ["import "+p for p in imports] + [
            f"namespace {ns}", "open FalsifaiC7.BatchCheck FalsifaiC7.WordCheck"
        ] + opt + body + [f"end {ns}"]
        (out/(name+".lean")).write_text("\n".join(lines)+"\n")

    emit_module("Packed", ["FalsifaiC7.BatchCheck"], [
        "def decodeRows (s : String) : Array Nat :=",
        "  (s.toList.foldl (fun (acc : Array Nat × Nat) c =>",
        "    if c = ',' then (acc.1.push acc.2, 0)",
        "    else (acc.1, acc.2 * 10 + (c.toNat - '0'.toNat))) (#[], 0)).1",
        "def decodeHex (s : String) : Nat :=",
        "  s.toList.foldl (fun v c => v * 16 +",
        "    (if c.toNat ≤ '9'.toNat then c.toNat - '0'.toNat",
        "     else c.toNat - 'a'.toNat + 10)) 0",
        "example : decodeRows \"0,42,12345,\" = #[0,42,12345] := by decide",
        "example : decodeHex \"1a0f\" = 6671 := by decide",
    ])
    # Matrix-style ![...] notation on 87 dependent Fin entries was the
    # remaining suspected elaboration bottleneck. Array-backed Vector
    # literals compiled successfully for the larger mask tables in run 11.
    # Keep widths/weights transparent for the physical proof's change steps.
    widths = [p["width"] for p in ports]
    values = [p["w"] for p in ports]
    relation = [sum(1<<b for b in range(n) if (a,b) in reasons) for a in range(n)]
    def table(xs):
        assert len(xs) == n
        return "#v["+", ".join(map(str,xs))+"]"
    emit_module("TokenWidths", ["FalsifaiC7.BatchCheck"], [
        f"def tokenWidthTable : Vector Nat {n} := "+table(widths),
        f"def tokenWidth (a : Fin {n}) : Nat := tokenWidthTable[a.val]'a.isLt",
        f"example : tokenWidth 0 = {widths[0]} := by rfl",
        f"example : tokenWidth {n-1} = {widths[-1]} := by rfl",
    ])
    emit_module("TokenWeights", ["FalsifaiC7.BatchCheck"], [
        f"def tokenWeightTable : Vector Nat {n} := "+table(values),
        f"def tokenWeight (a : Fin {n}) : Nat := tokenWeightTable[a.val]'a.isLt",
        f"example : tokenWeight 0 = {values[0]} := by rfl",
        f"example : tokenWeight {n-1} = {values[-1]} := by rfl",
    ])
    emit_module("TokenMasks", ["FalsifaiC7.BatchCheck"], [
        f"opaque sepMasksTable : Vector Nat {n} := "+table(relation),
        f"def sepMasks (a : Fin {n}) : Nat := sepMasksTable[a.val]'a.isLt",
        f"def sep (a b : Fin {n}) : Bool := (sepMasks a).testBit b.val",
    ])
    emit_module("Tokens", [ns+".TokenWidths", ns+".TokenWeights", ns+".TokenMasks",
                           "FalsifaiC7.TerminalBridge"], [
        f"def alignedWeight (i : Fin 10) (a : Fin {n}) : Nat :=",
        "  if tokenWidth a = FalsifaiC7.widths i then tokenWeight a else 0",
        "theorem sepIrrefl : ∀ a, sep a a = false := by native_decide",
        "#print axioms sepIrrefl",
    ])
    chunks = [nums[i:i+512] for i in range(0,m,512)]
    raw_modules = []
    for lo in range(0, len(chunks), 8):
        name = f"Raw{lo//8}"
        raw_modules.append(name)
        body = []
        for i, chunk in enumerate(chunks[lo:lo+8], lo):
            packed = ",".join(map(str, chunk))+","
            assert list(map(int, packed[:-1].split(","))) == chunk
            body.append(f"opaque raw{i} : Array Nat := decodeRows "+json.dumps(packed))
        emit_module(name, [ns+".Packed"], body)

    mask_modules = []
    for c, col in enumerate(masks):
        name = f"Masks{c}"
        mask_modules.append(name)
        body = []
        refs = []
        for a, z in enumerate(col):
            if z == 0:
                refs.append("0")
            else:
                h = format(z, "x")
                assert int(h,16) == z
                ident = f"mask{c}_{a}"
                body.append(f"opaque {ident} : Nat := decodeHex "+json.dumps(h))
                refs.append(ident)
        body.append(f"opaque column{c} : Vector Nat {n} := #v["+", ".join(refs)+"]")
        emit_module(name, [ns+".Packed"], body)

    emit_module("Data", [ns+".Tokens"]+[ns+"."+x for x in raw_modules+mask_modules], [
        "opaque raw : Array Nat := "+" ++ ".join(f"raw{i}" for i in range(len(chunks))),
        f"theorem rowCount : raw.size = {m} := by native_decide",
        f"def rowsVector : Vector (Fin {k} → Fin {n}) {m} :=",
        f"  ⟨raw.map (decode {n} {k} (by decide)), by simpa only [Array.size_map] using rowCount⟩",
        f"opaque labelBits : Vector (Vector Nat {n}) {k} :=",
        "  #v["+", ".join(f"column{i}" for i in range(k))+"]",
    ])
    batches = [(lo,min(512,m-lo)) for lo in range(0,m,512)]
    for b,(lo,l) in enumerate(batches):
        lines = [f"import {ns}.Data",f"namespace {ns}","open FalsifaiC7.BatchCheck"]+opt+[
            f"theorem batchCheck{b} : checkRange sep rowsVector labelBits {lo} {l} (by decide) = true := by native_decide",
            f"theorem batchCovered{b} : RangeOK sep rowsVector labelBits {lo} {lo+l} :=",
            f"  checkRange_sound sep rowsVector labelBits {lo} {l} (by decide) batchCheck{b}",
            f"#print axioms batchCovered{b}",f"end {ns}",
        ]
        (out/f"Batch{b}.lean").write_text("\n".join(lines)+"\n")
    lines = [f"import {ns}.Batch{b}" for b in range(len(batches))]+[
        f"namespace {ns}","open FalsifaiC7.BatchCheck ShannonBounds","open scoped BigOperators"]+opt+[
        f"theorem covered0 : RangeOK sep rowsVector labelBits 0 {batches[0][1]} := batchCovered0",
    ]
    for b,(lo,l) in enumerate(batches[1:],1):
        lines += [f"theorem covered{b} : RangeOK sep rowsVector labelBits 0 {lo+l} :=",
                  f"  joinRanges sep rowsVector labelBits covered{b-1} batchCovered{b}"]
    lines += [
        f"theorem allCovered : RangeOK sep rowsVector labelBits 0 {m} := covered{len(batches)-1}",
        f"def code : ShannonBounds.Code (Fin {n}) sep {k} := codeOfRanges sep sepIrrefl rowsVector labelBits allCovered",
        "#print axioms allCovered", "#print axioms code",f"end {ns}",
    ]
    (out/"Separation.lean").write_text("\n".join(lines)+"\n")
    lines = [
        f"import {ns}.Separation",f"namespace {ns}",
        "open ShannonBounds SimpleGraph","open scoped BigOperators"]+opt+[
        "theorem exactWeight : (∑ x ∈ code.C, ∏ i, alignedWeight i (x i)) = FalsifaiC7.M := by native_decide",
        "/-- Conditional only on the actual physical token realizations and their weights.",
        "    The finite code, complete pair coverage, exact mass and root are now separate obligations. -/",
        f"theorem capacityFromPhysical (R : (i : Fin 10) → Realisation (Fin {n}) sep",
        "    (strongPower (cycleGraph 7) (FalsifaiC7.widths i)))",
        "    (hweights : ∀ i a, (R i).w a = alignedWeight i a) :",
        "    (3.258840743626256307481363428131 : ℝ) < shannonCapacity (cycleGraph 7) := by",
        "  apply FalsifaiC7.capacity_of_terminal sep R code",
        "  simp only [hweights,exactWeight,Nat.le_refl]",
        "#print axioms exactWeight","#print axioms capacityFromPhysical",f"end {ns}",
    ]
    (out/"Final.lean").write_text("\n".join(lines)+"\n")
    print(f"Terminal: {n} tokens, {m} rectangles, {len(batches)} batches, {m*(m-1)//2} unordered pairs; exact external mass check passed.")

if __name__ == "__main__":
    spec = reconstruct(*load())
    emit_terminal(spec)
