#!/usr/bin/env python3
"""X002 physical histogram proofs; use the old certified graph mask and sigma.
Every additional mask and exact list transport is proved by the kernel."""
from generate_x002_factors import ROOT, F, c, ns, out, digits, near, emit, vec
import re, json
opt=["set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000","set_option synthInstance.maxSize 8000"]
opens=["open ShannonBounds SimpleGraph ShannonBounds.BaseC7 FalsifaiC7.Parity",
       "open FalsifaiC7.HistogramKernel",
       "open FalsifaiC7.FactorMasks (sigma sigma_injective sigma_conf evenBase oddBase)"]
def module(name, imports, body):
    emit(name,[f"import {x}" for x in imports]+[f"namespace {ns}"]+opens+opt+body+[f"end {ns}"])
def sigma_py(x):
    a,b,c,d,e=digits(x)
    return a+7*((9-c)%7)+49*e+343*b+2401*((9-d)%7)
even,odd=near(F[1]),near(F[2]+F[3])
def mask(x): return (x in even,x in odd)
def masktxt(m): return "("+",".join(str(v).lower() for v in m)+")"
def listtxt(xs): return "["+", ".join(map(str,xs))+"]"
def typed(xs): return "("+listtxt(xs)+" : List BaseC7.Code)"
def masks(xs): return "["+", ".join(masktxt(mask(x)) for x in xs)+"]"
def hist(x):
    h=[0,0,0,0]
    for y in map(sigma_py,x):
        a,b=mask(y); h[int(a)+2*int(b)]+=1
    return h
H=[hist(f) for f in F]
assert all(sum(h)==len(f) for h,f in zip(H,F))
# The old even/odd mask is authoritative: bind it to the new base factor sets.
# This is checked in Lean as well, not only by a Python comparison.
old=(ROOT/"formalization/FalsifaiC7/FactorData.lean").read_text()
old_lists=old.split("def factorLists",1)[1].split("theorem factorListsNodup",1)[0]
old_lists=re.findall(r"\[([0-9,\s]+)\]",old_lists)
old_lists=[[int(x) for x in s.split(",") if x.strip()] for s in old_lists]
assert len(old_lists)==21 and all(set(old_lists[i])==set(F[i]) for i in (1,2,3))
# Reuse literally identical certified point-mask theorems.
known={}
for p in (ROOT/"formalization/FalsifaiC7/HistogramKernel").glob("MaskPart*.lean"):
    for m in re.finditer(r"theorem mask_(\d+)\s*:\s*histogramMask\s+\d+\s*=\s*\((true|false),\s*(true|false)\)",p.read_text()):
        x=int(m[1]); known[x]=(m[2]=="true",m[3]=="true")
pts=sorted(set(sigma_py(x) for f in F for x in f))
assert all(known[x]==mask(x) for x in pts if x in known)
missing=[x for x in pts if x not in known]
where={}
for g,lo in enumerate(range(0,len(missing),24)):
    xs=missing[lo:lo+24]
    for x in xs: where[x]=g
    module(f"NewMasks{g}",["FalsifaiC7.HistogramKernel.All"],[
       f"theorem newMask{x} : histogramMask {x} = {masktxt(mask(x))} := by decide +kernel" for x in xs])
module("HistogramBridge",["FalsifaiC7.FactorMasks"],[
    # Generalize the original profile transport to any exact nodup list.
    "theorem profileFromList (xs : List BaseC7.Code) (hn : xs.Nodup) (m : Mask) :",
    "    profile (xs.toFinset.image sigma) (graphMask G5 evenBase oddBase) m =",
    "    (((xs.map (fun x => histogramMask (sigma x))).filter (fun z => decide (z = m))).length) := by",
    "  unfold profile bucket",
    "  have he : (xs.toFinset.image sigma).filter",
    "      (fun x => graphMask G5 evenBase oddBase x = m) =",
    "      ((xs.filter (fun x => decide (histogramMask (sigma x) = m))).toFinset).image sigma := by",
    "    ext x","    constructor",
    "    · intro hx",
    "      obtain ⟨hx,hmask⟩ := Finset.mem_filter.mp hx",
    "      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx",
    "      apply Finset.mem_image.mpr",
    "      refine ⟨y,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hy,?_⟩),rfl⟩",
    "      have hm : histogramMask (sigma y) = m := (histogramMaskGraph (sigma y)).symm.trans hmask",
    "      simpa only [decide_eq_true_eq] using hm",
    "    · intro hx",
    "      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx",
    "      have hy' := List.mem_filter.mp (List.mem_toFinset.mp hy)",
    "      have hm : histogramMask (sigma y) = m := by simpa only [decide_eq_true_eq] using hy'.2",
    "      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy'.1,rfl⟩,",
    "        (histogramMaskGraph (sigma y)).trans hm⟩",
    "  rw [he, Finset.card_image_of_injOn sigma_injective.injOn, List.toFinset_card_of_nodup (hn.filter _)]",
    "  exact countMappedMask xs (fun x => histogramMask (sigma x)) m",
    "#print axioms profileFromList"])
for i,f in enumerate(F):
    xs=[sigma_py(x) for x in f]; groups=sorted(set(where[x] for x in xs if x in where))
    cs=[xs[k:k+32] for k in range(0,len(xs),32)]
    body=[f"private theorem image{i} : Factor{i}.pts.map sigma = {listtxt(xs)} := by decide +kernel"]
    for k,chunk in enumerate(cs):
        names=list(dict.fromkeys(f"mask_{x}" if x in known else f"newMask{x}" for x in chunk))
        body += [f"private theorem imageMask{i}_{k} : {typed(chunk)}.map histogramMask = {masks(chunk)} := by",
                 "  simp only [List.map_cons, List.map_nil, "+", ".join(names)+"]"]
    body += [f"private theorem allMasks{i} : (Factor{i}.pts.map (fun x => histogramMask (sigma x))) = {masks(xs)} := by",
             "  calc",
             f"    _ = (Factor{i}.pts.map sigma).map histogramMask := by",
             "      simp only [List.map_map, Function.comp_def]",
             f"    _ = ({typed(xs)}).map histogramMask := by",
             f"      exact congrArg (List.map histogramMask) image{i}",
             "    _ = _ := by",
             "      change ("+" ++ ".join(typed(chunk) for chunk in cs)+").map histogramMask = _",
             "      simp only [List.map_append, "+", ".join(f"imageMask{i}_{k}" for k in range(len(cs)))+"] <;> rfl",
             f"def hist{i} : Counts := ⟨"+", ".join(map(str,H[i]))+"⟩",
             f"theorem histProof{i} (m : Mask) : profile (Factor{i}.pts.toFinset.image sigma)",
             f"    (graphMask G5 evenBase oddBase) m = hist{i}.get m := by",
             f"  rw [profileFromList Factor{i}.pts Factor{i}.nodup, allMasks{i}]",
             "  rcases m with ⟨a,b⟩","  cases a <;> cases b <;> decide +kernel",
             f"#print axioms histProof{i}"]
    module(f"Hist{i}",[f"{ns}.HistogramBridge",f"{ns}.Factor{i}Data"]+[f"{ns}.NewMasks{g}" for g in groups],body)
for g in range(4):
    ids=list(range(g*22,(g+1)*22))
    module(f"HistGroup{g}",[f"{ns}.Hist{i}" for i in ids],[
       f"theorem histGroup{g} : "+" ∧ ".join(f"(∀ m : Mask, profile (Factor{i}.pts.toFinset.image sigma) (graphMask G5 evenBase oddBase) m = hist{i}.get m)" for i in ids)+" := by",
       "  exact ⟨"+", ".join(f"histProof{i}" for i in ids)+"⟩",f"#print axioms histGroup{g}"])
module("HistTable",[f"{ns}.HistGroup{g}" for g in range(4)]+[f"{ns}.FactorTable"],[
       "def expected : Fin 88 → Counts := !["+", ".join(f"hist{i}" for i in range(88))+"]",
       "theorem histMatches (i : Fin 88) (m : Mask) :",
       "    profile ((factorSet i).image sigma) (graphMask G5 evenBase oddBase) m = (expected i).get m := by",
       "  fin_cases i"]+[f"  · exact histProof{i} m" for i in range(88)]+["#print axioms histMatches"])
print("X002 exact histograms: ",len(pts),"distinct transformed points,",len(missing),"new point masks; kernel obligations generated.")
