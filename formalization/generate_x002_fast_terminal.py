#!/usr/bin/env python3
"""Recovery route for the unchanged abstract terminal geometry.
Generate the original terminal data from the historical root certificate, then
replace ONLY the per-row proof implementation by exact indexed list scans.
The historical statements, token relation, rows and masks remain identical.
Do not rewrite or re-certify the historical endpoint on public main.
"""
from generate_recursive import ROOT,load,reconstruct
from generate_terminal_kernel import emit_terminal_kernel
import json,hashlib
NS="FalsifaiC7.GeneratedTerminal"
OUT=ROOT/"formalization/FalsifaiC7/GeneratedTerminal"
SCAN="FalsifaiC7.IndexedScan"
old,rules,outer=load()
raw=(ROOT/"updates/2026-12-07/certificate.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1"
new=json.loads(raw)
a=reconstruct(old,rules,outer)
b=reconstruct(new,rules,outer)
assert a["rows"]==b["rows"] and a["masks"]==b["masks"] and a["reasons"]==b["reasons"]
assert len(a["rows"])==22001 and len(a["ports"])==87 and len(a["reasons"])==496
emit_terminal_kernel(a)
def module(name,imports,body):
    (OUT/(name+".lean")).write_text("\n".join(["import "+x for x in imports]+[
        "namespace "+NS,
        "open ShannonBounds FalsifaiC7.BatchCheck FalsifaiC7.WordCheck FalsifaiC7.IndexedScan",
        "open scoped BigOperators","set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000",
        "set_option synthInstance.maxSize 8000","set_option exponentiation.threshold 50000"]+body+["end "+NS])+"\n")
def join(items,body,tag):
    if len(items)==1:return items[0]
    k=len(items)//2
    a,lo,mid,ha=join(items[:k],body,tag)
    b,mid2,hi,hb=join(items[k:],body,tag)
    assert mid==mid2
    name=f"{tag}{lo}_{hi}"
    expr=f"({a} ++ {b})"
    body += [f"private theorem {name} : scan fastWord {lo} {expr} = true := by",
             f"  exact joinScan fastWord {lo} {mid} _ _ (by rfl) {ha} {hb}"]
    return expr,lo,hi,name
nums=[sum(x*87**j for j,x in enumerate(row)) for row in a["rows"]]
assert len(set(nums))==22001
decode="FalsifaiC7.WordCheck.decode 87 10 (by decide)"
module("FastData",[NS+".ColumnHints",SCAN],[
    "def fastWord (i z : Nat) : Bool :=",
    f"  wordCheck 22001 labelBits checkedColumns i ({decode} z)"])
groups=[];targets=[]
for g,start in enumerate(range(0,len(nums),512)):
    hi=min(start+512,len(nums));body=[];chunks=[]
    for k,lo in enumerate(range(start,hi,32)):
        end=min(lo+32,hi);cn=f"fastChunk{g}_{k}";hn=f"fastCheck{g}_{k}"
        body += [f"def {cn} : List Nat := ["+", ".join(map(str,nums[lo:end]))+"]",
                 f"private theorem {hn} : scan fastWord {lo} {cn} = true := by decide +kernel"]
        chunks.append((cn,lo,end,hn))
    expr,lo,end,proof=join(chunks,body,f"fastJoin{g}_")
    rawname=f"fastRaw{g}";thm=f"fastShardChecked{g}";target=f"FastShard{g}"
    body += [f"def {rawname} : List Nat := {expr}",
             f"theorem {thm} : scan fastWord {lo} {rawname} = true := {proof}",
             f"#print axioms {thm}"]
    module(target,[NS+".FastData"],body)
    targets.append(target);groups.append((rawname,lo,end,thm))
body=[];expr,lo,hi,proof=join(groups,body,"fastTotal")
assert lo==0 and hi==22001
body += [f"def fastRawAll : List Nat := {expr}",
         f"theorem fastScanAll : scan fastWord 0 fastRawAll = true := {proof}",
         "theorem fastRawMatch : raw.toList = fastRawAll := by rfl",
         "theorem allCovered : RangeOK sep rowsVector labelBits 0 22001 := by",
         "  have hlen : raw.toList.length = 22001 := by simpa only [Array.length_toList] using rowCount",
         f"  refine rangeFromScan sep rowsVector labelBits raw.toList ({decode}) hlen ?_ ?_",
         "  · intro i",
         "    simp only [rowsVector, Vector.getElem_ofFn, Array.getElem_toList]",
         "  · rw [columnsEq, fastRawMatch]",
         "    exact fastScanAll",
         "def code : ShannonBounds.Code (Fin 87) sep 10 := codeOfRanges sep sepIrrefl rowsVector labelBits allCovered",
         "#print axioms fastRawMatch","#print axioms allCovered","#print axioms code"]
module("Separation",[NS+".Columns"]+[NS+"."+x for x in targets],body)
print("Unchanged abstract terminal geometry fast-scan candidate:",len(targets),"shards covering all 22001 rows. Kernel verification pending.")
