#!/usr/bin/env python3
"""Fast, proof-carrying ordered scan for frozen X002 factors and side books.
Run AFTER the existing factor/cross/histogram/side-code generators.
No new certificate, no native decision axiom, no skipped row or pair.
The existing relation, mask hints, column-equality obligations and raw rows
are retained; only the expensive per-row proof elaboration is replaced.
"""
import sys
from generate_x002_factors import ROOT,F,c
from generate_x002_side_codes import S
OUT=ROOT/"formalization/FalsifaiC7/X002"
NS="FalsifaiC7.X002"
OPT=["set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000",
     "set_option synthInstance.maxSize 8000","set_option exponentiation.threshold 50000"]
SCAN="FalsifaiC7.IndexedScan"
def module(name,imports,ns,body):
    (OUT/(name+".lean")).write_text("\n".join(["import "+s for s in imports]+[
        "namespace "+ns,
        "open ShannonBounds FalsifaiC7.WordCheck FalsifaiC7.BatchCheck FalsifaiC7.FastCheck FalsifaiC7.IndexedScan" + (" ShannonBounds.BaseC7 FalsifaiC7.FactorReflection" if name.startswith("Factor") else ""),
        "open scoped BigOperators"]+OPT+body+["end "+ns])+"\n")
def list_lit(xs):
    return "["+", ".join(map(str,xs))+"]"
def tree(items):
    if len(items)==1:return items[0][0]
    k=len(items)//2
    return "("+tree(items[:k])+" ++ "+tree(items[k:])+")"
def join(items,check,body,tag):
    if len(items)==1:return items[0]
    k=len(items)//2
    a,lo,mid,ha=join(items[:k],check,body,tag)
    b,mid2,hi,hb=join(items[k:],check,body,tag)
    assert mid==mid2
    name=f"{tag}{lo}_{hi}"
    expr=f"({a} ++ {b})"
    body += [f"private theorem {name} : scan {check} {lo} {expr} = true := by",
             f"  exact joinScan {check} {lo} {mid} _ _ (by rfl) {ha} {hb}"]
    return expr,lo,hi,name
def shards(prefix,ns,values,ty,check,data_import,shard_size=512):
    group_items=[]; targets=[]
    for g,start in enumerate(range(0,len(values),shard_size)):
        hi=min(start+shard_size,len(values))
        body=[]; chunks=[]
        for b,lo in enumerate(range(start,hi,32)):
            stop=min(lo+32,hi)
            cn=f"fastChunk{g}_{b}"
            hn=f"fastCheck{g}_{b}"
            body += [f"def {cn} : List {ty} := {list_lit(values[lo:stop])}",
                     f"private theorem {hn} : scan {check} {lo} {cn} = true := by decide +kernel"]
            chunks.append((cn,lo,stop,hn))
        expr,lo,stop,proof=join(chunks,check,body,f"fastJoin{g}_")
        raw=f"fastRaw{g}"; name=f"fastShardChecked{g}"; target=f"{prefix}FastShard{g}"
        body += [f"def {raw} : List {ty} := {expr}",
                 f"theorem {name} : scan {check} {lo} {raw} = true := {proof}",
                 f"#print axioms {name}"]
        module(target,[data_import,SCAN],ns,body)
        targets.append(target);group_items.append((raw,lo,stop,name))
    return targets,group_items
def side(k):
    prefix=f"Side{k}Code"; ns=NS+"."+prefix
    rows=c["rows"][str(k)];m=len(rows)
    nums=[sum(a*88**j for j,a in enumerate(row)) for row in rows]
    decode=f"FalsifaiC7.WordCheck.decode 88 {k} (by decide)"
    check="fastWord"
    data=prefix+"FastData"
    module(data,[NS+"."+prefix+"Hints",SCAN],ns,[
        f"def {check} (i z : Nat) : Bool :=",
        f"  wordCheck {m} labelBits checkedColumns i ({decode} z)"])
    targets,groups=shards(prefix,ns,nums,"Nat",check,NS+"."+data)
    body=[]
    expr,lo,hi,proof=join(groups,check,body,"fastTotal")
    assert lo==0 and hi==m
    body += [f"def fastRawAll : List Nat := {expr}",
             f"theorem fastScanAll : scan {check} 0 fastRawAll = true := {proof}",
             "theorem fastRawMatch : raw.toList = fastRawAll := by rfl",
             f"theorem allCovered : RangeOK SideRelation.separation rowsVector labelBits 0 {m} := by",
             f"  have hlen : raw.toList.length = {m} := by simpa only [Array.length_toList] using rowCount",
             f"  refine rangeFromScan SideRelation.separation rowsVector labelBits raw.toList ({decode}) hlen ?_ ?_",
             "  · intro i",
             "    simp only [rowsVector, Vector.getElem_ofFn, Array.getElem_toList]",
             "  · rw [columnsEq, fastRawMatch]",
             "    exact fastScanAll",
             f"def code : ShannonBounds.Code (Fin 88) SideRelation.separation {k} :=",
             "  codeOfRanges SideRelation.separation SideRelation.sepIrrefl rowsVector labelBits allCovered",
             "#print axioms fastRawMatch","#print axioms allCovered","#print axioms code"]
    module(prefix+"Complete",[NS+"."+prefix+"Columns"]+[NS+"."+s for s in targets],ns,body)
    return targets
def factor(i):
    prefix=f"Factor{i}";ns=NS+"."+prefix;m=len(F[i])
    data=prefix+"FastData"
    module(data,[NS+"."+prefix+"Data",SCAN],ns,[
        "def fastPoint (j : Nat) (x : BaseC7.Code) : Bool :=",
        f"  wordCheck {m} labels columns j (codeDigits x)"])
    targets,groups=shards(prefix,ns,F[i],"BaseC7.Code","fastPoint",NS+"."+data,128)
    body=[];expr,lo,hi,proof=join(groups,"fastPoint",body,"fastTotal")
    assert lo==0 and hi==m
    body += [f"def fastRawAll : List BaseC7.Code := {expr}",
             f"theorem fastScanAll : scan fastPoint 0 fastRawAll = true := {proof}",
             "theorem fastRawMatch : pts = fastRawAll := by rfl",
             "theorem cover : RangeOK sep7 (rowsOfCodes pts) labels 0 pts.length := by",
             "  refine rangeFromScan sep7 (rowsOfCodes pts) labels pts codeDigits rfl ?_ ?_",
             "  · intro i",
             "    simp only [rowsOfCodes, Vector.getElem_ofFn]",
             "  · rw [columnsEq, fastRawMatch]",
             "    exact fastScanAll",
             "theorem independent : pairwiseOK pts = true := independentFromRange nodup labels cover",
             "#print axioms fastRawMatch","#print axioms cover","#print axioms independent"]
    module(prefix,[NS+"."+t for t in targets],ns,body)
if "--factors" in sys.argv:
    for i in range(88):factor(i)
for k in range(3,10):
    targets=side(k)
    print(f"Side{k}: {len(targets)} independent ordered-scan shards; kernel compilation required.")
print("Exact frozen X002 scan proof source emitted. No success claimed by generator.")
