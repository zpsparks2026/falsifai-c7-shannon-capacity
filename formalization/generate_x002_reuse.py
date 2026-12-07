#!/usr/bin/env python3
"""Alternative X002 proof route: restrict prior, kernel-certified factor geometry.

The exact frozen old lists and separation table are read from tracked source.
The emitted Lean containment certificates, not this Python plan, are authoritative.
No modifications to the current physical workflow or the prior theorem.
"""
import json,re
from generate_x002_factors import ROOT,F,near
OUT=ROOT/"formalization/FalsifaiC7/X002"
NS="FalsifaiC7.X002.Reuse"
oldsrc=(ROOT/"formalization/FalsifaiC7/FactorData.lean").read_text()
old=[[int(x) for x in s.split(",") if x.strip()] for s in
     re.findall(r"\[([0-9,\s]+)\]",oldsrc.split("def factorLists",1)[1].split("theorem factorListsNodup",1)[0])]
septext=(ROOT/"formalization/FalsifaiC7/SeparationData.lean").read_text()
S=[[x.strip()=="true" for x in s.split(",")] for s in re.findall(r"\[([a-z,\s]+)\]",septext.split("def separation",1)[1])]
assert len(old)==len(S)==21 and all(len(r)==21 for r in S)
assert old==F[:21]
oldsets=[set(f) for f in old]
parents=[[j for j,g in enumerate(oldsets) if set(f)<=g] for f in F]
def sublist_ops(f,g):
    i=0;ops=[]
    for y in g:
        take=i<len(f) and f[i]==y
        ops.append((y,take))
        if take:i+=1
    return ops if i==len(f) else None
def quality(i,j):
    return (0 if sublist_ops(F[i],old[j]) is not None else 1,len(old[j]),j)
ip={i:min(ps,key=lambda j:quality(i,j)) for i,ps in enumerate(parents) if ps}
N=[near(f) for f in F]
edges=[(i,j) for i in range(88) for j in range(i+1,88) if not any(x in N[j] for x in F[i])]
inherited={}
for i,j in edges:
    choices=[(a,b) for a in parents[i] for b in parents[j] if S[a][b]]
    if choices:
        inherited[(i,j)]=min(choices,key=lambda p:(quality(i,p[0]),quality(j,p[1])))
assert len(ip)==79 and len(edges)==1479 and len(inherited)==866
required={(i,j) for i,j in ip.items()}
for (i,j),(a,b) in inherited.items(): required.update(((i,a),(j,b)))
def module(name,imports,body):
    (OUT/(name+".lean")).write_text("\n".join(["import "+x for x in imports]+[
        "namespace "+NS,"open ShannonBounds SimpleGraph ShannonBounds.BaseC7",
        "set_option maxRecDepth 1000000","set_option maxHeartbeats 64000000",
        "set_option synthInstance.maxSize 8000"]+body+["end "+NS])+"\n")
# One module per new factor. A sublist term has a linear number of primitive
# constructors; an exceptional reordered list uses an explicit Boolean inclusion
# test, checked by the kernel. No assertion from Python is admitted as an axiom.
for i in range(88):
    need=sorted(j for ii,j in required if ii==i)
    if not need:continue
    body=[]
    for j in need:
        name=f"contain{i}_{j}"
        ops=sublist_ops(F[i],old[j])
        if F[i]==old[j]:
            body += [f"theorem {name} : Factor{i}.pts.toFinset ⊆ FalsifaiC7.Factors.factorSet {j} := by",
                     "  intro x hx","  exact hx"]
        elif ops is not None:
            term="List.Sublist.slnil"
            for x,take in reversed(ops):
                term=f"(List.Sublist.{('cons₂' if take else 'cons')} ({x} : BaseC7.Code) {term})"
            body += [f"private theorem sub{i}_{j} : Factor{i}.pts <+ FalsifaiC7.Factors.factorLists {j} := by",
                     "  exact "+term,
                     f"theorem {name} : Factor{i}.pts.toFinset ⊆ FalsifaiC7.Factors.factorSet {j} := by",
                     "  intro x hx",
                     f"  exact List.mem_toFinset.mpr (sub{i}_{j}.subset (List.mem_toFinset.mp hx))"]
        else:
            body += [f"private theorem member{i}_{j} : Factor{i}.pts.all (fun x => decide (x ∈ FalsifaiC7.Factors.factorLists {j})) = true := by decide +kernel",
                     f"theorem {name} : Factor{i}.pts.toFinset ⊆ FalsifaiC7.Factors.factorSet {j} := by",
                     "  intro x hx",
                     f"  have h := List.all_eq_true.mp member{i}_{j} x (List.mem_toFinset.mp hx)",
                     "  exact List.mem_toFinset.mpr (of_decide_eq_true h)"]
        body.append(f"#print axioms {name}")
    j=ip[i]
    body += [f"theorem independent{i} : G5.IsIndepSet ↑Factor{i}.pts.toFinset := by",
             "  intro x hx y hy hne hadj",
             f"  exact (FalsifaiC7.Factors.factorIndependent {j}) (contain{i}_{j} hx) (contain{i}_{j} hy) hne hadj",
             f"#print axioms independent{i}"]
    module(f"ReuseFactor{i}",["FalsifaiC7.Factors",f"FalsifaiC7.X002.Factor{i}Data"],body)
for i in range(88):
    es=[(j,a,b) for (ii,j),(a,b) in inherited.items() if ii==i]
    if not es:continue
    body=[]
    for j,a,b in es:
        body += [f"theorem edge{i}_{j} : Sep G5 Factor{i}.pts.toFinset Factor{j}.pts.toFinset := by",
                 "  intro x hx y hy hc",
                 f"  exact FalsifaiC7.Factors.crossSound {a} {b} (by decide +kernel) x (contain{i}_{a} hx) y (contain{j}_{b} hy) hc",
                 f"#print axioms edge{i}_{j}"]
    module(f"ReuseEdges{i}",[f"FalsifaiC7.X002.ReuseFactor{a}" for a in sorted({i}|{j for j,_,_ in es})],body)
module("ReuseIndependence",[f"FalsifaiC7.X002.ReuseFactor{i}" for i in sorted(ip)],[])
module("ReuseSeparation",[f"FalsifaiC7.X002.ReuseEdges{i}" for i in sorted({i for i,j in inherited})],[])
report={"exact_old_factors":21,"old_parent_independence":len(ip),"new_independence":[i for i in range(88) if i not in ip],
        "positive_edges":len(edges),"inherited_edges":len(inherited),"new_edges":[[i,j] for i,j in edges if (i,j) not in inherited],
        "independence_parents":ip,"edge_parents":[[i,j,a,b] for (i,j),(a,b) in inherited.items()],
        "containment_certificates":len(required),
        "sublist_containment_certificates":sum(sublist_ops(F[i],old[j]) is not None for i,j in required),
        "scope":"Source generation only. Lean compilation and transitive axiom audit required; do not replace live geometry proof without acceptance."}
(OUT/"reuse-plan.json").write_text(json.dumps(report,indent=2)+"\n")
print("Reuse plan:",{k:v for k,v in report.items() if k not in ("edge_parents","new_edges","independence_parents")})
