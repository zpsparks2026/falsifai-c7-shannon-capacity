#!/usr/bin/env python3
"""X002 adaptation of the pinned f3e3c011fc2fd8c37114aa347a2ac6b84e0083f6 physical DAG generator.
Uses the unchanged abstract terminal code and new verified side J/Q proofs.
Emit concrete Lean graph realizations and recursively justified witnesses.

All graph objects are proof-backed finite sets. No enumeration of the final
physical code is attempted. Numerical arithmetic and finite label-table
checks use kernel-checked decisions. Every positive terminal separation is backed by
an actual Sep theorem, not accepted on trust from the Python reconstruction.
"""
from generate_recursive import ROOT, ALPHABET, REL, WIDTHS, flip, load, reconstruct

def emit_physical(spec, cert):
    nodes,reps,ports,reasons = (spec[x] for x in ("nodes","reps","ports","reasons"))
    out = ROOT / "formalization/FalsifaiC7/X002/GeneratedDAG"
    out.mkdir(parents=True,exist_ok=True)
    ns = "FalsifaiC7.X002.GeneratedDAG"
    head = [
        "open ShannonBounds SimpleGraph Letter FalsifaiC7.Gadget FalsifaiC7.Assembly",
        "open FalsifaiC7.Parity FalsifaiC7.PhysicalParity FalsifaiC7.FactorMasks FalsifaiC7.TokenTransport",
        "open ShannonBounds.BaseC7",
        "open scoped BigOperators",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "set_option synthInstance.maxSize 8000",
        "set_option exponentiation.threshold 50000",
    ]
    sidecounts = {int(k):tuple(map(int,v)) for k,v in cert["sideCounts"].items()}
    lines = []
    frame_memo, side_memo, cross_memo = {}, {}, {}
    args = {}
    def put(*s):
        lines.extend(s)
    def L(a):
        return "."+a
    def width(i):
        assert nodes[i]["width"]%5 == 0
        return nodes[i]["width"]//5
    def weights_def(name,values):
        put(f"def {name} : Letter → Nat",
            *[f"  | .{a} => {values[a]}" for a in ALPHABET])
    def frame(i,j):
        if i==j:
            return f"(frameRefl node{i})"
        if (i,j) in frame_memo:
            return frame_memo[i,j]
        a,b = nodes[i],nodes[j]
        assert (a["frame"],a["orientation"],a["width"])==(b["frame"],b["orientation"],b["width"])
        p,q = a["key"],b["key"]
        if p[0]==q[0]=="f":
            rhs = f"flipFrame {frame(p[1],q[1])}"
        elif p[0]=="f":
            u = nodes[p[1]]["key"]
            assert u[0]=="f"
            rhs = f"frameTrans (flipTwiceFrame node{u[1]}) {frame(u[1],j)}"
        elif q[0]=="f":
            u = nodes[q[1]]["key"]
            assert u[0]=="f"
            rhs = f"frameTrans {frame(i,u[1])} (frameSymm (flipTwiceFrame node{u[1]}))"
        else:
            assert p[0] in ("p","h") and q[0] in ("p","h") and p[1:3]==q[1:3]
            l,r,s,fs,h,v = args[i]
            l2,r2,t,ft,h2,v2 = args[j]
            assert (l,r)==(l2,r2)
            rhs = f"mixedPowerFrame node{l} node{s} node{t} node{r} {fs} {ft} {h} {v} {h2} {v2}"
        name=f"frame{i}_{j}"
        put(f"theorem {name} : Frame node{i} node{j} :=", "  "+rhs)
        frame_memo[i,j]=name
        return name
    def side(i,mode):
        if (i,mode) in side_memo:
            return side_memo[i,mode]
        n=nodes[i]
        name=f"side{i}_{mode}"
        if mode=="own":
            q=n["s"]["A"]+n["s"]["D"]
            j=n["s"]["N"]+q
            put(f"noncomputable def {name} : Side node{i} := ownSide node{i}",
                f"theorem {name}_j : {name}.j = {j} := by",
                f"  simp only [{name},ownSide_j,nodeWeight{i}]",
                "  decide",
                f"theorem {name}_q : {name}.q = {q} := by",
                f"  simp only [{name},ownSide_q,nodeWeight{i}]",
                "  decide")
        else:
            assert mode=="flat" and n["ordinary"]
            k=width(i)
            j,q=sidecounts[k]
            if k==2:
                S="sideTwo"
                hi="sideTwoIndependent"
                hj="sideTwoCard"
                hq="sideTwoFar"
            else:
                P=f"FalsifaiC7.X002.Side{k}Code"
                S=f"(codeSet FalsifaiC7.X002.Physical.transformedRealisation {P}.code)"
                hi=f"{P}.transformedPhysicalIndependence"
                hj=f"{P}.transformedPhysicalSize"
                hq=f"{P}.physicalQ"
            put(f"noncomputable def {name} : Side node{i} := flatSide node{i} {S} {hi}",
                f"theorem {name}_j : {name}.j = {j} := by",
                f"  rw [{name},flatSideJ,{hj}]",
                f"theorem {name}_q : {name}.q = {q} := by",
                f"  rw [{name},flatSideQ _ _ _ ordinary{i},{hq}]")
        side_memo[i,mode]=name
        return name
    # All physical gadget declarations are in dependency order. They are
    # noncomputable so no gigantic set is evaluated to prove a count.
    for i,n in enumerate(nodes):
        op,*p=n["key"]
        weights_def(f"weights{i}",n["s"])
        if op=="b":
            put(f"noncomputable def node{i} : Block 1 := base",
                f"theorem nodeWeight{i} (a : Letter) : node{i}.w a = weights{i} a := by",
                f"  rw [node{i},baseWeight]", "  cases a <;> decide",
                f"theorem ordinary{i} : Ordinary node{i} := baseOrdinary")
        elif op=="f":
            l=p[0]
            put(f"noncomputable def node{i} : Block {width(i)} := flip node{l}",
                f"theorem nodeWeight{i} (a : Letter) : node{i}.w a = weights{i} a := by",
                f"  change node{l}.w (flipLetter a) = _",
                f"  rw [nodeWeight{l}]", "  cases a <;> decide")
            if n["ordinary"]:
                put(f"theorem ordinary{i} : Ordinary node{i} := flipOrdinary node{l} ordinary{l}")
        else:
            l,r=p[:2]
            s,h,v=p[2:] if op=="h" else (l,"own","own")
            fs=frame(l,s)
            hs,vs=side(l,h),side(l,v)
            args[i]=(l,r,s,fs,hs,vs)
            # Apply the physical weight theorem explicitly with its graph and
            # arities fixed. Rewrite only the resulting numerical expression,
            # using function extensionality for child weight functions.
            weight_rules = [
                f"show node{u}.w = weights{u} from funext nodeWeight{u}"
                for u in dict.fromkeys((l,s,r))
            ]
            side_rules = list(dict.fromkeys((f"{hs}_j",f"{hs}_q",f"{vs}_j",f"{vs}_q")))
            numeric_rules = ",".join(weight_rules + side_rules)
            put(f"noncomputable def node{i} : Block {width(i)} :=",
                f"  mixedPower node{l} node{s} node{r} {fs} {hs} {vs}",
                f"theorem nodeWeight{i} (a : Letter) : node{i}.w a = weights{i} a := by",
                "  calc",
                f"    node{i}.w a = mixedWeights node{l}.w node{s}.w node{r}.w {hs}.j {hs}.q {vs}.j {vs}.q a :=",
                f"      mixedPowerWeight (F := G5) (m := {width(l)}) (n := {width(r)}) node{l} node{s} node{r} {fs} {hs} {vs} a",
                f"    _ = weights{i} a := by",
                f"      rw [{numeric_rules}] <;> cases a <;> decide")
            if n["ordinary"]:
                put(f"theorem ordinary{i} : Ordinary node{i} :=",
                    f"  ordinaryPowerIsOrdinary node{l} node{r} ordinary{l} ordinary{r}")
    # The source-level cross proof mirrors the exact recursive witness
    # relation, and checks every frame and shared-side identity explicitly.
    def cross(i,a,j,b):
        key=(i,a,j,b)
        if key in cross_memo:
            return cross_memo[key]
        assert a+b in REL
        if i==j:
            return f"(node{i}.hsep {L(a)} {L(b)} (by decide))"
        u,v=nodes[i],nodes[j]
        assert (u["width"],u["frame"],u["orientation"])==(v["width"],v["frame"],v["orientation"])
        p,q=u["key"],v["key"]
        if a in "BOHV" or b in "BOHV":
            rhs=f"frameSep node{i} node{j} {frame(i,j)} {L(a)} {L(b)} (by decide) (by decide)"
        elif p[0]==q[0]=="f":
            rhs=cross(p[1],flip(a),q[1],flip(b))
        else:
            assert p[0] in ("p","h") and q[0] in ("p","h") and p[1:3]==q[1:3]
            l,r,s,fs,h,v1=args[i]
            l2,r2,t,ft,h2,v2=args[j]
            assert (l,r)==(l2,r2)
            if {a,b}=={"N","A"}:
                assert h==h2
            if {a,b}=={"N","D"}:
                assert v1==v2
            rec=cross(s,a,t,b)
            hh="(by intro _; rfl)" if h==h2 else "(by intro h; simp at h)"
            hv="(by intro _; rfl)" if v1==v2 else "(by intro h; simp at h)"
            rhs=(f"mixedPowerAuxSep node{l} node{s} node{t} node{r} {fs} {ft} {h} {v1} {h2} {v2}"
                 f" {L(a)} {L(b)} (by decide) (by decide) (by decide) {rec} {hh} {hv}")
        name=f"cross{i}{a}_{j}{b}"
        put(f"theorem {name} : ShannonBounds.Sep (strongPower G5 {width(i)}) (node{i}.P {L(a)}) (node{j}.P {L(b)}) :=",
            "  "+rhs)
        cross_memo[key]=name
        return name

    # Each chunk imports the preceding chunk. This prevents a single
    # monolithic elaboration and preserves proof checkpoints.
    def flush_chunks(stem, chunks, first_imports):
        for i,chunk in enumerate(chunks):
            imports=first_imports if i==0 else [f"import {ns}.{stem}{i-1}"]
            (out/f"{stem}{i}.lean").write_text("\n".join(imports+[f"namespace {ns}"]+head+chunk+[f"end {ns}"])+"\n")
        return f"{ns}.{stem}{len(chunks)-1}"

    # Node groups must not split declarations in the middle. Split at
    # complete top-level declaration boundaries of a bounded source size.
    def split_decls(src, limit=110):
        decls=[]; cur=[]
        for line in src:
            if line.startswith(("def ","noncomputable def ","theorem ")) and cur:
                decls.append(cur); cur=[]
            cur.append(line)
        if cur: decls.append(cur)
        chunks=[]; buf=[]
        for d in decls:
            if buf and len(buf)+len(d)>limit:
                chunks.append(buf); buf=[]
            buf+=d
        if buf: chunks.append(buf)
        return chunks
    node_import=flush_chunks("Nodes",split_decls(lines),[
        "import FalsifaiC7.TokenTransport","import FalsifaiC7.X002.AllSides",
        "import FalsifaiC7.GeneratedTerminal.Tokens","import FalsifaiC7.X002.TerminalNumericData"])
    lines=[]

    # Fin.cases eliminates into Sort, unlike the membership-based fin_cases
    # tactic. Emit a dependent function, preserving the original index order.
    # Its zero/succ reductions are definitional (Fin.cases_zero/cases_succ).
    def dependent_cases(terms, family):
        n = len(terms)
        assert n > 0
        result = ["(fun j : Fin 0 => Fin.elim0 j)"]
        for k in reversed(range(n)):
            index = "(j" + ".succ"*k + ")"
            result = [f"(@Fin.cases {n-k-1} (fun j : Fin {n-k} => {family(index)})",
                      *["  "+s for s in terms[k]],
                      *["  "+s for s in result[:-1]],
                      "  "+result[-1]+")"]
        return result

    def apply_cases(terms, family, arg):
        body = dependent_cases(terms, family)
        body[-1] += " " + arg
        return ["  "+s for s in body]

    # Canonical representatives use the exact same ordered operand list
    # whenever the certificate identifies them as identical.
    rep_memo={}
    repnames=[]
    repweight=[]
    put("def repDims : Fin 3 → Nat := ![8,16,11]",
        "theorem repDims_sum : (∑ i, repDims i) = 35 := by decide",
        "/-- Same upstream T3b words; admissibility checked by the kernel. -/",
        "def checkedS3b : Subst Letter Letter.sep 3 :=",
        "  ⟨Substitutions.T3b, by decide, by decide⟩",
        "#print axioms checkedS3b")
    for ri,r in enumerate(reps):
        ids=tuple(r["ids"])
        if len(ids)==1:
            repnames.append(f"node{ids[0]}")
            repweight.append(f"nodeWeight{ids[0]}")
            continue
        if ids in rep_memo:
            ni=rep_memo[ids]
            repnames.append(f"rep{ni}"); repweight.append(f"repWeight{ni}")
            continue
        rep_memo[ids]=ri
        repnames.append(f"rep{ri}"); repweight.append(f"repWeight{ri}")
        a,b,c=ids
        weights_def(f"repWeights{ri}",r["s"])
        put(f"noncomputable def repInputs{ri} (i : Fin 3) : Block (repDims i) :=",
            *apply_cases([[f"node{j}"] for j in ids], lambda i: f"Block (repDims {i})", "i"),
            f"def repInputWeights{ri} : Fin 3 → Letter → Nat := ![weights{a},weights{b},weights{c}]",
            f"theorem repInputWeight{ri} (i : Fin 3) (a : Letter) :",
            f"    (repInputs{ri} i).w a = repInputWeights{ri} i a := by",
            "  fin_cases i",
            *[f"  · exact nodeWeight{j} a" for j in ids],
            f"noncomputable def rep{ri} : Block 35 :=",
            f"  resizeBlock repDims_sum (Realisation.multiSubst repDims repInputs{ri} checkedS3b)",
            f"theorem repWeight{ri} (a : Letter) : rep{ri}.w a = repWeights{ri} a := by",
            f"  rw [rep{ri},resizeBlockWeight,w_multiSubst]",
            f"  simp_rw [repInputWeight{ri}]",
            "  cases a <;> decide",
            f"#print axioms repWeight{ri}")
    # Generate all recursive proofs needed by terminal positive entries.
    # Each positive pair gets a real theorem before the Boolean relation
    # can be admitted as a physical Realisation.
    edge_proofs=[]
    for (i,j),why in sorted(reasons.items()):
        u,v=ports[i],ports[j]
        if why[0]=="sameRep":
            assert repnames[u["rep"]]==repnames[v["rep"]]
            hp=f"({repnames[u['rep']]}.hsep {L(u['a'])} {L(v['a'])} (by decide))"
        else:
            assert len(u["ids"])==len(v["ids"])==1
            hp=cross(u["ids"][0],u["a"],v["ids"][0],v["a"])
        edge_proofs.append((i,j,hp))
    rep_import=flush_chunks("Reps",split_decls(lines),[f"import {node_import}"])
    lines=[]
    n=len(ports)
    put(f"def tokenBlocksTable : Vector Nat {n} := #v["+",".join(str(p["width"]//5) for p in ports)+"]",
        f"def tokenBlocks (a : Fin {n}) : Nat := tokenBlocksTable[a.val]'a.isLt",
        f"theorem tokenWidthBlocks : ∀ a : Fin {n}, GeneratedTerminal.tokenWidth a = 5*tokenBlocks a := by decide",
        f"noncomputable def tokenSet (a : Fin {n}) : Finset (Fin (tokenBlocks a) → BaseC7.Code) :=",
        *apply_cases([[f"({repnames[p['rep']]}.P Letter.{p['a']})"] for p in ports],
                     lambda a: f"Finset (Fin (tokenBlocks {a}) → BaseC7.Code)", "a"),
        f"theorem tokenIndependent (a : Fin {n}) : (strongPower G5 (tokenBlocks a)).IsIndepSet ↑(tokenSet a) :=",
        *apply_cases([[f"({repnames[p['rep']]}.hindep Letter.{p['a']})"] for p in ports],
                     lambda a: f"(strongPower G5 (tokenBlocks {a})).IsIndepSet ↑(tokenSet {a})", "a"))
    weight_terms = []
    for p in ports:
        # Exact numeric equality is a separate pure-arithmetic goal; the
        # physical side is reduced only through the proved weight lemma.
        name=repnames[p["rep"]]
        wlemma=repweight[p["rep"]]
        weight_terms.append(["(by", f"  change {name}.w {L(p['a'])} = {p['w']}",
                             f"  rw [{wlemma}]", "  decide)"])
    put(f"theorem tokenWeightSound (a : Fin {n}) : (tokenSet a).card = FalsifaiC7.X002.TerminalNumeric.tokenWeight a :=",
        *apply_cases(weight_terms, lambda a: f"(tokenSet {a}).card = FalsifaiC7.X002.TerminalNumeric.tokenWeight {a}", "a"))
    put(f"noncomputable def atWidth (k : Nat) (a : Fin {n}) : Finset (Fin k → BaseC7.Code) :=",
        "  pad k (tokenSet a)",
        "structure EdgeWitness where",
        f"  a : Fin {n}",f"  b : Fin {n}",
        "  sound : ∀ k : Nat, ShannonBounds.Sep (strongPower G5 k) (atWidth k a) (atWidth k b)")
    (out/"Tokens.lean").write_text("\n".join([f"import {rep_import}",f"namespace {ns}"]+head+lines+[f"end {ns}"])+"\n")
    # EdgeWitness only stores two indices and a proof field. Its executable
    # projection is therefore independent of the noncomputable physical sets.
    chunks=[edge_proofs[i:i+64] for i in range(0,len(edge_proofs),64)]
    for c,edges in enumerate(chunks):
        body=[f"import {ns}.Tokens",f"namespace {ns}"]+head
        body += [f"def edges{c} : List EdgeWitness := [",
                 ",\n".join(f"  ⟨{i},{j},fun k => padSep {hp} k⟩" for i,j,hp in edges),
                 "]",f"end {ns}"]
        (out/f"Edges{c}.lean").write_text("\n".join(body)+"\n")
    lines=[f"import {ns}.Edges{i}" for i in range(len(chunks))]+[f"namespace {ns}"]+head
    lines += [
        "def allEdges : List EdgeWitness := "+" ++ ".join(f"edges{i}" for i in range(len(chunks))),
        f"def edgePairs : List (Fin {n} × Fin {n}) := allEdges.map (fun e => (e.a,e.b))",
        # Project the actual proof-carrying list once, then check every row
        # in isolation. No trusted substitution for the physical witnesses.
        f"def edgePairsLiteral : List (Fin {n} × Fin {n}) := [" +
            ",".join(f"({i},{j})" for i,j,_ in edge_proofs) + "]",
        "theorem edgePairsEq : edgePairs = edgePairsLiteral := by rfl",
        f"theorem containsFilteredFirst (xs : List (Fin {n} × Fin {n})) (a b : Fin {n}) :",
        "    (xs.filter (fun p => p.1 == a)).contains (a,b) = xs.contains (a,b) := by",
        "  apply FalsifaiC7.Parity.bool_eq_of_iff",
        "  simp [List.contains_iff_mem, List.mem_filter]",
    ]
    # Isolate the shared projection and each bounded group of relation rows.
    # This permits pilot builds and keeps completed groups recoverable.
    (out/"EdgePairs.lean").write_text("\n".join(lines+[f"end {ns}"])+"\n")
    assert n == 87 and len(edge_proofs) == 496
    assert len({(i,j) for i,j,_ in edge_proofs}) == 496
    row_modules = []
    for start in range(0,n,16):
        module = f"RelationRows{start//16}"
        row_modules.append(module)
        lines = [f"import {ns}.EdgePairs",f"namespace {ns}"]+head
        for i in range(start,min(n,start+16)):
            row = "[" + ",".join(f"({a},{b})" for a,b,_ in edge_proofs if a == i) + "]"
            lines += [
                f"def edgeRow{i} : List (Fin {n} × Fin {n}) := {row}",
                f"theorem edgeRowEq{i} : edgePairsLiteral.filter (fun p => p.1 == ({i} : Fin {n})) = edgeRow{i} := by decide +kernel",
                f"theorem rowCheck{i} : ∀ b : Fin {n}, GeneratedTerminal.sep {i} b = edgeRow{i}.contains ({i},b) := by decide +kernel",
                f"theorem relationRow{i} (b : Fin {n}) : GeneratedTerminal.sep {i} b = edgePairs.contains ({i},b) := by",
                f"  rw [edgePairsEq, ← containsFilteredFirst edgePairsLiteral ({i} : Fin {n}) b, edgeRowEq{i}]",
                f"  exact rowCheck{i} b",
                f"#print axioms relationRow{i}",
            ]
        (out/f"{module}.lean").write_text("\n".join(lines+[f"end {ns}"])+"\n")
    lines = [f"import {ns}.{module}" for module in row_modules]+[f"namespace {ns}"]+head
    lines += [
        f"theorem relationMatches : ∀ a b : Fin {n}, GeneratedTerminal.sep a b = edgePairs.contains (a,b) := by",
        "  intro a",
        "  fin_cases a",
        *[f"  · exact relationRow{i}" for i in range(n)],
        "#print axioms relationMatches",
        f"theorem actualTokenSep (a b : Fin {n}) (h : GeneratedTerminal.sep a b = true) (k : Nat) :",
        "    ShannonBounds.Sep (strongPower G5 k) (atWidth k a) (atWidth k b) := by",
        "  rw [relationMatches] at h",
        "  have hm : (a,b) ∈ edgePairs := by simpa using h",
        "  change (a,b) ∈ allEdges.map (fun e => (e.a,e.b)) at hm",
        "  obtain ⟨e,he,hpair⟩ := List.mem_map.mp hm",
        "  have ha : e.a = a := congrArg Prod.fst hpair",
        "  have hb : e.b = b := congrArg Prod.snd hpair",
        "  simpa only [ha,hb] using e.sound k",
        f"noncomputable def blockRealisation (k : Nat) : Realisation (Fin {n}) GeneratedTerminal.sep (strongPower G5 k) where",
        "  P := atWidth k",
        "  hindep a := padIndependent (tokenIndependent a) k",
        "  hsep a b h := actualTokenSep a b h k",
        f"theorem blockWeight (k : Nat) (a : Fin {n}) : (blockRealisation k).w a =",
        "    if tokenBlocks a = k then FalsifaiC7.X002.TerminalNumeric.tokenWeight a else 0 := by",
        "  change (pad k (tokenSet a)).card = _",
        "  rw [padCard,tokenWeightSound]",
        "def blockWidth : Fin 10 → Nat := !["+",".join(str(x//5) for x in WIDTHS)+"]",
        "theorem blockWidth_eq : ∀ i : Fin 10, 5*blockWidth i = FalsifaiC7.widths i := by decide",
        f"noncomputable def actualRealisation (i : Fin 10) : Realisation (Fin {n}) GeneratedTerminal.sep",
        "    (strongPower (cycleGraph 7) (FalsifaiC7.widths i)) :=",
        "  resizeCycle (blockWidth_eq i) ((blockRealisation (blockWidth i)).mapIso (toCycleIso (blockWidth i)))",
        f"theorem newTokenWidthEq (a : Fin {n}) : FalsifaiC7.X002.TerminalNumeric.tokenWidth a = GeneratedTerminal.tokenWidth a := by",
        "  fin_cases a <;> rfl",
        f"theorem actualWeights (i : Fin 10) (a : Fin {n}) :",
        "    (actualRealisation i).w a = FalsifaiC7.X002.TerminalNumeric.alignedWeight i a := by",
        "  rw [actualRealisation,resizeCycleWeight,Realisation.w_mapIso,blockWeight]",
        "  unfold FalsifaiC7.X002.TerminalNumeric.alignedWeight",
        "  rw [newTokenWidthEq]",
        "  have h : tokenBlocks a = blockWidth i ↔ GeneratedTerminal.tokenWidth a = FalsifaiC7.widths i := by",
        "    rw [tokenWidthBlocks,← blockWidth_eq]",
        "    omega",
        "  simp only [h]",
        "#print axioms actualTokenSep","#print axioms actualRealisation","#print axioms actualWeights",
        f"end {ns}",
    ]
    (out/"Realisation.lean").write_text("\n".join(lines)+"\n")
    (out/"Final.lean").write_text("\n".join([
        f"import {ns}.Realisation","import FalsifaiC7.X002.TerminalFinal",
        f"namespace {ns}","open ShannonBounds SimpleGraph",
        "/-- End-to-end lower-bound theorem candidate. Its transitive axioms",
        "    must be audited; no native-computation axiom is permitted. -/",
        "theorem c7LowerBound : (3.258840746644975107662540776574 : ℝ) <",
        "    shannonCapacity (cycleGraph 7) :=",
        "  FalsifaiC7.X002.capacityFromPhysical actualRealisation actualWeights",
        "#print axioms c7LowerBound",
        f"end {ns}",
    ])+"\n")
    print(f"Generated {len(nodes)} canonical physical gadgets for 264 instructions, {len(reps)} representations, {n} token sets, {len(edge_proofs)} positive physical edge witnesses.")
    print("Final theorem source emitted; verification and axiom audit required.")

if __name__ == "__main__":
    import hashlib,json
    old,rules,c=load()
    raw=(ROOT / "updates/2026-12-07/certificate.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1"
    cert=json.loads(raw)
    assert cert["sideCounts"]["2"]==old["sideCounts"]["2"]
    prior=reconstruct(old,rules,c)
    spec=reconstruct(cert,rules,c)
    assert all(spec[k]==prior[k] for k in ("rows","masks","reasons","idx"))
    emit_physical(spec,cert)
