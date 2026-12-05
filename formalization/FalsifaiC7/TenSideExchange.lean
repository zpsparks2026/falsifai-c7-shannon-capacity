import FalsifaiC7.TenSideData

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

theorem dropOK : dropsList.all inCore = true := by native_decide
theorem freshOK : addsList.all (fun p => !inCore p) = true := by native_decide
theorem dropCard : drops.card = 272 := by native_decide
theorem addCard : adds.card = 272 := by native_decide

theorem dropsSubset : drops ⊆ core := by
  intro p hp
  apply (inCore_iff p).mp
  exact List.all_eq_true.mp dropOK p (by simpa [drops] using hp)

theorem addsFresh : Disjoint adds core := by
  rw [Finset.disjoint_left]
  intro p hp hc
  have hh := List.all_eq_true.mp freshOK p (by simpa [adds] using hp)
  rw [(inCore_iff p).mpr hc] at hh
  contradiction

def pointConf (p q : Point) : Bool := wconf p.1 q.1 && wconf p.2 q.2

theorem pointConf_iff (p q : Point) : pointConf p q = true ↔ conflict G10 p q := by
  rw [conflict_strongProd_iff,pointConf,Bool.and_eq_true,conflict_G5,conflict_G5]

theorem addedOK : addsList.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  native_decide

theorem addedIndependent : G10.IsIndepSet ↑adds := by
  intro p hp q hq hn ha
  have h₁ := List.all_eq_true.mp addedOK p (by simpa [adds] using hp)
  have h₂ := List.all_eq_true.mp h₁ q (by simpa [adds] using hq)
  simp only [Bool.or_eq_true,beq_iff_eq] at h₂
  rcases h₂ with he | hf
  · exact hn he
  · rw [(pointConf_iff p q).mpr (Or.inr ha)] at hf
    contradiction

/-- Only points in the closed confusability fibre of an insertion need
    inspection. Every such original point must occur in the removal list. -/
def fibreOK (p : Point) (i : Fin 7) : Bool :=
  ((tList (rectLabels i).1).filter (wconf p.1)).all (fun x =>
    ((tList (rectLabels i).2).filter (wconf p.2)).all (fun y => dropsList.contains (x,y)))

theorem allFibresOK : addsList.all (fun p => (List.finRange 7).all (fibreOK p)) = true := by
  native_decide

theorem removedEveryConflict (p q : Point) (hp : p ∈ adds) (hq : q ∈ core)
    (hc : conflict G10 p q) : q ∈ drops := by
  obtain ⟨i,_,hqi⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hqi
  have hc' := conflict_strongProd_iff.mp hc
  have h₁ := List.all_eq_true.mp allFibresOK p (by simpa [adds] using hp)
  have h₂ := List.all_eq_true.mp h₁ i (List.mem_finRange i)
  have hx' : q.1 ∈ (tList (rectLabels i).1).filter (wconf p.1) :=
    List.mem_filter.mpr ⟨(memTList _ _).mpr hx,(conflict_G5 _ _).mp hc'.1⟩
  have hy' : q.2 ∈ (tList (rectLabels i).2).filter (wconf p.2) :=
    List.mem_filter.mpr ⟨(memTList _ _).mpr hy,(conflict_G5 _ _).mp hc'.2⟩
  have h₃ := List.all_eq_true.mp h₂ q.1 hx'
  have h₄ := List.all_eq_true.mp h₃ q.2 hy'
  simpa [drops] using h₄

def kept : Finset Point := core \ drops
def side : Finset Point := kept ∪ adds

theorem keptIndependent : G10.IsIndepSet ↑kept := by
  intro p hp q hq hn ha
  exact coreIndependent (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 hn ha

theorem keptAddsSep : Sep G10 kept adds := by
  intro p hp q hq hc
  exact (Finset.mem_sdiff.mp hp).2
    (removedEveryConflict q p hq (Finset.mem_sdiff.mp hp).1 (conflict_symm hc))

theorem sideIndependent : G10.IsIndepSet ↑side := by
  intro p hp q hq hn ha
  rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
  · exact keptIndependent hp hq hn ha
  · exact keptAddsSep p hp q hq (Or.inr ha)
  · exact keptAddsSep q hq p hp (Or.inr ha.symm)
  · exact addedIndependent hp hq hn ha

theorem sideCard : side.card = 134753 := by
  have hd : Disjoint kept adds := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact keptAddsSep p hp p hq (Or.inl rfl)
  rw [side,Finset.card_union_of_disjoint hd,kept,Finset.card_sdiff_of_subset dropsSubset,
    coreCard,dropCard,addCard]


#print axioms sideIndependent
#print axioms sideCard

end FalsifaiC7.TenSide
