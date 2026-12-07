/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideChunks

namespace FalsifaiC7.TenSide
open ShannonBounds SimpleGraph FalsifaiC7.Factors FalsifaiC7.FactorMasks
open FalsifaiC7.Parity FalsifaiC7.PhysicalParity
open ShannonBounds.BaseC7
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 8000

-- Avoid normalization of huge concrete sets by a style-only linter.
set_option linter.constructorNameAsVariable false

-- Keep exchange data guarded during ordinary elaboration; explicitly unfold for kernel checking.
theorem dropsListNodup : dropsList.Nodup := by
  unfold dropsList
  decide +kernel

theorem addsListNodup : addsList.Nodup := by
  unfold addsList
  decide +kernel

theorem dropCard : drops.card = 272 := by
  rw [drops, List.toFinset_card_of_nodup dropsListNodup] <;>
    (unfold dropsList; rfl)

theorem addCard : adds.card = 272 := by
  rw [adds, List.toFinset_card_of_nodup addsListNodup] <;>
    (unfold addsList; rfl)

#print axioms dropsListNodup
#print axioms addsListNodup

def pointConf (p q : Point) : Bool := wconf p.1 q.1 && wconf p.2 q.2

theorem pointConf_iff (p q : Point) : pointConf p q = true ↔ conflict G10 p q := by
  rw [conflict_strongProd_iff,pointConf,Bool.and_eq_true,conflict_G5,conflict_G5]


#print axioms dropCard
#print axioms addCard

end FalsifaiC7.TenSide
