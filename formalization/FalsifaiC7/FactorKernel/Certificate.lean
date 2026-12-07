/- Candidate exact proof-carrying bitset checks; all concrete hints checked in Lean. -/
import FalsifaiC7.SeparationData
import FalsifaiC7.FactorKernel.Factor0
import FalsifaiC7.FactorKernel.Factor1
import FalsifaiC7.FactorKernel.Factor2
import FalsifaiC7.FactorKernel.Factor3
import FalsifaiC7.FactorKernel.Factor4
import FalsifaiC7.FactorKernel.Factor5
import FalsifaiC7.FactorKernel.Factor6
import FalsifaiC7.FactorKernel.Factor7
import FalsifaiC7.FactorKernel.Factor8
import FalsifaiC7.FactorKernel.Factor9
import FalsifaiC7.FactorKernel.Factor10
import FalsifaiC7.FactorKernel.Factor11
import FalsifaiC7.FactorKernel.Factor12
import FalsifaiC7.FactorKernel.Factor13
import FalsifaiC7.FactorKernel.Factor14
import FalsifaiC7.FactorKernel.Factor15
import FalsifaiC7.FactorKernel.Factor16
import FalsifaiC7.FactorKernel.Factor17
import FalsifaiC7.FactorKernel.Factor18
import FalsifaiC7.FactorKernel.Factor19
import FalsifaiC7.FactorKernel.Factor20
import FalsifaiC7.FactorKernel.Cross0
import FalsifaiC7.FactorKernel.Cross1
import FalsifaiC7.FactorKernel.Cross2
import FalsifaiC7.FactorKernel.Cross3
import FalsifaiC7.FactorKernel.Cross4
import FalsifaiC7.FactorKernel.Cross5
import FalsifaiC7.FactorKernel.Cross6
import FalsifaiC7.FactorKernel.Cross7
import FalsifaiC7.FactorKernel.Cross8
import FalsifaiC7.FactorKernel.Cross9
import FalsifaiC7.FactorKernel.Cross10
import FalsifaiC7.FactorKernel.Cross11
import FalsifaiC7.FactorKernel.Cross12
import FalsifaiC7.FactorKernel.Cross13
import FalsifaiC7.FactorKernel.Cross14
import FalsifaiC7.FactorKernel.Cross15
import FalsifaiC7.FactorKernel.Cross16
import FalsifaiC7.FactorKernel.Cross17
import FalsifaiC7.FactorKernel.Cross18
import FalsifaiC7.FactorKernel.Cross19
import FalsifaiC7.FactorKernel.Cross20

namespace FalsifaiC7.FactorKernel
open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors
open FalsifaiC7.FactorReflection FalsifaiC7.BatchCheck FalsifaiC7.FastCheck
set_option maxRecDepth 1000000
set_option maxHeartbeats 64000000
set_option synthInstance.maxSize 8000

theorem independenceKernel : ∀ i : Fin 21, pairwiseOK (factorLists i) = true := by
  intro i
  fin_cases i
  · exact independent0
  · exact independent1
  · exact independent2
  · exact independent3
  · exact independent4
  · exact independent5
  · exact independent6
  · exact independent7
  · exact independent8
  · exact independent9
  · exact independent10
  · exact independent11
  · exact independent12
  · exact independent13
  · exact independent14
  · exact independent15
  · exact independent16
  · exact independent17
  · exact independent18
  · exact independent19
  · exact independent20

theorem crossKernel : ∀ i j : Fin 21, separation i j = true → crossOK i j = true := by
  intro i
  fin_cases i
  · exact crossChecks0
  · exact crossChecks1
  · exact crossChecks2
  · exact crossChecks3
  · exact crossChecks4
  · exact crossChecks5
  · exact crossChecks6
  · exact crossChecks7
  · exact crossChecks8
  · exact crossChecks9
  · exact crossChecks10
  · exact crossChecks11
  · exact crossChecks12
  · exact crossChecks13
  · exact crossChecks14
  · exact crossChecks15
  · exact crossChecks16
  · exact crossChecks17
  · exact crossChecks18
  · exact crossChecks19
  · exact crossChecks20
#print axioms independenceKernel
#print axioms crossKernel
end FalsifaiC7.FactorKernel
