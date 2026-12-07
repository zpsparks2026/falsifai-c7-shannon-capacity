/- Copyright (c) 2026 Zach Sparks (falsIF.ai), MIT. Uncompiled integrated exchange candidate. -/
import FalsifaiC7.TenSideKernel.BasicData
import FalsifaiC7.TenSideKernel.DropOKPartGroup0
import FalsifaiC7.TenSideKernel.DropOKPartGroup1
import FalsifaiC7.TenSideKernel.DropOKPartGroup2
import FalsifaiC7.TenSideKernel.FreshOKPartGroup0
import FalsifaiC7.TenSideKernel.FreshOKPartGroup1
import FalsifaiC7.TenSideKernel.FreshOKPartGroup2
import FalsifaiC7.TenSideKernel.FreshOKPartGroup3
import FalsifaiC7.TenSideKernel.FreshOKPartGroup4
import FalsifaiC7.TenSideKernel.AddedOKPartGroup0
import FalsifaiC7.TenSideKernel.AddedOKPartGroup1
import FalsifaiC7.TenSideKernel.AddedOKPartGroup2
import FalsifaiC7.TenSideKernel.AddedOKPartGroup3
import FalsifaiC7.TenSideKernel.AddedOKPartGroup4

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

theorem dropOK : dropsList.all inCore = true := by
  exact dropAll dropOKPart0 dropOKPart1 dropOKPart2 dropOKPart3 dropOKPart4 dropOKPart5 dropOKPart6 dropOKPart7 dropOKPart8 dropOKPart9 dropOKPart10 dropOKPart11 dropOKPart12 dropOKPart13 dropOKPart14 dropOKPart15 dropOKPart16

theorem freshOK : addsList.all (fun p => !inCore p) = true := by
  exact addAll freshOKPart0 freshOKPart1 freshOKPart2 freshOKPart3 freshOKPart4 freshOKPart5 freshOKPart6 freshOKPart7 freshOKPart8 freshOKPart9 freshOKPart10 freshOKPart11 freshOKPart12 freshOKPart13 freshOKPart14 freshOKPart15 freshOKPart16 freshOKPart17 freshOKPart18 freshOKPart19 freshOKPart20 freshOKPart21 freshOKPart22 freshOKPart23 freshOKPart24 freshOKPart25 freshOKPart26 freshOKPart27 freshOKPart28 freshOKPart29 freshOKPart30 freshOKPart31 freshOKPart32 freshOKPart33

theorem addedOK : addsList.all (fun p => addsList.all (fun q => p == q || !pointConf p q)) = true := by
  exact addAll addedOKPart0 addedOKPart1 addedOKPart2 addedOKPart3 addedOKPart4 addedOKPart5 addedOKPart6 addedOKPart7 addedOKPart8 addedOKPart9 addedOKPart10 addedOKPart11 addedOKPart12 addedOKPart13 addedOKPart14 addedOKPart15 addedOKPart16 addedOKPart17 addedOKPart18 addedOKPart19 addedOKPart20 addedOKPart21 addedOKPart22 addedOKPart23 addedOKPart24 addedOKPart25 addedOKPart26 addedOKPart27 addedOKPart28 addedOKPart29 addedOKPart30 addedOKPart31 addedOKPart32 addedOKPart33

#print axioms dropOK
#print axioms freshOK
#print axioms dropCard
#print axioms addCard
#print axioms addedOK

end FalsifaiC7.TenSide
