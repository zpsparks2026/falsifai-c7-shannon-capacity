// Fail-closed focused compiler evidence; no replacement for Lean's kernel.
const fs = require("node:fs");
const alias = {
  "FactorMasks.histMatches._native.native_decide.ax_1_1": "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
  "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1": "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
  "Factors.allIndependentChecks._native.native_decide.ax_1_1": "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
  "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1": "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
  "Factors.crossChecks._native.native_decide.ax_1_1": "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
  "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1": "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
  "TenSide.addCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
  "TenSide.addFarCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
  "TenSide.addedOK._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
  "TenSide.allFibresOK._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
  "TenSide.dropCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
  "TenSide.dropFarCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
  "TenSide.dropOK._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
  "TenSide.tHistMatches._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
  "BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1": "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
  "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1": "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
  "BaseC7.sconf_refl._native.native_decide.ax_1_1": "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
  "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1": "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
  "BaseC7.sconf_symm._native.native_decide.ax_1_1": "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1",
  "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1": "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1",
  "relationMatches._native.native_decide.ax_1_1": "FalsifaiC7.GeneratedDAG.relationMatches._native.native_decide.ax_1_1",
  "FalsifaiC7.GeneratedDAG.relationMatches._native.native_decide.ax_1_1": "FalsifaiC7.GeneratedDAG.relationMatches._native.native_decide.ax_1_1",
  "GeneratedDAG.relationMatches._native.native_decide.ax_1_1": "FalsifaiC7.GeneratedDAG.relationMatches._native.native_decide.ax_1_1",
  "FactorMasks.sigmaDigits._native.native_decide.ax_1_1": "FalsifaiC7.FactorMasks.sigmaDigits._native.native_decide.ax_1_1",
  "FalsifaiC7.FactorMasks.sigmaDigits._native.native_decide.ax_1_1": "FalsifaiC7.FactorMasks.sigmaDigits._native.native_decide.ax_1_1",
  "FactorMasks.sigma_inverse._native.native_decide.ax_1_1": "FalsifaiC7.FactorMasks.sigma_inverse._native.native_decide.ax_1_1",
  "FalsifaiC7.FactorMasks.sigma_inverse._native.native_decide.ax_1_1": "FalsifaiC7.FactorMasks.sigma_inverse._native.native_decide.ax_1_1",
  "Factors.allSizes._native.native_decide.ax_1_1": "FalsifaiC7.Factors.allSizes._native.native_decide.ax_1_1",
  "FalsifaiC7.Factors.allSizes._native.native_decide.ax_1_1": "FalsifaiC7.Factors.allSizes._native.native_decide.ax_1_1",
  "TenSide.tauDigits._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.tauDigits._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.tauDigits._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.tauDigits._native.native_decide.ax_1_1",
  "TenSide.tauInverse._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.tauInverse._native.native_decide.ax_1_1",
  "FalsifaiC7.TenSide.tauInverse._native.native_decide.ax_1_1": "FalsifaiC7.TenSide.tauInverse._native.native_decide.ax_1_1"
};
const modes = {
  "pilot": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.RelationRows0",
      "FalsifaiC7.GeneratedDAG.RelationRows2",
      "FalsifaiC7.GeneratedDAG.RelationRows5"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.relationRow0",
      "FalsifaiC7.GeneratedDAG.relationRow1",
      "FalsifaiC7.GeneratedDAG.relationRow2",
      "FalsifaiC7.GeneratedDAG.relationRow3",
      "FalsifaiC7.GeneratedDAG.relationRow4",
      "FalsifaiC7.GeneratedDAG.relationRow5",
      "FalsifaiC7.GeneratedDAG.relationRow6",
      "FalsifaiC7.GeneratedDAG.relationRow7",
      "FalsifaiC7.GeneratedDAG.relationRow8",
      "FalsifaiC7.GeneratedDAG.relationRow9",
      "FalsifaiC7.GeneratedDAG.relationRow10",
      "FalsifaiC7.GeneratedDAG.relationRow11",
      "FalsifaiC7.GeneratedDAG.relationRow12",
      "FalsifaiC7.GeneratedDAG.relationRow13",
      "FalsifaiC7.GeneratedDAG.relationRow14",
      "FalsifaiC7.GeneratedDAG.relationRow15",
      "FalsifaiC7.GeneratedDAG.relationRow32",
      "FalsifaiC7.GeneratedDAG.relationRow33",
      "FalsifaiC7.GeneratedDAG.relationRow34",
      "FalsifaiC7.GeneratedDAG.relationRow35",
      "FalsifaiC7.GeneratedDAG.relationRow36",
      "FalsifaiC7.GeneratedDAG.relationRow37",
      "FalsifaiC7.GeneratedDAG.relationRow38",
      "FalsifaiC7.GeneratedDAG.relationRow39",
      "FalsifaiC7.GeneratedDAG.relationRow40",
      "FalsifaiC7.GeneratedDAG.relationRow41",
      "FalsifaiC7.GeneratedDAG.relationRow42",
      "FalsifaiC7.GeneratedDAG.relationRow43",
      "FalsifaiC7.GeneratedDAG.relationRow44",
      "FalsifaiC7.GeneratedDAG.relationRow45",
      "FalsifaiC7.GeneratedDAG.relationRow46",
      "FalsifaiC7.GeneratedDAG.relationRow47",
      "FalsifaiC7.GeneratedDAG.relationRow80",
      "FalsifaiC7.GeneratedDAG.relationRow81",
      "FalsifaiC7.GeneratedDAG.relationRow82",
      "FalsifaiC7.GeneratedDAG.relationRow83",
      "FalsifaiC7.GeneratedDAG.relationRow84",
      "FalsifaiC7.GeneratedDAG.relationRow85",
      "FalsifaiC7.GeneratedDAG.relationRow86"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ]
  },
  "remaining": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.RelationRows1",
      "FalsifaiC7.GeneratedDAG.RelationRows3",
      "FalsifaiC7.GeneratedDAG.RelationRows4"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.relationRow16",
      "FalsifaiC7.GeneratedDAG.relationRow17",
      "FalsifaiC7.GeneratedDAG.relationRow18",
      "FalsifaiC7.GeneratedDAG.relationRow19",
      "FalsifaiC7.GeneratedDAG.relationRow20",
      "FalsifaiC7.GeneratedDAG.relationRow21",
      "FalsifaiC7.GeneratedDAG.relationRow22",
      "FalsifaiC7.GeneratedDAG.relationRow23",
      "FalsifaiC7.GeneratedDAG.relationRow24",
      "FalsifaiC7.GeneratedDAG.relationRow25",
      "FalsifaiC7.GeneratedDAG.relationRow26",
      "FalsifaiC7.GeneratedDAG.relationRow27",
      "FalsifaiC7.GeneratedDAG.relationRow28",
      "FalsifaiC7.GeneratedDAG.relationRow29",
      "FalsifaiC7.GeneratedDAG.relationRow30",
      "FalsifaiC7.GeneratedDAG.relationRow31",
      "FalsifaiC7.GeneratedDAG.relationRow48",
      "FalsifaiC7.GeneratedDAG.relationRow49",
      "FalsifaiC7.GeneratedDAG.relationRow50",
      "FalsifaiC7.GeneratedDAG.relationRow51",
      "FalsifaiC7.GeneratedDAG.relationRow52",
      "FalsifaiC7.GeneratedDAG.relationRow53",
      "FalsifaiC7.GeneratedDAG.relationRow54",
      "FalsifaiC7.GeneratedDAG.relationRow55",
      "FalsifaiC7.GeneratedDAG.relationRow56",
      "FalsifaiC7.GeneratedDAG.relationRow57",
      "FalsifaiC7.GeneratedDAG.relationRow58",
      "FalsifaiC7.GeneratedDAG.relationRow59",
      "FalsifaiC7.GeneratedDAG.relationRow60",
      "FalsifaiC7.GeneratedDAG.relationRow61",
      "FalsifaiC7.GeneratedDAG.relationRow62",
      "FalsifaiC7.GeneratedDAG.relationRow63",
      "FalsifaiC7.GeneratedDAG.relationRow64",
      "FalsifaiC7.GeneratedDAG.relationRow65",
      "FalsifaiC7.GeneratedDAG.relationRow66",
      "FalsifaiC7.GeneratedDAG.relationRow67",
      "FalsifaiC7.GeneratedDAG.relationRow68",
      "FalsifaiC7.GeneratedDAG.relationRow69",
      "FalsifaiC7.GeneratedDAG.relationRow70",
      "FalsifaiC7.GeneratedDAG.relationRow71",
      "FalsifaiC7.GeneratedDAG.relationRow72",
      "FalsifaiC7.GeneratedDAG.relationRow73",
      "FalsifaiC7.GeneratedDAG.relationRow74",
      "FalsifaiC7.GeneratedDAG.relationRow75",
      "FalsifaiC7.GeneratedDAG.relationRow76",
      "FalsifaiC7.GeneratedDAG.relationRow77",
      "FalsifaiC7.GeneratedDAG.relationRow78",
      "FalsifaiC7.GeneratedDAG.relationRow79"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ]
  },
  "relation": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.Realisation"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.relationMatches"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ],
    "example": "example : ∀ a b : Fin 87, FalsifaiC7.GeneratedTerminal.sep a b = FalsifaiC7.GeneratedDAG.edgePairs.contains (a,b) := FalsifaiC7.GeneratedDAG.relationMatches"
  },
  "final": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.Final"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.c7LowerBound"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ],
    "example": "open ShannonBounds SimpleGraph\nexample : (3.258840743626256307481363428131 : ℝ) < shannonCapacity (cycleGraph 7) := FalsifaiC7.GeneratedDAG.c7LowerBound"
  },
  "baseline": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.Final"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.c7LowerBound"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.addedOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.allFibresOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropFarCard._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.dropOK._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1",
      "FalsifaiC7.GeneratedDAG.relationMatches._native.native_decide.ax_1_1"
    ],
    "example": "open ShannonBounds SimpleGraph\nexample : (3.258840743626256307481363428131 : ℝ) < shannonCapacity (cycleGraph 7) := FalsifaiC7.GeneratedDAG.c7LowerBound"
  },
  "exchange": {
    "imports": [
      "FalsifaiC7.TenSide"
    ],
    "names": [
      "FalsifaiC7.TenSide.addCard",
      "FalsifaiC7.TenSide.addFarCard",
      "FalsifaiC7.TenSide.addedOK",
      "FalsifaiC7.TenSide.allFibresOK",
      "FalsifaiC7.TenSide.dropCard",
      "FalsifaiC7.TenSide.dropFarCard",
      "FalsifaiC7.TenSide.dropOK",
      "FalsifaiC7.TenSide.freshOK"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ]
  },
  "exchange-final": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.Final"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.c7LowerBound"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.allIndependentChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.Factors.crossChecks._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ],
    "example": "open ShannonBounds SimpleGraph\nexample : (3.258840743626256307481363428131 : ℝ) < shannonCapacity (cycleGraph 7) := FalsifaiC7.GeneratedDAG.c7LowerBound"
  },
  "factor": {
    "imports": [
      "FalsifaiC7.Factors"
    ],
    "names": [
      "FalsifaiC7.Factors.allIndependentChecks",
      "FalsifaiC7.Factors.crossChecks"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ],
    "example": "open ShannonBounds ShannonBounds.BaseC7 FalsifaiC7.Factors\nexample : ∀ i : Fin 21, pairwiseOK (factorLists i) = true := allIndependentChecks\nexample : ∀ i j : Fin 21, separation i j = true → crossOK i j = true := crossChecks"
  },
  "factor-final": {
    "imports": [
      "FalsifaiC7.GeneratedDAG.Final"
    ],
    "names": [
      "FalsifaiC7.GeneratedDAG.c7LowerBound"
    ],
    "allowed": [
      "propext",
      "Classical.choice",
      "Quot.sound",
      "FalsifaiC7.FactorMasks.histMatches._native.native_decide.ax_1_1",
      "FalsifaiC7.TenSide.tHistMatches._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_iff_conflict._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_refl._native.native_decide.ax_1_1",
      "ShannonBounds.BaseC7.sconf_symm._native.native_decide.ax_1_1"
    ],
    "example": "open ShannonBounds SimpleGraph\nexample : (3.258840743626256307481363428131 : ℝ) < shannonCapacity (cycleGraph 7) := FalsifaiC7.GeneratedDAG.c7LowerBound"
  }
};
// Histogram integration: only the three inherited scalar dependencies may remain.
const scalarAllowed = modes["factor-final"].allowed.filter(x => !x.includes("histMatches._native") && !x.includes("tHistMatches._native"));
modes.histogram = {imports:["FalsifaiC7.FactorMasks","FalsifaiC7.TenSideAvoidCore"],names:["FalsifaiC7.FactorMasks.histMatches","FalsifaiC7.TenSide.tHistMatches"],allowed:scalarAllowed};
modes["histogram-final"] = {...modes["factor-final"],allowed:scalarAllowed};
// Final inherited scalar proof and exact standard-axiom endpoint gates.
const kernelAllowed = ["propext","Classical.choice","Quot.sound"];
modes.scalar = {imports:["ShannonBounds.CycleC7"],names:["ShannonBounds.BaseC7.sconf_symm","ShannonBounds.BaseC7.sconf_refl","ShannonBounds.BaseC7.sconf_iff_conflict"],allowed:kernelAllowed,example:"open ShannonBounds ShannonBounds.BaseC7\nexample : ∀ a < 7, ∀ b < 7, sconf a b = sconf b a := sconf_symm\nexample : ∀ a < 7, sconf a a = true := sconf_refl\nexample (a b : Fin 7) : sconf a.val b.val = true ↔ conflict Cyc7 a b := sconf_iff_conflict a b"};
modes["kernel-final"] = {...modes["factor-final"],allowed:kernelAllowed};
// Scalar-overlay build uses standard-only intermediate audits too. Historical modes unchanged.
for (const name of ["factor","histogram","exchange","pilot","remaining","relation"]) modes["kernel-"+name] = {...modes[name],allowed:kernelAllowed};
function parse(raw) {
  const clean=raw.replace(/^\d{4}-\d\d-\d\dT[0-9:.]+Z[ \t]?/gm,"").replace(/\x1b\[[0-9;]*m/g,"");
  const out=new Map();
  for(const x of clean.matchAll(/'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)){
    const names=(x[2]||"").split(",").map(x=>x.trim()).filter(Boolean).map(x=>Object.prototype.hasOwnProperty.call(alias,x)?alias[x]:x);
    const vals=[...new Set(names)].sort();
    if(out.has(x[1])&&JSON.stringify(out.get(x[1]))!==JSON.stringify(vals))throw Error("conflicting axiom reports: "+x[1]);
    out.set(x[1],vals);
  }
  return out;
}
function verify(raw, names, allowed) {
  const m=parse(raw), out={};
  for(const n of names){
    if(!m.has(n))throw Error("missing compiler axiom report: "+n);
    const vals=m.get(n),unknown=vals.filter(x=>!allowed.includes(x));
    if(unknown.length)throw Error("unexpected axioms for "+n+": "+unknown.join(", "));
    out[n]=vals;
  }
  return out;
}
function leanSource(mode) {
  const v=modes[mode];if(!v)throw Error("unknown audit mode "+mode);
  return v.imports.map(x=>"import "+x).join("\n")+"\n\nset_option pp.fullNames true\n"+(v.example?v.example+"\n":"")+"\n"+v.names.map(x=>"#print axioms "+x).join("\n")+"\n";
}
if (require.main === module) {
  const [action, mode, path] = process.argv.slice(2);
  if (!modes[mode]) throw Error("unknown mode " + mode);
  if (action === "emit") {
    if (!path) throw Error("missing Lean source path");
    fs.writeFileSync(path, leanSource(mode));
  } else if (action === "audit") {
    const result = verify(fs.readFileSync(path, "utf8"), modes[mode].names, modes[mode].allowed);
    const axioms = [...new Set(Object.values(result).flat())].sort();
    console.log(JSON.stringify({mode,reports:Object.keys(result).length,nativeAssumptions:axioms.filter(x=>x.includes(".native_decide.ax_")),axioms},null,2));
  } else throw Error("unknown action " + action);
}
module.exports = {parse,verify,leanSource,modes};
