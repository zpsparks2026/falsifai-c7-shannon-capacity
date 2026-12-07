# Run46 avoidance elaboration repair — December 7, 2026 UTC

Decision REPAIR. Start HEAD cb229f0e002d7acb4aa09de857442e0995a86f93; owner policy v1.2 blob 269f5789101665c763487d3031a6a43c294076f5 reviewed. Run46 47778187602 ten job 146490430513 failed after all data/basic/filter/fibre stages passed; geometry/parity/terminal success, DAG/final skipped. All 59 exact Lean errors in four pilot modules have the same cause: unparenthesized prefix ! in a change goal ending in = false is elaborated as negation of a decided proposition instead of Boolean negation on the left of equality. Actual first error shows !decide (... = false) = true versus listAvoidPair (...) = false. Explicitly parenthesize Boolean negation on the left of equality for all 544 concrete checks across all 14 modules, not only observed failing ones. Reversible source-only transform, no change to statement, point, mask, truth flag or count. Checked all 544 flags against the actual AvoidMasks literal mask proofs: 272 true, 272 false. All group source transformations reversed byte-for-byte in static preflight. Source tree 55e91dcce3972e26e319027aec930b0daa5d2c40. Actual Lean acceptance pending.

Exact partial cache save 08:19:38.0828359 UTC c7-ten-Linux-cb229f0e002d7acb4aa09de857442e0995a86f93-partial-1 (15,236,027 bytes). Require exact restore, revalidate every 44 previously completed target with Lake in one bounded gate, then repaired avoid pilot and original remaining stages/audit/assembly. No bypass of Lake validation, no increased job ceiling, unchanged terminal/DAG/final pipeline and exact seven-native target. The same-commit resume remains. Cache availability not guaranteed; fail closed on absence. Raw error/cache excerpts evidence/run-46-ten-failure.log. Run45 complete endpoint still 14 native assumptions; do not count locally accepted replacements as endpoint removals yet. Separate factor cross candidate 8d1f970de93146b0edb82a2c8c578d53371d6356 is detached/uncompiled, not merged here. No native falsIF.ai/Governor receipt, new spending, main/upstream, registry or paper changes. Next verify new run starts, inspect restored cache and repaired pilot, then focused exchange and unconditional endpoint audit. No novelty claim.

```json
{
  "checks": 544,
  "true": 272,
  "false": 272,
  "priorTargets": [
    "FalsifaiC7.TenSideChunks",
    "FalsifaiC7.TenSideKernel.BasicData",
    "FalsifaiC7.TenSideKernel.DropOKPartGroup0",
    "FalsifaiC7.TenSideKernel.DropOKPartGroup2",
    "FalsifaiC7.TenSideKernel.FreshOKPartGroup0",
    "FalsifaiC7.TenSideKernel.FreshOKPartGroup4",
    "FalsifaiC7.TenSideKernel.AddedOKPartGroup0",
    "FalsifaiC7.TenSideKernel.AddedOKPartGroup4",
    "FalsifaiC7.TenSideKernel.DropOKPartGroup1",
    "FalsifaiC7.TenSideKernel.FreshOKPartGroup1",
    "FalsifaiC7.TenSideKernel.FreshOKPartGroup2",
    "FalsifaiC7.TenSideKernel.FreshOKPartGroup3",
    "FalsifaiC7.TenSideKernel.AddedOKPartGroup1",
    "FalsifaiC7.TenSideKernel.AddedOKPartGroup2",
    "FalsifaiC7.TenSideKernel.AddedOKPartGroup3",
    "FalsifaiC7.TenSideFiniteBasic",
    "FalsifaiC7.TenSideKernel.FibreDef",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup0",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup7",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup1",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup2",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup3",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup4",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup5",
    "FalsifaiC7.TenSideKernel.FibreFilterGroup6",
    "FalsifaiC7.TenSideFibreData",
    "FalsifaiC7.TenSideKernel.FibreChunk0",
    "FalsifaiC7.TenSideKernel.FibreChunk16",
    "FalsifaiC7.TenSideKernel.FibreChunk1",
    "FalsifaiC7.TenSideKernel.FibreChunk2",
    "FalsifaiC7.TenSideKernel.FibreChunk3",
    "FalsifaiC7.TenSideKernel.FibreChunk4",
    "FalsifaiC7.TenSideKernel.FibreChunk5",
    "FalsifaiC7.TenSideKernel.FibreChunk6",
    "FalsifaiC7.TenSideKernel.FibreChunk7",
    "FalsifaiC7.TenSideKernel.FibreChunk8",
    "FalsifaiC7.TenSideKernel.FibreChunk9",
    "FalsifaiC7.TenSideKernel.FibreChunk10",
    "FalsifaiC7.TenSideKernel.FibreChunk11",
    "FalsifaiC7.TenSideKernel.FibreChunk12",
    "FalsifaiC7.TenSideKernel.FibreChunk13",
    "FalsifaiC7.TenSideKernel.FibreChunk14",
    "FalsifaiC7.TenSideKernel.FibreChunk15",
    "FalsifaiC7.TenSideFinite"
  ]
}
```
