# Conditional physical fragmentation: an improved C7 lower bound

**Zach Sparks — falsIF.ai**  
December 7, 2026

For the seven-cycle in the strong-product convention, an independent set in the 700th power has the exact cardinality

```
139378724653369014033750657123420899399523525521271553197842663295899442319343601848368244063934921692332730272737566308452268689847974020923185447361642258275915341792922859564362645147500435020288550178353436904042913734564101472212905597121886517701200819132959165633937585482054983194240086570664957722993313031167181107929981098140215852936231859734761537
```

Hence `Theta(C7) > 3.258840746644975107662540776574` by the strict integer enclosure. The preceding LaV witness has the same dimension, and the new exact cardinality strictly exceeds its published cardinality. This is a lower bound, not an upper bound or an optimality result.

## Construction

The BPZ base gadgets and S2a/S3b/K4a composition, Tandon heterogeneous recursion, Inan's exchanged 10-dimensional side code, LVfa's outer representation and LaV's improvements are inherited. The new work replaces fixed side rectangles by a variable-row family in side books of lengths 3–9, splitting a control coordinate and optimizing a target coordinate while preserving separation.

For a row with factors F_j, choose control p and target t. For candidate target T, discard from F_p every point in the closed neighborhood of an external row's p-factor when that row is not separated in any other coordinate and its t-factor is not separated from T. Assign each retained control point to one admissible target and group by target. The resulting fragments are disjoint independent rectangles: fragments of a single old row separate at p, and external rows separate at p, t or an unchanged slot. A neutral split preserves both cardinality and the parity counts. The general heterogeneous composition formula uses the exact new side counts; the outer block lengths and terminal geometry are unchanged.

Candidate validation rechecks each physical factor, every distinct side-row pair, the full weighted recursion, outer coverage and the strict integer bracket. No optimization engine is needed to verify the published witness. The finite search accepted 215 strict improvements (211 existing-library conditional choices, 4 physical-domain conditional choices); this search is bounded, not a global exhaustion.

## Reproduce

From the repository root, with Node.js 20 or later:

```sh
node updates/2026-12-07/verify.js
```

The wrapper validates six pinned upstream inputs, the candidate SHA-256, the original foundation and unchanged ten-coordinate side code, all variable side books and the unchanged outer recurrence. It asserts the same pair counts and exact root as the recorded run. The [foundation report](foundation.json), [side report](side.json), and [outer report](outer.json) are the original standalone replay outputs, not independent human certification. The certificate SHA-256 is `e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1`.

## Evidence boundary and attribution

The underlying native falsIF.ai execution produced dual supporting observations, a neutral-split control and six dual-rejected negative controls. The separately implemented Node geometry/outer replay passed in the same workflow; it relies on the published composition lemmas. The original archive was preserved byte-for-byte privately and audited for SHA-256 and CRC. This public supplement contains only mathematical data, checkers and sanitized mathematical outputs. It does not include internal logs, the private optimizer, the native database or application source. The complete X002 lower-bound theorem has subsequently passed Lean 4.32.2 with only the three standard axioms (4,409 build jobs); see [formal verification](FORMAL_VERIFICATION.md). The separate [fresh-checkout Lean proof replay](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47983962071) passed all 4,409 build jobs and both transitive axiom audits without prior project proof caches. No signed isolated admission, external priority adjudication, or independent human review is claimed.

Research directed by Zach Sparks (falsIF.ai), powered by GPT-6.2; the original construction includes substantive Claude Opus 5.5 optimization assistance as recorded in the original attribution. See [upstream attribution and file-specific terms](../../ATTRIBUTION.md) and [license](../../LICENSE.md). LaV's mathematical witness is specifically credited; its verifier and prose are not redistributed.
