# Formal verification of the improved X002 C7 lower bound

**Zach Sparks — falsIF.ai**  
December 7, 2026.

## Result

The exact X002 construction establishes the unconditional strict lower bound

`Theta(C7) > 3.258840746644975107662540776574`.

The accepted proof is [FalsifaiC7.X002.certifiedLowerBound](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/f0fdcc5380c365a5a0fe04267d1c9cfbaa9cf380/formalization/FalsifaiC7/X002/ReleaseGate.lean), at immutable source commit `f0fdcc5380c365a5a0fe04267d1c9cfbaa9cf380`.

```lean
theorem certifiedLowerBound :
    (3.258840746644975107662540776574 : ℝ) <
      shannonCapacity (cycleGraph 7) :=
  FalsifaiC7.X002.GeneratedDAG.c7LowerBound
```

The [actual final integration run](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47976072780), job 147173629294, completed 4,409 build jobs using Lean 4.32.2. The two final theorem reports contain exactly the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Neither `native_decide`-generated assumptions nor `sorryAx` occur in their transitive axiom lists. See [actual compiler output](verification/final-kernel-compiler-excerpt.log) and [machine-readable evidence](verification/final-kernel-result.json).

## Exact construction and proof scope

The [frozen witness](certificate.json) has SHA-256 `e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1`. The proof verifies all 88 five-dimensional factors, the physical cross-separation relations and parity histograms, the seven variable side codes, the corresponding physical cardinalities and parity sums, the recursive physical realization, all 22,001 terminal rectangles, and the exact cardinality and strict root bound. The terminal proof is about the actual seven-cycle, with no remaining conditional physical-realization premise.

The original December 3 theorem is a separate, weaker result; its original source and evidence remain in [the historical formal verification record](../../FORMAL_VERIFICATION.md).

## Reproduction

```sh
bash updates/2026-12-07/reproduce-lean.sh f0fdcc5380c365a5a0fe04267d1c9cfbaa9cf380
```

The driver checks out the immutable proof source, verifies the certificate hash, regenerates the proof, uses Lean 4.32.2 and the ShannonBounds revision `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`, then checks both final theorem axiom reports. The build needs the public dependencies and their normal mathlib cache; it does not restore earlier project proof caches.

The upstream local proof-only overlay preserves all three scalar theorem statements and replaces their native computations with kernel checks. The exact reviewed changes are in [prepare_scalar_kernel_overlay.py](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/f0fdcc5380c365a5a0fe04267d1c9cfbaa9cf380/formalization/evidence/prepare_scalar_kernel_overlay.py). An additional local overlay transports unchanged historical factor checks to the indexed scan method after matching their original point lists and masks. Neither overlay modifies an upstream repository remotely or changes the mathematical certificate.

The [fresh-checkout replay](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47983962071), job 147199727316, completed successfully at 22:52 CST on December 7, 2026 (04:52 UTC December 8). It rebuilt all 4,409 jobs without prior project proof caches, and both final theorems again reported exactly the three standard axioms. Normal public mathlib dependency caches were permitted. See [actual replay compiler output](verification/fresh-replay-compiler-excerpt.log) and [result and artifact record](verification/final-kernel-result.json). The original integration and fresh rebuild are both author-side machine verification, not independent registry approval.

## Attribution and verification boundary

This is a formally verified lower bound, not the exact Shannon capacity or a proof of optimality. Research conducted through falsIF.ai, powered by GPT-6.2. Claude Opus 5.5 contributed to the broader construction research, as documented in [attribution](../../ATTRIBUTION.md). The upstream mathematical and formalization contributions, original licensing, and all historical notices are retained. Formal verification is author-supplied machine evidence, not independent human refereeing, qualifying second-party registry acceptance, or a signed isolated native-runtime admission. No global priority claim is made.
