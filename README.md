# An improved 700-coordinate construction for the Shannon capacity of C7

**Zach Sparks — falsIF.ai**  
December 3, 2026

We give a computational lower bound for the Shannon capacity of the seven-cycle:

`Theta(C7) > 3.258840743626256307481363428131`.

The construction refines LVfa's November 28, 2026 certificate, retains its 22,001 terminal rectangles in 700 coordinates, and expands the physical factor library to 21 factors. The exact cardinality is larger than LVfa's at the same dimension. This is an improved lower bound, not a determination of the exact capacity.

## Formal verification update — December 5, 2026

The complete unconditional lower-bound theorem has passed Lean 4, with 143 disclosed native computation assumptions and no `sorryAx` dependency. See the [formal verification statement, pinned source, audit, and reproduction instructions](FORMAL_VERIFICATION.md). Kernel-only and independent third-party certification remain pending.

## Reproduce the mathematics

With Node.js 20 or later, run from the repository root:

```sh
node verify.js
```

The six required, hash-pinned public input files are included in `upstream/data/`, with their original attribution and license notices. No network access, account credentials, third-party packages, proprietary software, or optimization run is required. The verifier checks the base and unchanged ten-dimensional side code, the modified physical factors and side-code lists, the recursive terminal cardinality and separation, and the strict 30-decimal enclosure.

The individual mathematical functions have passed replay on the pinned inputs, including rejection of three incorrect claims. A clean-checkout execution of the assembled Node command is a separate release check; the recorded replay does not claim that it has already been performed.

See [CONSTRUCTION.md](CONSTRUCTION.md) for the mathematical argument and exact integer, [PROGRESSION.md](PROGRESSION.md) for selected earlier endpoints, and [verification/replay.json](verification/replay.json) for the mathematical replay record.

## Verification boundary

The finite replay checks 429,558 physical-factor pairs, covers 110,168,669 side-rectangle pairs and 242,011,000 terminal-rectangle pairs, and verifies the exact cardinality and root enclosure. The capacity interpretation relies on the cited recursive product lemmas and their application in LVfa's construction.

Research conducted using falsIF.ai, powered by GPT-6.2, with substantive assistance from Claude Opus 5.5. Selected finite geometry and arithmetic checks were performed using the native falsIF.ai runtime; the complete mathematical certificate was replayed separately by exact standalone programs. No signed native admission of the expanded certificate or independent human refereeing is claimed. End-to-end Lean verification was subsequently completed on December 5, 2026, with disclosed native computation assumptions; see [FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md).

## Attribution and rights

This contribution builds on earlier research. See [ATTRIBUTION.md](ATTRIBUTION.md) and [LICENSE.md](LICENSE.md), including the original license texts and notices in `upstream/`. No website code, private research logs, optimization engines, or private repository history form part of this supplement.

The author has authorized release of this mathematical supplement under the file-specific terms in LICENSE.md. Independent human review and kernel-only certification remain outstanding.
