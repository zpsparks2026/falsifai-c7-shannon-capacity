# Shannon capacity of C7: 700-coordinate lower bounds

**Zach Sparks — falsIF.ai**  
December 3, 2026; updated December 7, 2026.

## December 7 improved lower bound (X002)

`Theta(C7) > 3.258840746644975107662540776574`.

The new certificate refines the LaV construction ([pinned source](https://github.com/alexanderlvdi/verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/19-shannon-capacity-c7)), exceeding its strict endpoint of 3.258840745092082977342885526311 in the same 700 dimensions. It uses 88 five-dimensional factors, 217 additional side rows relative to the fixed side books, and the unchanged 22,001-terminal-rectangle outer layout. Exact finite checks cover 791,484 factor-point pairs, 111,335,556 side-rectangle pairs and 242,011,000 terminal-rectangle pairs.

[Mathematical supplement and reproduction](updates/2026-12-07/README.md) · [Frozen exact certificate](updates/2026-12-07/certificate.json) · [Attribution](ATTRIBUTION.md)

```sh
node updates/2026-12-07/verify.js
```

This is a formally verified lower bound using the published composition lemmas. The X002 witness passed two native observational validation routes, a separate standalone Node replay and the strict integer root comparison. Its complete unconditional Lean theorem has now passed the kernel with only `propext`, `Classical.choice`, and `Quot.sound` in the transitive axiom report ([4,409-job successful build](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47976072780); [formal verification and exact reproduction](updates/2026-12-07/FORMAL_VERIFICATION.md)). The [fresh-checkout Lean replay](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47983962071) also passed all 4,409 build jobs and both final transitive axiom audits without prior project proof caches. No global priority, independent human refereeing, signed isolated runtime admission or exact capacity claim is made.

## December 7 kernel verification of the December 3 result

The earlier unconditional theorem `Theta(C7) > 3.258840743626256307481363428131` now has a successful 5,072-job Lean build with only `propext`, `Classical.choice`, and `Quot.sound`. No `native_decide` assumption or `sorryAx` is in the transitive axiom report. See [formal verification](FORMAL_VERIFICATION.md), [pinned proof source](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/b2ae7f442118525b77c1ab676b580012e70fb5d8), and [actual compiler output](verification/run-55-kernel-final.log). This proof applies only to the original certificate.

---

## Original December 3 supplement (historical construction)

We give a computational lower bound for the Shannon capacity of the seven-cycle:

`Theta(C7) > 3.258840743626256307481363428131`.

The construction refines LVfa's November 28, 2026 certificate, retains its 22,001 terminal rectangles in 700 coordinates, and expands the physical factor library to 21 factors. The exact cardinality is larger than LVfa's at the same dimension. This is an improved lower bound, not a determination of the exact capacity.

## Formal verification update — December 5, 2026

The complete unconditional lower-bound theorem has passed Lean 4, with 143 disclosed native computation assumptions and no `sorryAx` dependency. See the [formal verification statement, pinned source, audit, and reproduction instructions](FORMAL_VERIFICATION.md). The December 5 build is historical; the December 7 kernel-only update above supersedes its axiom status. Independent third-party certification remains pending.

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

The author has authorized release of this mathematical supplement under the file-specific terms in LICENSE.md. Independent human review remains outstanding. The original construction now has the kernel-only proof described above.
