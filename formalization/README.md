# C7 Lean formalization — development branch

Frozen certificate: 187d18f0f047fe2754eeff5b6842055c23cacf2f. No search or optimization.

BPZ foundation: Buys, Polak and Zuiddam, https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65 (Apache-2.0). Lean and Mathlib 4.32.2. The public certificate retains all source attribution. New standalone code is MIT and adapted mathematical data CC BY 4.0 subject to upstream notices.

## Verified stage 1

GitHub Actions run 47203739398, commit 496b5fcfc8a8e7855e17cd59fdeffc0687ada413: standalone replay passed, and the initial three Lean modules compiled successfully (2051 build jobs). The root arithmetic and conditional capacity bridge use only standard Lean axioms. The factor realisation retains native_decide dependencies. See verification/stage1.json for observed results. These are not an unconditional proof of the 700-coordinate capacity bound.

## Stage 2 — soundness modules compiled; large side-book runtime bottleneck

- MixedProduct: the actual heterogeneous fibre table, a generic product rectangle separation/independence proof, a 22-edge left separation contract, exact count theorem, and cross-realisation interface. Actual physical realisations of this contract are still to be proved.
- WordCheck: a sound Boolean pair checker producing a BPZ Code, including a proof of nodup without quadratic deduplication.
- generate_sidebooks.py: derive the seven edited side-code lists verbatim from the public certificate, produce seven Lean Code and cardinality/independence obligations. These do not yet prove the transformed physical parity-avoidance counts Q.
- Open: the unchanged ten-coordinate exchanges, parity soundness, concrete recursive compatible-frame realizations, terminal DAG/weight/code instantiation, final unconditional theorem, kernel-only axiom audit.

Run 47207908976: the standalone replay passed and the existing endpoint, terminal bridge and factor modules built; the new WordCheck and MixedProduct modules failed at Boolean lemma API references (`Bool.and_eq_true.mp`, `Bool.or_eq_true.mp`). Their hypotheses and conclusions are unchanged in the repair, which uses the Boolean rewrite lemmas through `simp only`. The repaired modules now build first, so future compiler errors are detected before the expensive factor checks. The seven generated side-book obligations were skipped in the failed run. See verification/stage2.json for the observed failure. A new successful compiler run is required.

Run 47225316743: standalone replay passed; MixedProduct compiled successfully. WordCheck failed in the induction proof at line 46 because `rcases ... with rfl` changed the list membership context. Subsequent build steps were skipped. The repair uses separately named head equalities and tail-membership hypotheses and rewrites the goal only. No theorem statement or hypothesis is changed. The failed elaboration introduced `sorryAx` in the diagnostic axiom report; no successful formal proof is claimed for WordCheck. See verification/stage3.json. A new successful compiler run is required.

Run 47234156640: both soundness modules, endpoint, factors and terminal bridge built. WordCheck's pairCheck_sound and codeOfRows have only propext and Quot.sound dependencies. Side3 through Side7 built, including physicalSize and physicalIndependence. Side8 and Side9 did not complete before the 90-minute job limit. The standalone exact certificate replay passed. The new FastCheck module computes column conflict masks and intersects them for each row, using Nat.testBit semantics to prove that acceptance gives a BPZ Code and distinct row indices. No pair is dropped: every unseparated index must equal its own row index. All masks are computed inside Lean from the input rows, not supplied by a generator. The proof source and concrete fast checks await successful compilation. External abstract-algorithm checks agreed on 4096 small cases and rejected 4088 duplicate-row cases; this is not Lean execution evidence. See verification/stage4.json for the completed run and limitations.

Run 47248856669: the full standalone replay passed, and WordCheck and MixedProduct compiled. FastCheck failed at three proof-elaboration sites: the zero-bit Boolean simplification, an unavailable equality-conversion identifier, and ambiguous Fin index types. Side8 and Side9 were not executed. The repair splits on the Boolean value in the zero-bit case, uses the pinned Lean v4.32.2 lemma Nat.beq_eq_true_eq, and explicitly transports Fin m equality to equality of the original indices. No checker computation, theorem statement, proof hypothesis or certificate is changed. See verification/stage5.json. The repaired source still needs a successful compiler run.

Run 47258398384: the full standalone replay, FastCheck and its soundness lemmas, WordCheck, MixedProduct, Endpoint, TerminalBridge and Factors all passed. The generated Side9 module was cancelled after the 90-minute job limit (approximately 77 minutes spent inside Side9); no mathematical rejection was recorded. Its monolithic compilation does not localize the slow operation. The repair uses an opaque chunked array and an explicit vector length proved by native_decide, splitting data, separation, and cardinality into separately logged modules. The already compiled FastCheck implementation and its soundness proof are unchanged. Stage-specific time limits bound the retry; the job limit is increased to 150 minutes to permit the isolated stages and remaining codebooks. This is a performance hypothesis, not an observed speedup.

Separate parity run 47260820636 passed on commit ef372c73494390b85927ea0ab02a4eb33766e1be: geometric parity product lemmas (standard Lean axioms only), transformed physical factors and histogram checks, and Q arithmetic for all seven side books. Concrete checks retain native_decide dependencies. The parity branch remains separate; the full row/union geometry, ordinary neutral-family identity, ten-dimensional exchange proof and final recursive integration remain open. See verification/stage6.json.

Run 47339139215: standalone replay and prior formal modules passed. Side9Data built in 11 seconds; Side9Separation timed out after 40 minutes. No mathematical rejection was observed. Side8 and later stages were skipped. Stage 8 uses a new BatchCheck proof: each interval of at most 512 rows checks actual label inclusion and full-book conflict masks. Candidate label masks are untrusted hints; omission of an actual label bit fails coverage, and extra bits can only cause rejection. The theorem joins adjacent half-open intervals to cover [0,m) and derives pairwise separation, nodup and BPZ Code. Side8 has 9 batches; Side9 has 28. All 110,168,669 side-rectangle pair obligations remain intact. Successful groups save compiled checkpoints keyed to the exact source commit, allowing same-commit retries to reuse Lake build results. The external abstract algorithm agreed with exhaustive checks in 4096 cases, rejected 4088 missing-label cases and 4088 duplicate cases, and found no false acceptance in 24528 extra-bit tests. These are not Lean execution evidence. New compiler and concrete batch results are pending. See verification/stage7.json.

Run 47392030683: exact standalone replay passed; BatchCheck failed at line 95 in checkRange_sound because rewriting the Fin index in a dependent vector lookup did not produce a well-typed motive. The other reported soundness lemmas elaborated, but the module as a whole failed; the failed theorem's diagnostic axiom report includes sorryAx. All concrete batches were skipped. This repair factors the per-index expression into checkAt and transports equality using congrArg, with no change to the computational test or coverage proposition. The already verified parity modules are integrated from the exact public parity commit ef372c73494390b85927ea0ab02a4eb33766e1be; the generated side books now also state independence and cardinality for the transformed physical code. The workflow checks every existing module, both arithmetic families and all side books in one run, rejects sorryAx in the final build audit, and retains commit-keyed checkpoints. Its overall limit is 240 minutes. New compilation and performance evidence are pending. See verification/stage8.json.

Run 47395914524 completed successfully on d3beb7c3422d6d034d157d7f93ea8a9ef0b9e167. All batches, all seven side-code independence and cardinality theorems (including transformed sets), all Q arithmetic, and the final integrated audit passed. See verification/stage9.json. The generic batch soundness and coverage theorems use standard Lean axioms; concrete finite checks still carry native_decide dependencies.

The integration branch now develops the actual heterogeneous left realization, own-side partition, fixed-set frame equality, exact mixed counts, and ordinary parity product identities. New proofs require compiler verification. The frozen published certificate is unchanged.

The CI run is a development check, not a final proof gate. A successful run does not discharge the open obligations. No use of sorry or new postulated axioms is intended; finite native evaluation remains explicitly tracked.

## Reproduce

Run from the repository root:
```sh
node verify.js
cd formalization
lake update
lake exe cache get
lake build FalsifaiC7.Endpoint FalsifaiC7.Factors FalsifaiC7.TerminalBridge FalsifaiC7.MixedProduct FalsifaiC7.WordCheck FalsifaiC7.FastCheck FalsifaiC7.BatchCheck
python3 generate_sidebooks.py
python3 generate_parity.py
lake build FalsifaiC7 FalsifaiC7.GeneratedSides FalsifaiC7.GeneratedParity
```

This branch uses only public mathematical data, not the private falsIF.ai platform or internal history.
