# Formal verification of the 700-coordinate C7 lower bounds

## Latest result: X002 — December 7, 2026

The improved unconditional strict lower bound `Theta(C7) > 3.258840746644975107662540776574` has passed Lean 4.32.2 with exactly the three standard axioms. See [the X002 formal proof record and reproduction instructions](updates/2026-12-07/FORMAL_VERIFICATION.md), including the actual successful 4,409-job build. The separate [fresh-checkout Lean replay](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47983962071) also passed 4,409 build jobs and both final axiom audits without prior project proof caches.

The remainder of this document records the earlier December 3 construction, preserved for historical reproducibility. Its proof and endpoint are not replaced or conflated with X002.

---

## Formal verification of the original 700-coordinate C7 lower bound

**Zach Sparks — falsIF.ai** — December 7, 2026.

## Kernel-only update: December 7

The original unconditional theorem `FalsifaiC7.GeneratedDAG.c7LowerBound` establishes

`Theta(C7) > 3.258840743626256307481363428131`.

The [pinned proof development](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/b2ae7f442118525b77c1ab676b580012e70fb5d8) completed all six jobs in [integration run 47863228771](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47863228771). Its final job 146849058270 built 5,072 targets and printed the transitive axioms twice: exactly `propext`, `Classical.choice`, and `Quot.sound`. The kernel-final audit reports an empty native-assumption list. The [actual final compiler excerpt](verification/run-55-kernel-final.log) records these results. The [pinned workflow](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/b2ae7f442118525b77c1ab676b580012e70fb5d8/.github/workflows/c7-integration.yml) contains the complete staged generation, cache, and build commands, including the proof-only scalar overlay of the pinned ShannonBounds dependency. The [generator](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/b2ae7f442118525b77c1ab676b580012e70fb5d8/formalization/generate_physical_dag.py) produces the original endpoint. Use the pinned workflow rather than the historical commands below for the new proof.

This is an author-supplied successful Lean kernel proof with the three standard axioms; no independent human review or third-party acceptance is claimed. It does not certify the newer [X002 certificate](updates/2026-12-07/README.md) or establish the exact Shannon capacity.

## Historical December 5 verification record

**Zach Sparks — falsIF.ai**  
Construction released December 3, 2026; end-to-end Lean verification completed December 5, 2026.

## Result

The complete construction gives the strict lower bound

`Theta(C7) > 3.258840743626256307481363428131`.

This is an improved lower bound, not a determination of the exact Shannon capacity or a proof of optimality. The frozen mathematical certificate is unchanged from [the December 3 release](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/187d18f0f047fe2754eeff5b6842055c23cacf2f). The original recursive construction, alignment, ten-coordinate exchanges, and inherited data are credited in [ATTRIBUTION.md](ATTRIBUTION.md).

## Formal verification

The immutable [verified Lean source](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/d14e29922f5be45fedf54bc7a8b03427dbcdaa0a) was built successfully in [integration run 23](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47591433246), including geometry, physical parity, ten-coordinate assembly, all 43 terminal batches, recursive physical realization and the final theorem (3,292 build jobs in the final build). The endpoint is generated in `formalization/FalsifaiC7/GeneratedDAG/Final.lean`:

```lean
theorem c7LowerBound : (3.258840743626256307481363428131 : ℝ) <
    shannonCapacity (cycleGraph 7) :=
  GeneratedTerminal.capacityFromPhysical actualRealisation actualWeights
```

The statement has no residual physical realization or certificate validity hypotheses. The checked construction comprises 264 canonical physical gadgets, 49 representations, 87 concrete tokens, 496 positive physical separation witnesses and 22,001 terminal rectangles, with complete coverage of 242,011,000 unordered terminal pairs. All seven physical side counts and the exact mass and strict root bracket are checked. The endpoint uses the pinned BPZ definition of Shannon capacity of the strong graph powers.

**Trust boundary:** the [actual final compiler axiom report](verification/run-23-final-axioms.log) lists `propext`, `Classical.choice`, `Quot.sound` and 143 `native_decide`-generated assumptions; there is no `sorryAx` dependency. The earlier complete build (run 22) had 152 native assumptions. This is a successful end-to-end Lean development relying on native computation for finite checks, not kernel-only certification. The build and audit are author-supplied evidence, not independent human review or third-party registry acceptance.

## Reproduction

Check out the immutable proof commit rather than the default branch, which hosts the original standalone certificate:

```sh
git clone https://github.com/zpsparks2026/falsifai-c7-shannon-capacity.git
cd falsifai-c7-shannon-capacity
git checkout d14e29922f5be45fedf54bc7a8b03427dbcdaa0a
node verify.js
cd formalization
lake update
lake exe cache get
python3 generate_sidebooks.py
python3 generate_physical_parity.py
python3 generate_recursive.py
python3 generate_physical_dag.py
lake build FalsifaiC7.GeneratedDAG.Final
```

Use Lean 4.32.2 (the pinned lean-toolchain) and the pinned ShannonBounds revision aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65. The [CI workflow](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/d14e29922f5be45fedf54bc7a8b03427dbcdaa0a/.github/workflows/c7-integration.yml) gives staged commands and checkpoint details. Generated Lean sources are deterministic, reconstructed from the public inputs. The successful Actions run is the recorded compiler evidence; a separate clean-room third-party rebuild is not claimed.

## Exact arithmetic

```python
M = 139378634277204277535049370701991748901116919913215448049392524210263748133336777762798337603789785471416863666113792883695494527869663795488114774065833470610571681687297779984076173855333132924808218813401171987852273877509461747948237758270688213117533297991579716601634473827674148235416661201531952677962373180634886269469455473645030682122639219240887361
M_LVfa = 139378525928406168004784395332304259694438466392961256063273883576658394231055098315297790435505471832192329614085277745467826589081816247669845670125913734503590240006707516721749614285423336433246532074595820776330470751344530644688480938630141062323446353003200241929602920312300523032955833438800970207390919420695449540530748023764927638346662270944410689
q = 3258840743626256307481363428131
assert M > M_LVfa
assert q**700 < M*10**21000 < (q+1)**700
```

The upper endpoint here encloses the construction's root rate, not the unknown Shannon capacity.

## Research and provenance

Research conducted using falsIF.ai, powered by GPT-6.2, with substantive mathematical optimization assistance from Claude Opus 5.5 as recorded in the original attribution. The Lean development and CI recovery were assisted by GPT-6.2. Selected finite checks used the native falsIF.ai runtime; the exact standalone replay and the Lean CI are separate evidence routes. At the time of the December 5 build, no signed isolated admission, independent refereeing or kernel-only certification was claimed. The December 7 update above supersedes only the kernel status of the original theorem. All upstream licenses and notices remain intact.
