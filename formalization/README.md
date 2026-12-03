# C7 Lean formalization — development branch

Frozen mathematical certificate: 187d18f0f047fe2754eeff5b6842055c23cacf2f. No optimization is performed here.

Foundation: Buys, Polak and Zuiddam, [Lean-verified lower bounds for the Shannon capacity of odd cycles](https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65), Apache-2.0. Lean and Mathlib 4.32.2 are pinned. New mathematical proof code is MIT; data and inherited material retain the original notices in the public certificate.

**Status: source draft, not yet compiled. No new formal theorem is claimed.** This branch is intentionally separate from the published certificate on main.

| Module | Obligation | Status |
|---|---|---|
| Endpoint | Exact integer comparison and bracket; conditional strict capacity implication | Lean source written; compile pending |
| Factors | All 21 public physical factor lists, cardinality, separation and BPZ Realisation | Lean source written; native_decide trust boundary; compile pending |
| TerminalBridge | Ten-block count to capacity, via BPZ le_indepNum_multiCode | Conditional Lean source written; compile pending |
| SideBooks | Seven edited rectangle books and efficient separation soundness | Open |
| Parity | Formal parity-neighborhood count formula and unchanged 10D exchanges | Open |
| MixedPorts | Tandon heterogeneous product construction, compatible physical realizations | Open |
| Terminal | Concrete 264-node DAG, token relation, 22,001-word code, exact weight sum | Open |
| Final | Unconditional bound, axiom audit and independent registration | Open |

The source data were retrieved from the pinned public certificate and checked for range, uniqueness and independence (429,558 unordered pairs) outside Lean. The positive factor separation matrix was generated from exact closed neighborhoods. Lean is intended to check those claims independently. The endpoint's stronger 31-place rational was verified by exact external integer arithmetic. No external Boolean result is asserted as a Lean axiom.

The first compiler-assisted pass uses the upstream BaseC7Data theorem and native_decide for large finite checks. These depend on native evaluation and are not a Palomar-grade kernel-only proof. The later pass must replace the reachable native axioms with kernel-checked proof/reflection, not merely remove the tactic text. The Endpoint uses decide for integer computations as a first kernel-only attempt. Inspect print axioms and build output before claiming success.

## Reproduce from the repository root
```sh
cd formalization
lake update
lake exe cache get
lake build FalsifaiC7.Endpoint FalsifaiC7.Factors FalsifaiC7.TerminalBridge
```

No website source, access credentials, internal logs, search algorithms or native falsIF.ai pipeline implementation is included. The separate architecture project may use the eventual theorem, toolchain/commit pins, axiom report and build evidence as its integration contract.
