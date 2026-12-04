# Parity-neighborhood development

The C7 mathematical certificate remains frozen. The originally separate parity modules are incorporated into the side-code development branch.

The four mask states record no reachable parity, even only, odd only, and both. Parity.lean develops the graph-neighborhood product identity and disjoint-fiber count convolution. FactorMasks.lean develops the concrete signed-permutation map, transformed factor realization, and all 21 physical mask histograms. The generator produces Lean arithmetic checks of Q for k=3 through 9.

Status: the separate GitHub Actions run 47260820636 completed successfully, compiling the generic geometric lemmas, transformed factors, and seven Q arithmetic checks. The integrated build and added transformed side-code obligations still require verification. External checks recomputed the physical histograms using two independent neighborhood methods, checked the inverse coordinate map on all 16807 words, and tested mask composition on 5461 sequences. These checks do not constitute formal verification. The exact Q arithmetic still needs a theorem tying the row recurrence to the full physical union and the ordinary gadget's neutral family. The ten-dimensional exchange and final unconditional bound remain open. Native evaluation dependencies remain explicit.

See verification/parity-stage1.json. Integrated build workflow: .github/workflows/c7-formalization.yml.
