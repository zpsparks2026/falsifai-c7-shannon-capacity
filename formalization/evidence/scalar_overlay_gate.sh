#!/usr/bin/env bash
# Candidate only. Run after lake update and cache fetch, before any dependent build.
# The pinned upstream remote is never modified. Existing job ceilings apply.
set -euo pipefail
python3 evidence/prepare_scalar_kernel_overlay.py .lake/packages/ShannonBounds --apply
lake build ShannonBounds.BaseC7Data ShannonBounds.CycleC7
bash focused_axioms.sh scalar
