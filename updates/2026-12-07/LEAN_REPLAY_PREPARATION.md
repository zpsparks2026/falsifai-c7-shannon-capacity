# Historical staging notes — superseded by successful replay

The final unconditional theorem and the fresh-checkout reproduction both succeeded. See [the current formal verification record](FORMAL_VERIFICATION.md) and [actual evidence](verification/final-kernel-result.json). The following original staging notes are preserved as historical planning, not current status.

# X002 kernel reproduction staging

This branch starts from public main at 1445683bc145445cfd1bcb7753782479565e2a9e. It preserves the current mathematical certificate, historical proof, attribution, and existing publication claims. Nothing here asserts that X002's final unconditional Lean theorem has passed.

The exact mathematical target is the strict lower bound 3.258840746644975107662540776574. Frozen certificate SHA-256: e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1.

Prerequisites already accepted at their stated scope: all 88 factor independence obligations, factor separation relations, 88 parity histograms, all seven side codes, all arithmetic shards and exact code/weight bindings. The final integration run [47976072780](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/actions/runs/47976072780), exact source f0fdcc5380c365a5a0fe04267d1c9cfbaa9cf380, was still compiling at preparation. Do not promote a conditional result.

After verifying actual final compiler output and the two exact unconditional theorem axiom reports (only propext, Classical.choice, Quot.sound), preserve the actual final job ID, source commit, compiler log and artifact digest. If the run fails, repair only the failing obligations and use the eventual accepted source, not the failed source.

The standalone driver [reproduce-lean.sh](reproduce-lean.sh) creates a fresh detached checkout of an explicit immutable source commit. It checks the exact certificate hash and Lean/Upstream pins, regenerates the proof in the audited order, builds the actual release gate and rejects missing or nonstandard transitive axioms. It needs Git, Python 3, Node, elan-managed Lean and Lake, and internet access for public dependencies. It does not restore the project's prior proof caches. The public mathlib dependency cache is permitted, as in normal Lean builds. It retains the checkout and logs for inspection. The script itself has not yet run.

The staged workflow .github/workflows/c7-x002-clean-lean-replay.yml is dormant until an exact success marker is committed at updates/2026-12-07/lean-replay-source.json (or a manual dispatch, which still requires that marker and actual successful final-run metadata). Marker fields: candidate_sha256, source_commit, run_id, job_id. It checks the actual successful source run, then executes the fresh proof rebuild. Do not create this marker before the final proof succeeds; no duplicate final compilation.

After successful author-side final proof and fresh replay, promote reviewed replay files, exact evidence and revised formal status using a non-destructive main-based commit. Keep the original lower-bound theorem and attribution intact. Do not remove the catalogue asterisk solely on author-side replay; qualifying external review is separate. Existing catalogue proposal branch catalogue/c7-x002-20261207 requires a current upstream/PR conflict check. Previous upstream PR creation returned HTTP 403; owner action may still be required. No leaderboard acceptance is asserted.

Prepared during ongoing final verification; no additional proof run launched from this branch, and no main or catalogue changes made.
