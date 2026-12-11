# Migration and release checklist

- Original snapshot: `a61886fc95077e9b9347d11a60137ee7dfdd3755` in mandolin/mandolin-maths-base.
- Exact imported commit: `12aaf128e83eef0a92dce2ebc41b719478c0ea8e` (14 byte-identical files).
- Target: Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- The manifest is derived from the pinned Mathlib manifest, with the root Mathlib dependency added. The pinned manifest was used successfully by Lake in run #4; the CI script checks that it remains unchanged.
- Added module headers, public imports, and exposed public sections per the Lean porting guide. Promoted 25 private definitions/structures to make their bodies accessible where required. The mathematical statements and formula remain unchanged. The Lean 4.35 norm-conversion tactic repair in IntegerLift.lean was required by the port.
- Challenge specifies the concrete map, not an existential replacement. Its arithmetic-only interface is duplicated in Solution and linked to the original proof by checked coordinate equalities and a parameter round-trip lemma.
- Static scans found no sorry/admit, custom axiom declarations, native_decide or Lean.ofReduceBool tokens in the migrated proof files. This is not a transitive kernel audit.

## Release gates

- [x] Exact original source snapshot copied and checked.
- [x] Module-system port and registry entry points prepared.
- [x] Fresh Lean 4.35.0 build and examples pass at `96b81e5`.
- [x] Selected theorem axiom dependencies checked (only `propext`, `Classical.choice`, `Quot.sound`).
- [x] Comparator and three kernels pass at `96b81e5`: Lean, con-ron (8,414 declarations), nanoda.
- [x] Owner confirms source-code license: Apache-2.0 on 2026-12-11.
- [x] Add complete root LICENSE and set project.license to matching accepted SPDX identifier.
- [x] Record the original contributor/automation account from the author's published provenance and journal disclosure, including incomplete manual review.
- [x] Verify the licensing/documentation snapshot `8494fab` (run #5, all three kernels pass).
- [x] Add mathematical context and references, including Vaserstein Example 11 and Grechuk arXiv:2404.08518v12, Section 8.11.
- [ ] Run Palomar's complete reusable workflow in full mode on the final snapshot (not just repository CI).
- [ ] Responsible submitter confirms the authorization relationship and authenticates with GitHub.
- [ ] Submit the fixed commit, inspect the mechanical and editorial review, and obtain the separate registration decision.
- [ ] Link the accepted record in Hexagon.

The standalone Lean repository is Apache-2.0 licensed by the maintainer's
approval. The paper and website licenses are not changed. Verification evidence:
https://github.com/mandolin/mandolin-maths-four-cubes-lean/actions/runs/48774969846
(2026-12-11, commit `96b81e5d741f3f2b9667d514936a843f6d05b86a`). This is
repository CI evidence, not a Palomar registration. The repeat check at
`8494fab` also passed: https://github.com/mandolin/mandolin-maths-four-cubes-lean/actions/runs/48778144594. Do not submit this draft
metadata as an accepted registration. The lower-bound results in the papers
are not part of these two selected formal claims.

Policy: https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md
Template: https://github.com/PalomarRegistry/PalomarTemplate
Module porting guide: https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/
