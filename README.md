# Four-cube equation in Lean

Companion to Wang Mite's [Hexagon preprint](https://hexagonmath.org/2612.00824v1) and [English preprint v1.2](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-v1.2-en.pdf).

**Status: independently checked in repository CI; Palomar registration pending.** On 2026-12-11, [workflow run #4](https://github.com/mandolin/mandolin-maths-four-cubes-lean/actions/runs/48774969846) passed the Lean build, axiom audit, Comparator and all three kernels (Lean, con-ron and nanoda) for [commit `96b81e5`](https://github.com/mandolin/mandolin-maths-four-cubes-lean/commit/96b81e5d741f3f2b9667d514936a843f6d05b86a). This is not a Palomar registration or human peer review. The exact original Lean 4.30 project is preserved in [the imported commit](https://github.com/mandolin/mandolin-maths-four-cubes-lean/commit/12aaf128e83eef0a92dce2ebc41b719478c0ea8e).

## Scope

- `FourCubes.Palomar.formula_sound`: the explicit eleven-parameter map always yields a solution of x³+y³+z³+w³=0, for arbitrary integer inputs.
- `FourCubes.Palomar.complete_ordered_solution`: every ordered integer solution is a value of that map or one of its two fixed rotations.
- The inverse proves existence, not an executable inverse algorithm. The fixed-order map-count lower bound and the minimum-parameter lower bound are not verified by these claims.

`Challenge.lean` independently defines the concrete polynomial map and contains only the two intentional theorem placeholders. Its imports are from Mathlib, not this project. `Solution.lean` imports the migrated proofs, not the Challenge. Its independently repeated arithmetic definitions are linked to the original formula by `toCore_formula` and coordinate-preserving parameter/output conversions. The only axioms reported for the two compared theorems and their two original counterparts are `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

The selected Lean version is 4.35.0, with Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Install Elan and run from the repository root:

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

Comparator needs a functioning Linux bubblewrap sandbox and the bundled independent kernels; use a suitable Linux runner or WSL. A local build alone does not create a Palomar record. The migration is subject to the release gates in [MIGRATION.md](MIGRATION.md).

## Provenance and registration

The original source is [the website repository's fixed snapshot](https://github.com/mandolin/mandolin-maths-base/tree/a61886fc95077e9b9347d11a60137ee7dfdd3755/formalization/four-cubes). The original proof development is retained, with module visibility adaptations and a Lean 4.35 norm-conversion compatibility repair. The statement-facing types are separated from the original proof types and connected by checked equalities. See `source-lock.json`.

After confirmation of the original contributor/workflow metadata and verification of the final pinned snapshot, submit it for mechanical and editorial review at [Palomar](https://submit.palomar-registry.org/), then link the accepted record to [Hexagon Formalizations](https://hexagonmath.org/2612.00824v1#formalizations).

## License

The standalone Lean project is licensed under the [Apache License, Version 2.0](LICENSE) (SPDX: `Apache-2.0`), as approved by the maintainer on 2026-12-11. This does not change the licenses of the cited papers, the original website, Lean, Mathlib, or other dependencies.
