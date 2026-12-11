# Four-cube equation in Lean

Companion to Wang Mite's [Hexagon preprint](https://hexagonmath.org/2612.00824v1) and [English preprint v1.2](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-v1.2-en.pdf).

**Status: Palomar migration candidate.** This branch is not a registry-certified formalization. The exact original Lean 4.30 project is preserved in [the imported commit](https://github.com/mandolin/mandolin-maths-four-cubes-lean/commit/12aaf128e83eef0a92dce2ebc41b719478c0ea8e).

## Scope

- `FourCubes.Palomar.formula_sound`: the explicit eleven-parameter map always yields a solution of x³+y³+z³+w³=0, for arbitrary integer inputs.
- `FourCubes.Palomar.complete_ordered_solution`: every ordered integer solution is a value of that map or one of its two fixed rotations.
- The inverse proves existence, not an executable inverse algorithm. The fixed-order map-count lower bound and the minimum-parameter lower bound are not verified by these claims.

`Challenge.lean` independently defines the concrete polynomial map and contains only the two intentional theorem placeholders. Its imports are from Mathlib, not this project. `Solution.lean` imports the migrated proofs, not the Challenge.

## Reproduce

The selected Lean version is 4.35.0, with Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Install Elan and run from the repository root:

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

Comparator needs a functioning Linux bubblewrap sandbox and the bundled independent kernels; use a suitable Linux runner or WSL. A local build alone does not create a Palomar record. The migration is subject to the release gates in [MIGRATION.md](MIGRATION.md).

## Provenance and registration

The original source is [the website repository's fixed snapshot](https://github.com/mandolin/mandolin-maths-base/tree/a61886fc95077e9b9347d11a60137ee7dfdd3755/formalization/four-cubes). The original proof bodies are preserved; the module headers and visibility of definitions are adapted. See `source-lock.json`.

After author confirmation of the code license and contributor/workflow metadata, and successful builds and independent verification, register the final pinned commit at [Palomar](https://submit.palomar-registry.org/), then link the accepted record to [Hexagon Formalizations](https://hexagonmath.org/2612.00824v1#formalizations).
