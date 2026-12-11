# Four-cube equation in Lean

Companion to Wang Mite's [Hexagon preprint](https://hexagonmath.org/2612.00824v1) and [English preprint v1.2](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-v1.2-en.pdf).

**Status: independently checked in repository CI; Palomar registration pending.** On 2026-12-11, [workflow run #4](https://github.com/mandolin/mandolin-maths-four-cubes-lean/actions/runs/48774969846) passed the Lean build, axiom audit, Comparator and all three kernels (Lean, con-ron and nanoda) for [commit `96b81e5`](https://github.com/mandolin/mandolin-maths-four-cubes-lean/commit/96b81e5d741f3f2b9667d514936a843f6d05b86a). [Run #5](https://github.com/mandolin/mandolin-maths-four-cubes-lean/actions/runs/48778144594) independently repeated these checks after licensing and documentation updates, for commit `8494fab`. This is not a Palomar registration or human peer review. The exact original Lean 4.30 project is preserved in [the imported commit](https://github.com/mandolin/mandolin-maths-four-cubes-lean/commit/12aaf128e83eef0a92dce2ebc41b719478c0ea8e).

## Scope

- `FourCubes.Palomar.formula_sound`: the explicit eleven-parameter map always yields a solution of x³+y³+z³+w³=0, for arbitrary integer inputs.
- `FourCubes.Palomar.complete_ordered_solution`: every ordered integer solution is a value of that map or one of its two fixed rotations.
- The inverse proves existence, not an executable inverse algorithm. The fixed-order map-count lower bound and the minimum-parameter lower bound are not verified by these claims.

`Challenge.lean` independently defines the concrete polynomial map and contains only the two intentional theorem placeholders. Its imports are from Mathlib, not this project. `Solution.lean` imports the migrated proofs, not the Challenge. Its independently repeated arithmetic definitions are linked to the original formula by `toCore_formula` and coordinate-preserving parameter/output conversions. The only axioms reported for the two compared theorems and their two original counterparts are `propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical context and research relevance

A polynomial family here means the image of a tuple of integer-coefficient
polynomials evaluated on all integer tuples of the specified arity. The
problem is stronger than finding infinitely many solutions, describing rational
directions, or recovering primitive integers by a variable gcd division.

The precise question is Example 11 (p. 985) of Leonid Vaserstein,
[*Polynomial parametrization for the solutions of Diophantine equations and arithmetic groups*](https://doi.org/10.4007/annals.2010.171.979),
Annals of Mathematics 171 (2010), 979–1009. It asks whether the integer
solution set of the four-cube equation admits a finite polynomial cover.

Earlier integer descriptions by A. Choudhry,
[*On Equal Sums of Cubes*](https://doi.org/10.1216/rmjm/1181071714)
(1998), Theorem 1, and R. Gar-El and L. Vaserstein,
[*On the Diophantine Equation a³+b³+c³+d³=0*](https://doi.org/10.1006/jnth.2001.2737)
(2002), Theorem 3 ([author-hosted preprint](https://personal.science.psu.edu/lxv1/preprints/Rachel11.pdf#page=2)),
use an input-dependent common factor in recovering primitive solutions.
The latter explicitly expresses primitive solutions as a cubic tuple divided
by its gcd. Noam D. Elkies' [cubic parametrization of the Fermat cubic surface](https://people.math.harvard.edu/~elkies/4cubes.html)
describes rational solutions up to proportionality. J. C. Butcher's
[*A New Solution to a Cubic Diophantine Equation*](https://doi.org/10.3390/axioms11050184)
(2022), equation (25), is another normalization-based description discussed
in the preprint. These are related but distinct from exact evaluation of
unrestricted integer polynomial maps.

The submitted theorem gives a particular map G and two fixed rotations, so
it supplies a constructive affirmative answer to the finite-cover question.
The eleven parameters are u, v, n, r1, s1, r2, s2, r3, s3, t, k.
Equations (1)–(2) in Section 1.1 of the preprint specify the four output
coordinates using six factors and the linear functional on Eisenstein
coefficient pairs. The Challenge defines all these arithmetic operations
explicitly; addition, subtraction, multiplication, and nonnegative powers
are the only scalar operations. The parameter structure records eleven
integers, not a constrained subset. Every integer input is admissible,
including vanishing norm factors and k = 0. The second theorem is an
equivalence, not just a sufficient construction or a proportional coverage
claim: every ordered solution is hit exactly by G or by one of the rotations
(x,z,w,y) and (x,w,y,z).

A concrete example from the preprint is the parameter tuple
(-2,3,-1,3,-4,3,-2,-3,-2,4,1), which yields (3,-6,4,5)
before rotation and (3,4,5,-6) after rotation. The example is checked
in the original `FourCubes/Verification.lean`. It illustrates the map
but is not the basis of the universal coverage theorem.

Public bibliographic context is provided by Bogdan Grechuk,
[*A systematic approach to Diophantine equations: open problems*](https://arxiv.org/abs/2404.08518v12),
v12 (submitted 7 December 2026), Section 8.11, p. 16, footnote 11.
The survey records the finite-cover result and updates its list of open
cyclic homogeneous equations accordingly. This supports the relevance to
researchers in Diophantine equations and polynomial parametrization; it
does not constitute peer review, a separate verification of the proof,
or evidence for the omitted minimality claims. No exhaustive priority or
novelty search is claimed here, and no optimality of the number of
parameters or maps is asserted by this formalization.

## Reproduce

The selected Lean version is 4.35.0, with Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Install Elan and run from the repository root:

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

Comparator needs a functioning Linux bubblewrap sandbox and the bundled independent kernels; use a suitable Linux runner or WSL. A local build alone does not create a Palomar record. The migration is subject to the release gates in [MIGRATION.md](MIGRATION.md).

## Provenance and registration

The original source is [the website repository's fixed snapshot](https://github.com/mandolin/mandolin-maths-base/tree/a61886fc95077e9b9347d11a60137ee7dfdd3755/formalization/four-cubes). The original proof development is retained, with module visibility adaptations and a Lean 4.35 norm-conversion compatibility repair. The statement-facing types are separated from the original proof types and connected by checked equalities. See `source-lock.json`.

## Human and AI contributions

The author's [published provenance statement](https://hexagonmath.org/2612.00824v1)
and AI-use disclosure for the journal submission describe the human-directed
research process. Wang Mite chose the reverse-derivation strategy and directed
the refinement from thirteen to eleven parameters. ChatGPT contributed
substantially to the derivation and drafting. OpenAI Codex assisted with
Python computations and the original Lean formalization. The author reviewed
the overall proof strategy and checked selected instances by substitution
and Python; the step-by-step manual review of the technical coverage
arguments remains incomplete. Exact original per-session model versions,
wall time, and costs were not tracked in the disclosure. ChatGPT assisted
with the later Lean 4.35 port, independent statement interface, proof
repairs, CI and registry documentation. AI tools are not authors or
responsible maintainers. Repository CI results and the cited survey are
not external human peer review.

## Registration

The fixed submission snapshot must pass Palomar's complete reusable
mechanical preflight, in addition to the repository CI. The responsible
submitter must then confirm the authorization relationship and authenticate
with GitHub on [Palomar's submission site](https://submit.palomar-registry.org/).
Only after the registry's own checks and a separate decision to register
should a Palomar ID be linked to [Hexagon Formalizations](https://hexagonmath.org/2612.00824v1#formalizations).

## License

The standalone Lean project is licensed under the [Apache License, Version 2.0](LICENSE) (SPDX: `Apache-2.0`), as approved by the maintainer on 2026-12-11. This does not change the licenses of the cited papers, the original website, Lean, Mathlib, or other dependencies.
