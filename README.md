# Four-cube equation in Lean

This standalone Lake project accompanies the [English preprint v1.2](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-v1.2-en.pdf). It verifies that the eleven-parameter formula produces solutions and that every ordered integer solution is obtained in one of the three fixed cyclic output orders.

Install [Elan](https://github.com/leanprover/elan), then run from this directory:

~~~
lake exe cache get Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Prime.Int Mathlib.RingTheory.Coprime.Lemmas Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith
lake build
~~~

The Lean toolchain and Mathlib revision are pinned in the project. The cache command fetches compiled dependencies to speed up the build.

- [Forward.lean](FourCubes/Forward.lean) proves the polynomial identity.
- [Coverage.lean](FourCubes/Coverage.lean) proves ordered coverage, including the equivalence in `ordered_four_cube_equation`.
- [Verification.lean](FourCubes/Verification.lean) contains example checks.

The coverage theorem states existence of a preimage. The minimum-parameter lower bound is outside the scope of this Lean project.
