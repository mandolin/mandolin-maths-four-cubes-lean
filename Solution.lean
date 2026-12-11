module

public import FourCubes.Coverage

public section

/-!
# Proofs of the independently stated Palomar claims
This module does not import Challenge. The original proof supplies the two
headline theorems without changing their hypotheses or formula.
-/

namespace FourCubes
namespace Palomar

/-- Every choice of eleven unrestricted integer inputs gives a solution.
This includes vanishing norms, zero coordinates and k = 0. -/
theorem formula_sound (p : Parameters ℤ) : (formula p).cubeSum = 0 := by
  exact FourCubes.formula_cubeSum p

/-- Exact ordered integer coverage by G and the two fixed cyclic permutations
of its last three coordinates, with the first coordinate fixed. -/
theorem complete_ordered_solution (x : Quadruple ℤ) :
    x.cubeSum = 0 ↔ ∃ P : Parameters ℤ,
      formula P = x ∨ (formula P).rotate = x ∨ (formula P).rotate.rotate = x := by
  exact FourCubes.ordered_four_cube_equation x

end Palomar
end FourCubes
