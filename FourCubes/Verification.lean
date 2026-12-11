module

public import FourCubes.Coverage

@[expose] public section

namespace FourCubes

def paperInputs : Parameters ℤ :=
  ⟨-2, 3, -1, 3, -4, 3, -2, -3, -2, 4, 1⟩

example : formula paperInputs = ⟨3, -6, 4, 5⟩ := by rfl

example : (formula paperInputs).rotate = ⟨3, 4, 5, -6⟩ := by rfl

example : (formula { paperInputs with k := 5 }).rotate = ⟨15, 20, 25, -30⟩ := by rfl

example : formula { paperInputs with k := 0 } = ⟨0, 0, 0, 0⟩ := by rfl

-- With the first norm zero, direct evaluation is still defined.
example : formula { paperInputs with r1 := 0, s1 := 0 } = ⟨0, 0, 0, 0⟩ := by rfl


-- The norm lemma applies to prime powers and preserves a coprime direction.
example : ∃ r s t : ℤ, Eisenstein.norm r s = 49 ∧ (49 : ℤ) ∣ 18-t*r ∧
    (49 : ℤ) ∣ 1-t*s ∧ IsCoprime (49 : ℤ) s := by
  exact Eisenstein.exists_norm_direction (by decide) (by decide) (by decide)

-- A nonprimitive, cancelling solution with the two zeros in different positions.
example : let q : Quadruple ℤ := ⟨0,-7,0,7⟩
    ∃ p : Parameters ℤ,
      formula p = q ∨ (formula p).rotate = q ∨ (formula p).rotate.rotate = q := by
  exact ordered_solution_preimage _ (by decide)
end FourCubes
