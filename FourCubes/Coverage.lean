module

public import FourCubes.CubicDirection
public import FourCubes.IntegerLift

@[expose] public section

namespace FourCubes
namespace Quadruple

theorem scale_scale {R : Type*} [CommRing R] (x : Quadruple R) (a b : R) :
    (x.scale b).scale a = x.scale (a*b) := by
  ext <;> simp only [scale, mul_assoc]

theorem scale_rotate {R : Type*} [CommRing R] (x : Quadruple R) (a : R) :
    x.rotate.scale a = (x.scale a).rotate := rfl

theorem rotate_three {R : Type*} (x : Quadruple R) : x.rotate.rotate.rotate = x := by
  cases x
  rfl

theorem scale_injective {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    {x y : Quadruple R} (h : x.scale a = y.scale a) : x=y :=
  Quadruple.ext
    (mul_left_cancel₀ ha (congrArg Quadruple.x h))
    (mul_left_cancel₀ ha (congrArg Quadruple.y h))
    (mul_left_cancel₀ ha (congrArg Quadruple.z h))
    (mul_left_cancel₀ ha (congrArg Quadruple.w h))

theorem content_scale_natAbs (q : Quadruple ℤ) (m : ℤ) :
    (q.scale m).content = (m.natAbs : ℤ) * q.content := by
  simp only [scale, content, igcd, Int.gcd_mul_left, Nat.cast_mul, Int.natAbs_natCast]

theorem content_rotate (q : Quadruple ℤ) : q.rotate.content = q.content := by
  apply Int.dvd_antisymm q.rotate.content_nonneg q.content_nonneg
  · obtain ⟨hx,hz,hw,hy⟩ := dvd_content_iff.mp (dvd_refl q.rotate.content)
    exact dvd_content_iff.mpr ⟨hx,hy,hz,hw⟩
  · obtain ⟨hx,hy,hz,hw⟩ := dvd_content_iff.mp (dvd_refl q.content)
    exact dvd_content_iff.mpr ⟨hx,hz,hw,hy⟩

end Quadruple

namespace Recovery

private theorem primitive_reduction (x : Quadruple ℤ)
    (hn : x ≠ ⟨0,0,0,0⟩) (hx : x.cubeSum=0) :
    ∃ q : Quadruple ℤ, q.scale x.content=x ∧ q.content=1 ∧ q.cubeSum=0 := by
  let m := x.content
  have hm := Quadruple.content_pos hn
  obtain ⟨hxD,hyD,hzD,hwD⟩ := Quadruple.dvd_content_iff.mp (dvd_refl m)
  let q : Quadruple ℤ := ⟨x.x/m,x.y/m,x.z/m,x.w/m⟩
  have heq : q.scale m = x :=
    Quadruple.ext (Int.mul_ediv_cancel_of_dvd hxD) (Int.mul_ediv_cancel_of_dvd hyD)
      (Int.mul_ediv_cancel_of_dvd hzD) (Int.mul_ediv_cancel_of_dvd hwD)
  have hprim : q.content=1 := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    rw [← Quadruple.content_scale q m (le_of_lt hm), heq, mul_one]
  have hsum : m^3*q.cubeSum=0 := by rw [← Quadruple.cubeSum_scale,heq,hx]
  exact ⟨q,heq,hprim,(mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (ne_of_gt hm))⟩

private theorem sign_mul_self_natAbs (b : ℤ) (h : b ≠ 0) : b*b.sign=(b.natAbs : ℤ) := by
  rcases lt_or_gt_of_ne h with hn | hp
  · have H : (b.natAbs : ℤ) = -b := by
      simpa using Int.natAbs_of_nonneg (a := -b) (by omega)
    rw [H,Int.sign_eq_neg_one_of_neg hn]
    ring
  · rw [Int.natAbs_of_nonneg (le_of_lt hp),Int.sign_eq_one_of_pos hp,mul_one]

private theorem sign_square (b : ℤ) (h : b ≠ 0) : b.sign*b.sign=1 := by
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [Int.sign_eq_neg_one_of_neg hn]
    norm_num
  · rw [Int.sign_eq_one_of_pos hp,one_mul]

private theorem good_order_preimage (x : Quadruple ℤ) (hprim : x.content=1)
    (hx : x.cubeSum=0) (ho : GoodOrder x) (M : ℤ) :
    ∃ P : Parameters ℤ, formula P=x.scale M := by
  obtain ⟨v,hh,h3,hv,heq⟩ := exists_cubic_direction x hx ho
  let B := -x.y-x.w
  have hB : B ≠ 0 := by
    intro hb
    exact ho.2.2 (by
      have h := ho.2.1
      change x.x+x.z ≡ B [ZMOD 3] at h
      simpa [hb] using h)
  let D := (cubic v).content
  let H := height v * p v
  have hH : 0 < H := mul_pos hh (p_pos hh)
  change (cubic v).scale B = x.scale H at heq
  have hcontent : (B.natAbs : ℤ) * D = H := by
    have h := congrArg Quadruple.content heq
    rw [Quadruple.content_scale_natAbs, Quadruple.content_scale x H (le_of_lt hH),
      hprim,mul_one] at h
    exact h
  have hD : D ≠ 0 := by
    intro h
    rw [h,mul_zero] at hcontent
    omega
  have hbD : B*(D*B.sign) = H := by
    calc
      _ = (B*B.sign)*D := by ring
      _ = _ := by rw [sign_mul_self_natAbs B hB,hcontent]
  have hF : cubic v = (x.scale B.sign).scale D := by
    apply Quadruple.scale_injective hB
    rw [heq, Quadruple.scale_scale, Quadruple.scale_scale, mul_assoc, hbD]
  obtain ⟨P,hR,hDP,hk⟩ := exists_lift v hv hh h3 (M*B.sign)
  have hrecovery : cubic (recoveryVector P) = (x.scale B.sign).scale P.D := by
    rw [hR, show P.D = D from hDP]
    exact hF
  refine ⟨P,?_⟩
  have hDP0 : P.D ≠ 0 := by rw [hDP]; exact hD
  rw [formula_of_recovered_cubic P (x.scale B.sign) hDP0 hrecovery]
  rw [hk,Quadruple.scale_scale,mul_assoc,sign_square B hB,mul_one]

end Recovery

/-- Every ordered integer solution is reached by the single eleven-parameter
polynomial map, in one of its three fixed cyclic output orders. -/
theorem ordered_solution_preimage (x : Quadruple ℤ) (hx : x.cubeSum=0) :
    ∃ P : Parameters ℤ,
      formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x := by
  by_cases h0 : x=⟨0,0,0,0⟩
  · let P : Parameters ℤ := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
    exact ⟨{P with k:=0}, Or.inl ((formula_zero_scale P).trans h0.symm)⟩
  obtain ⟨q,hq,hp,hs⟩ := Recovery.primitive_reduction x h0 hx
  have hn3 : ¬ ((3 : ℤ) ∣ q.x ∧ (3 : ℤ) ∣ q.y ∧ (3 : ℤ) ∣ q.z ∧ (3 : ℤ) ∣ q.w) := by
    intro hd
    have H := Quadruple.dvd_content_iff.mpr hd
    rw [hp] at H
    norm_num at H
  rcases Recovery.exists_good_order q hs hn3 with ho | ho | ho
  · obtain ⟨P,hP⟩ := Recovery.good_order_preimage q hp hs ho x.content
    exact ⟨P, Or.inl (hP.trans hq)⟩
  · have hpr : q.rotate.content = 1 := q.content_rotate.trans hp
    have hsr : q.rotate.cubeSum = 0 := q.cubeSum_rotate.trans hs
    obtain ⟨P,hP⟩ := Recovery.good_order_preimage q.rotate hpr hsr ho x.content
    refine ⟨P,Or.inr (Or.inr ?_)⟩
    rw [hP, Quadruple.scale_rotate, hq]
    exact x.rotate_three
  · have hpr : q.rotate.rotate.content = 1 :=
      q.rotate.content_rotate.trans (q.content_rotate.trans hp)
    have hsr : q.rotate.rotate.cubeSum = 0 :=
      q.rotate.cubeSum_rotate.trans (q.cubeSum_rotate.trans hs)
    obtain ⟨P,hP⟩ := Recovery.good_order_preimage q.rotate.rotate hpr hsr ho x.content
    refine ⟨P,Or.inr (Or.inl ?_)⟩
    rw [hP,Quadruple.scale_rotate,Quadruple.scale_rotate,hq]
    exact x.rotate_three

/-- The preprint's equality of the ordered solution set and the three ranges. -/
theorem ordered_four_cube_equation (x : Quadruple ℤ) :
    x.cubeSum=0 ↔ ∃ P : Parameters ℤ,
      formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x := by
  refine ⟨ordered_solution_preimage x, ?_⟩
  rintro ⟨P,h | h | h⟩ <;> rw [← h] <;>
    simp only [Quadruple.cubeSum_rotate,formula_cubeSum]

end FourCubes
