module

public import FourCubes.CommonFactor
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein

def intNorm (x : Eisenstein ℤ) : ℤ := x.re ^ 2 - x.re*x.im + x.im ^ 2

theorem intNorm_mul (x y : Eisenstein ℤ) : intNorm (x*y) = intNorm x * intNorm y := by
  simp only [intNorm, mul_re, mul_im]
  ring

theorem intNorm_conj (x : Eisenstein ℤ) : intNorm (conj x) = intNorm x := by
  unfold intNorm conj
  ring

theorem intNorm_nonneg (x : Eisenstein ℤ) : 0 ≤ intNorm x := by
  unfold intNorm
  nlinarith [sq_nonneg (2*x.re-x.im), sq_nonneg x.im]

private theorem intNorm_zero {x : Eisenstein ℤ} (h : intNorm x = 0) :
    x = scalar 0 := by
  have h₁ : x.im ^ 2 = 0 := by
    unfold intNorm at h
    nlinarith [sq_nonneg (2*x.re-x.im), sq_nonneg x.im]
  have hi : x.im = 0 := (mul_eq_zero.mp (by simpa [pow_two] using h₁)).elim id id
  have h₂ : x.re ^ 2 = 0 := by simpa [intNorm, hi] using h
  exact Eisenstein.ext ((mul_eq_zero.mp (by simpa [pow_two] using h₂)).elim id id) hi

def nearest (u n : ℤ) : ℤ := (2*u+n) / (2*n)

private theorem nearest_bounds (u : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2*(u-n * nearest u n) ∧ 2*(u-n * nearest u n) ≤ n := by
  have hn2 : 0 < 2*n := by omega
  have heq : (2*u+n) % (2*n) = 2*(u-n * nearest u n)+n := by
    unfold nearest
    linear_combination Int.emod_add_mul_ediv (2*u+n) (2*n)
  have hlo := Int.emod_nonneg (2*u+n) (ne_of_gt hn2)
  have hhi := Int.emod_lt_of_pos (2*u+n) hn2
  rw [heq] at hlo hhi
  omega

private theorem interval_square_bound {n a : ℤ} (ha : -n ≤ a ∧ a ≤ n) :
    a ^ 2 ≤ n ^ 2 := by
  have lo : 0 ≤ n+a := by omega
  have hi : 0 ≤ n-a := by omega
  nlinarith [mul_nonneg hi lo]

/-- Euclidean division in the integral basis. Both rational coefficients of the
quotient are rounded to nearest integers using the same positive denominator. -/
private theorem exists_small_remainder (x g : Eisenstein ℤ) (hg : 0 < intNorm g) :
    ∃ u : Eisenstein ℤ, intNorm (x-g*u) < intNorm g := by
  let n := intNorm g
  let v := x * conj g
  let u : Eisenstein ℤ := ⟨nearest v.re n, nearest v.im n⟩
  let r : Eisenstein ℤ := ⟨v.re-n*u.re, v.im-n*u.im⟩
  have hnorm : intNorm (x-g*u)*n = intNorm r := by
    calc
      _ = intNorm ((x-g*u)*conj g) := by
        rw [intNorm_mul, intNorm_conj]
      _ = _ := by
        congr 1
        ext <;> simp only [r, v, n, intNorm, mul_re, mul_im, sub_re, sub_im, conj] <;> ring
  have ha : -(n) ≤ 2*r.re ∧ 2*r.re ≤ n := nearest_bounds v.re hg
  have hb : -(n) ≤ 2*r.im ∧ 2*r.im ≤ n := nearest_bounds v.im hg
  have hsa := interval_square_bound ha
  have hsb := interval_square_bound hb
  have hbnd : 4 * intNorm r ≤ 3*n^2 := by
    unfold intNorm
    nlinarith [sq_nonneg (2*r.re + 2*r.im)]
  refine ⟨u, ?_⟩
  by_contra! hc
  have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hg)
  change n * n ≤ intNorm (x-g*u) * n at hmul
  rw [hnorm] at hmul
  nlinarith [sq_pos_of_pos (show 0 < n from hg)]

def inKernel (d z : ℤ) (x : Eisenstein ℤ) : Prop :=
  d ∣ x.re + z*x.im

private theorem inKernel_sub {d z : ℤ} {x y : Eisenstein ℤ}
    (hx : inKernel d z x) (hy : inKernel d z y) : inKernel d z (x-y) := by
  unfold inKernel at *
  convert dvd_sub hx hy using 1
  simp only [sub_re, sub_im]
  ring

private theorem inKernel_mul {d z : ℤ} {x : Eisenstein ℤ}
    (hz : d ∣ z^2+z+1) (hx : inKernel d z x) (y : Eisenstein ℤ) :
    inKernel d z (x*y) := by
  unfold inKernel at *
  have h := dvd_sub (dvd_mul_of_dvd_left hx (y.re+z*y.im))
    (dvd_mul_of_dvd_left hz (x.im*y.im))
  convert h using 1
  simp only [mul_re, mul_im]
  ring

private theorem inKernel_dvd_norm {d z : ℤ} {x : Eisenstein ℤ}
    (hz : d ∣ z^2+z+1) (hx : inKernel d z x) : d ∣ intNorm x := by
  have h := dvd_add (dvd_mul_of_dvd_left hx (x.re-(z+1)*x.im))
    (dvd_mul_of_dvd_left hz (x.im^2))
  convert h using 1
  unfold intNorm
  ring

private theorem exists_kernel_generator {d z : ℤ} (hd : 0 < d) (hz : d ∣ z^2+z+1) :
    ∃ g : Eisenstein ℤ, inKernel d z g ∧ 0 < intNorm g ∧
      ∀ x, inKernel d z x → ∃ y, x = g*y := by
  classical
  let Good : ℕ → Prop := fun n =>
    ∃ g : Eisenstein ℤ, inKernel d z g ∧ intNorm g = (n : ℤ) ∧ 0 < n
  have hex : ∃ n, Good n := by
    refine ⟨d.natAbs^2, scalar d, ?_, ?_, ?_⟩
    · simp [inKernel, scalar]
    · simp [intNorm, scalar, Int.natAbs_of_nonneg (le_of_lt hd)]
    · exact pow_pos (Int.natAbs_pos.mpr (ne_of_gt hd)) _
  obtain ⟨g,hg,hgn,hpos⟩ := Nat.find_spec hex
  have hgpos : 0 < intNorm g := by
    rw [hgn]
    exact_mod_cast hpos
  refine ⟨g, hg, hgpos, ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := exists_small_remainder x g hgpos
  have hm := inKernel_sub hx (inKernel_mul hz hg y)
  have hn : intNorm (x-g*y) = 0 := by
    by_contra hn
    have hnp := lt_of_le_of_ne (intNorm_nonneg (x-g*y)) (Ne.symm hn)
    let n := (intNorm (x-g*y)).natAbs
    have hnval : (n : ℤ) = intNorm (x-g*y) := Int.natAbs_of_nonneg (le_of_lt hnp)
    have hnpos : 0 < n := Int.natAbs_pos.mpr hn
    have hmin : Nat.find hex ≤ n := Nat.find_min' hex ⟨_, hm, hnval.symm, hnpos⟩
    have hl : ((Nat.find hex : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmin
    rw [← hgn, hnval] at hl
    exact (not_lt_of_ge hl) hy
  have hzero := intNorm_zero hn
  refine ⟨y, Eisenstein.ext ?_ ?_⟩
  · have hre := congrArg Eisenstein.re hzero
    simp only [sub_re, scalar] at hre
    omega
  · have him := congrArg Eisenstein.im hzero
    simp only [sub_im, scalar] at him
    omega

def det (x y : Eisenstein ℤ) : ℤ := x.re*y.im-x.im*y.re

private theorem det_mul (g x y : Eisenstein ℤ) :
    det (g*x) (g*y) = intNorm g * det x y := by
  simp only [det, intNorm, mul_re, mul_im]
  ring

private theorem kernel_generator_norm {d z : ℤ} (hd : 0 < d) (hz : d ∣ z^2+z+1) :
    ∃ g : Eisenstein ℤ, inKernel d z g ∧ intNorm g = d ∧ IsCoprime d (-g.im) := by
  obtain ⟨g,hg,hn,hgen⟩ := exists_kernel_generator hd hz
  let u : Eisenstein ℤ := scalar d
  let v : Eisenstein ℤ := ⟨-z,1⟩
  have hu : inKernel d z u := by simp [u, inKernel, scalar]
  have hv : inKernel d z v := by simp [v, inKernel]
  obtain ⟨x,hx⟩ := hgen u hu
  obtain ⟨y,hy⟩ := hgen v hv
  have hdet : d = intNorm g * det x y := by
    calc
      d = det u v := by simp [det,u,v,scalar]
      _ = det (g*x) (g*y) := by rw [hx,hy]
      _ = _ := det_mul g x y
  have hN := Int.dvd_antisymm (le_of_lt hn) (le_of_lt hd) ⟨_,hdet⟩
    (inKernel_dvd_norm hz hg)
  refine ⟨g,hg,hN,?_⟩
  apply coprime_of_no_common_prime
  intro l hl hld hli
  have hi : (l : ℤ) ∣ g.im := Int.dvd_neg.mp hli
  have hr : (l : ℤ) ∣ g.re := by
    have hh := dvd_sub (hld.trans hg) (dvd_mul_of_dvd_right hi z)
    simpa only [inKernel, add_sub_cancel_right] using hh
  have hout : (l : ℤ) ∣ (g*y).im := by
    simp only [mul_im]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hi _))
      (dvd_mul_of_dvd_left hi _)
  rw [← hy] at hout
  exact prime_cannot_dvd_one hl hout

private theorem norm_input_coprime {d m n : ℤ} (hprim : igcd3 d m n = 1)
    (hdiv : d ∣ norm m n) : IsCoprime d n := by
  apply coprime_of_no_common_prime
  intro l hl hd hn
  have hm2 : (l : ℤ) ∣ m^2 := by
    have h := dvd_sub (hd.trans hdiv)
      (dvd_add (dvd_mul_of_dvd_right hn m) (dvd_mul_of_dvd_left hn n))
    convert h using 1
    unfold norm
    ring
  have hn' : (l : ℤ) ∣ m := by
    have hh : (l : ℤ) ∣ m*m := by simpa [pow_two] using hm2
    exact ((Nat.prime_iff_prime_int.mp hl).dvd_mul.mp hh).elim id id
  exact no_common_prime_of_primitive hl hprim hd hn' hn

/-- The norm lemma of the preprint, for every positive modulus, including
composite moduli and prime powers. Congruences are oriented as divisibilities
to allow their direct use in integer reconstruction. -/
theorem exists_norm_direction {d m n : ℤ} (hd : 0 < d)
    (hdiv : d ∣ norm m n) (hprim : igcd3 d m n = 1) :
    ∃ r s t : ℤ, norm r s = d ∧ d ∣ m-t*r ∧ d ∣ n-t*s ∧ IsCoprime d s := by
  have hco := norm_input_coprime hprim hdiv
  have hzco := hco
  obtain ⟨a,b,hab⟩ := hzco
  let z := m*b
  have hmz : d ∣ m-z*n := by
    refine ⟨m*a, ?_⟩
    dsimp [z]
    linear_combination -m * hab
  have hz : d ∣ z^2+z+1 := by
    apply hco.pow_right.dvd_of_dvd_mul_right (z := n^2)
    have hh := dvd_sub hdiv (dvd_mul_of_dvd_left hmz (m+z*n+n))
    convert hh using 1
    unfold norm
    ring
  obtain ⟨g,hg,hN,hgco⟩ := kernel_generator_norm hd hz
  have hgco' := hgco
  obtain ⟨c,e,hce⟩ := hgco'
  let r := g.re
  let s := -g.im
  let t := n*e
  have hrs : d ∣ r-z*s := by
    unfold inKernel at hg
    convert hg using 1
    dsimp [r,s]
    ring
  have hns : d ∣ n-t*s := by
    refine ⟨n*c, ?_⟩
    dsimp [t,s]
    linear_combination -n * hce
  refine ⟨r,s,t,?_,?_,hns,hgco⟩
  · convert hN using 1
    unfold norm intNorm r s
    ring
  · have H := dvd_sub (dvd_add hmz (dvd_mul_of_dvd_right hns z))
      (dvd_mul_of_dvd_right hrs t)
    convert H using 1
    ring

end Eisenstein
end FourCubes
