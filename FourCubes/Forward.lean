import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes

/-- Coefficients in the basis \(1,\omega\), with \(\omega^2=-1-\omega\). -/
@[ext] structure Eisenstein (R : Type*) where
  re : R
  im : R

namespace Eisenstein

variable {R : Type*} [CommRing R]

def mul (a b : Eisenstein R) : Eisenstein R :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩

def scalar (r : R) : Eisenstein R := ⟨r, 0⟩

instance : CommMonoid (Eisenstein R) where
  mul := mul
  one := scalar 1
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    ext <;> simp only [mul] <;> ring
  mul_comm a b := by
    change mul a b = mul b a
    ext <;> simp only [mul] <;> ring
  one_mul a := by
    change mul (scalar 1) a = a
    ext <;> simp [mul, scalar]
  mul_one a := by
    change mul a (scalar 1) = a
    ext <;> simp [mul, scalar]

instance : Add (Eisenstein R) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩

instance : Sub (Eisenstein R) where
  sub a b := ⟨a.re - b.re, a.im - b.im⟩

@[simp] theorem mul_re (a b : Eisenstein R) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl

@[simp] theorem mul_im (a b : Eisenstein R) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl

@[simp] theorem add_re (a b : Eisenstein R) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Eisenstein R) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : Eisenstein R) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : Eisenstein R) : (a - b).im = a.im - b.im := rfl

def omega : Eisenstein R := ⟨0, 1⟩
def conj (a : Eisenstein R) : Eisenstein R := ⟨a.re - a.im, -a.im⟩
def lambda (a : Eisenstein R) : R := a.re - 2 * a.im

def generator (r s : R) : Eisenstein R := ⟨r, -s⟩
def norm (r s : R) : R := r ^ 2 + r * s + s ^ 2

theorem conj_conj (a : Eisenstein R) : conj (conj a) = a := by
  ext <;> simp only [conj] <;> ring

theorem conj_mul (a b : Eisenstein R) : conj (a * b) = conj a * conj b := by
  ext <;> simp only [conj, mul_re, mul_im] <;> ring

theorem generator_mul_conj (r s : R) :
    generator r s * conj (generator r s) = scalar (norm r s) := by
  ext <;> simp only [generator, conj, norm, scalar, mul_re, mul_im] <;> ring

theorem scalar_mul (a b : R) : scalar a * scalar b = scalar (a * b) := by
  ext <;> simp [scalar]

theorem lambda_scalar_mul (d : R) (a : Eisenstein R) :
    lambda (scalar d * a) = d * lambda a := by
  simp [lambda, scalar]
  ring

end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)

@[ext] structure Parameters (R : Type*) where
  u : R
  v : R
  n : R
  r1 : R
  s1 : R
  r2 : R
  s2 : R
  r3 : R
  s3 : R
  t : R
  k : R

structure Triple (R : Type*) where
  a : R
  b : R
  c : R

@[ext] structure Quadruple (R : Type*) where
  x : R
  y : R
  z : R
  w : R

namespace Quadruple

variable {R S : Type*}

def scale [Mul R] (d : R) (q : Quadruple R) : Quadruple R :=
  ⟨d * q.x, d * q.y, d * q.z, d * q.w⟩

def cubeSum [CommRing R] (q : Quadruple R) : R :=
  q.x ^ 3 + q.y ^ 3 + q.z ^ 3 + q.w ^ 3

/-- The permutation called rot in the preprint, with the first coordinate fixed. -/
def rotate (q : Quadruple R) : Quadruple R :=
  ⟨q.x, q.z, q.w, q.y⟩

theorem cubeSum_rotate [CommRing R] (q : Quadruple R) :
    q.rotate.cubeSum = q.cubeSum := by
  simp only [rotate, cubeSum]
  ring

theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring

def map (f : R → S) (q : Quadruple R) : Quadruple S :=
  ⟨f q.x, f q.y, f q.z, f q.w⟩

theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple

private structure SixFactors (R : Type*) where
  h1 : Eisenstein R
  h2 : Eisenstein R
  h3 : Eisenstein R
  h4 : Eisenstein R
  h5 : Eisenstein R
  h6 : Eisenstein R

section Formula

variable {R : Type*} [CommRing R]

def Parameters.d1 (p : Parameters R) : R := norm p.r1 p.s1
def Parameters.d2 (p : Parameters R) : R := norm p.r2 p.s2
def Parameters.d3 (p : Parameters R) : R := norm p.r3 p.s3
def Parameters.D (p : Parameters R) : R := p.d1 * p.d2 * p.d3

private def v1 (r s : R) : Triple R := ⟨r, s, 0⟩
private def v2 (r s : R) : Triple R := ⟨r, s, r + s⟩
private def v3 (r s : R) : Triple R := ⟨r, r, -s⟩

private def line1 (x : Triple R) : Eisenstein R :=
  scalar x.a - omega * scalar x.b

private def line2 (x : Triple R) : Eisenstein R :=
  line1 x + (omega - scalar 1) * scalar x.c

private def line3 (x : Triple R) : Eisenstein R :=
  line1 x + (omega - conj omega) * scalar x.c

private def line4 (x : Triple R) : Eisenstein R :=
  line1 x + (conj omega - scalar 1) * scalar x.c

private def line5 (x : Triple R) : Eisenstein R :=
  scalar x.b + omega * scalar x.c

private def line6 (x : Triple R) : Eisenstein R :=
  scalar x.a + conj omega * scalar x.c

private def lines (x : Triple R) : SixFactors R :=
  ⟨line1 x, line2 x, line3 x, line4 x, line5 x, line6 x⟩

/-- One row of equation (2), with the conjugated factor from the j-th pair. -/
private def lift (z : Triple R) (eBar beta : Eisenstein R) (d t : R)
    (v pi pj : Triple R) (line : Triple R → Eisenstein R) : Eisenstein R :=
  eBar * beta * (scalar d * line z + scalar t * line v) +
    scalar (t * d) * (beta * line pi + eBar * line pj)

private def factors (p : Parameters R) : SixFactors R :=
  let z : Triple R := ⟨p.u, p.v, p.n⟩
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  ⟨lift z (conj e1) (conj e2) p.d3 p.t (v3 p.r3 p.s3) (v1 1 0) (v2 1 0) line1,
    lift z (conj e1) e2 p.d3 p.t (v3 p.r3 p.s3) (v1 1 0) (v2 1 0) line2,
    lift z (conj e1) (conj e3) p.d2 p.t (v2 p.r2 p.s2) (v1 1 0) (v3 1 0) line3,
    lift z (conj e1) e3 p.d2 p.t (v2 p.r2 p.s2) (v1 1 0) (v3 1 0) line4,
    lift z (conj e2) (conj e3) p.d1 p.t (v1 p.r1 p.s1) (v2 1 0) (v3 1 0) line5,
    lift z (conj e2) e3 p.d1 p.t (v1 p.r1 p.s1) (v2 1 0) (v3 1 0) line6⟩

private def products (h : SixFactors R) : Quadruple R :=
  ⟨lambda (conj h.h1 * h.h3 * h.h6), -lambda (conj h.h2 * h.h4 * conj h.h6),
    -lambda (h.h1 * conj h.h4 * conj h.h5), lambda (h.h2 * conj h.h3 * h.h5)⟩

/-- The four coordinates of the paper's eleven-parameter polynomial map G. -/
def formula (p : Parameters R) : Quadruple R :=
  (products (factors p)).scale p.k

/-- The auxiliary cubic F from the preprint. -/
def cubic (v : Triple R) : Quadruple R :=
  let p := v.a ^ 2 + v.a * v.b + v.b ^ 2
  let q := p - 3 * v.c * (v.a + v.b - v.c)
  ⟨q * v.a + p * v.c, q * v.c + p * (v.c - v.a),
    -(q * v.b) - p * v.c, -(q * v.c) + p * (v.b - v.c)⟩

theorem cubic_cubeSum (v : Triple R) : (cubic v).cubeSum = 0 := by
  simp only [cubic, Quadruple.cubeSum]
  ring

private theorem cubic_eq_products (v : Triple R) : cubic v = products (lines v) := by
  ext <;>
    simp [cubic, products, lines, line1, line2, line3, line4, line5, line6,
      Eisenstein.lambda, Eisenstein.omega, Eisenstein.conj, Eisenstein.scalar] <;>
    ring

/-- The vector R reconstructed from the three directions by the forward map. -/
def recoveryVector (p : Parameters R) : Triple R :=
  let e1 := p.d2 * p.d3
  let e2 := p.d1 * p.d3
  let e3 := p.d1 * p.d2
  ⟨p.D * p.u + p.t * (e1 * p.r1 + e2 * p.r2 + e3 * p.r3),
    p.D * p.v + p.t * (e1 * p.s1 + e2 * p.s2 + e3 * p.r3),
    p.D * p.n + p.t * (e2 * (p.r2 + p.s2) - e3 * p.s3)⟩

private theorem extract1 (p : Parameters R) :
    line1 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r2 p.s2) * (factors p).h1 := by
  ext <;>
    simp [line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract2 (p : Parameters R) :
    line2 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r2 p.s2)) * (factors p).h2 := by
  ext <;>
    simp [line2, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract3 (p : Parameters R) :
    line3 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r3 p.s3) * (factors p).h3 := by
  ext <;>
    simp [line3, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract4 (p : Parameters R) :
    line4 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r3 p.s3)) * (factors p).h4 := by
  ext <;>
    simp [line4, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract5 (p : Parameters R) :
    line5 (recoveryVector p) =
      (generator p.r2 p.s2 * generator p.r3 p.s3) * (factors p).h5 := by
  ext <;>
    simp [line5, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract6 (p : Parameters R) :
    line6 (recoveryVector p) =
      (generator p.r2 p.s2 * conj (generator p.r3 p.s3)) * (factors p).h6 := by
  ext <;>
    simp [line6, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem lambda_extract {a b c x y z : Eisenstein R} {d : R}
    (h : a * b * c = scalar d) :
    lambda ((a * x) * (b * y) * (c * z)) = d * lambda (x * y * z) := by
  calc
    _ = lambda ((a * b * c) * (x * y * z)) := by
      congr 1
      ac_rfl
    _ = _ := by rw [h, Eisenstein.lambda_scalar_mul]

private theorem products_recovery (p : Parameters R) :
    products (lines (recoveryVector p)) = (products (factors p)).scale p.D := by
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  have hD : (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) = scalar p.D := by
    simp only [e1, e2, e3, Eisenstein.generator_mul_conj, Eisenstein.scalar_mul]
    rfl
  ext
  · simp only [products, lines, Quadruple.scale, extract1, extract3, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * conj e2) * (e1 * e3) * (e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract4, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * e2) * (e1 * conj e3) * (conj e2 * e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract1, extract4, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * e2) * (conj e1 * e3) * (conj e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract3, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * conj e2) * (conj e1 * conj e3) * (e2 * e3) = _
        ac_rfl
      _ = _ := hD

/-- The preprint's polynomial identity D G = k F(R), before cancellation. -/
theorem formula_mul_D (p : Parameters R) :
    (formula p).scale p.D = (cubic (recoveryVector p)).scale p.k := by
  rw [formula, cubic_eq_products, products_recovery]
  ext <;> simp only [Quadruple.scale] <;> ring

end Formula

private def Parameters.map {R S : Type*} (f : R → S) (p : Parameters R) : Parameters S :=
  ⟨f p.u, f p.v, f p.n, f p.r1, f p.s1, f p.r2, f p.s2,
    f p.r3, f p.s3, f p.t, f p.k⟩

set_option maxHeartbeats 1200000 in
private theorem formula_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Parameters R) :
    (formula p).map f = formula (p.map f) := by
  ext <;>
    simp only [formula, Parameters.map, Quadruple.map, Quadruple.scale, products,
      factors, lift, v1, v2, v3, line1, line2, line3, line4, line5, line6,
      Parameters.d1, Parameters.d2, Parameters.d3, Eisenstein.lambda, Eisenstein.conj,
      Eisenstein.omega, Eisenstein.generator, Eisenstein.norm, Eisenstein.scalar,
      Eisenstein.mul_re, Eisenstein.mul_im, Eisenstein.add_re, Eisenstein.add_im,
      Eisenstein.sub_re, Eisenstein.sub_im, map_add, map_sub, map_mul, map_pow,
      map_neg, map_zero, map_one, map_ofNat]

private def Parameters.ofValues {R : Type*} (x : Fin 11 → R) : Parameters R :=
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10⟩

private def Parameters.values {R : Type*} (p : Parameters R) (i : Fin 11) : R :=
  match i.val with
  | 0 => p.u
  | 1 => p.v
  | 2 => p.n
  | 3 => p.r1
  | 4 => p.s1
  | 5 => p.r2
  | 6 => p.s2
  | 7 => p.r3
  | 8 => p.s3
  | 9 => p.t
  | _ => p.k

private noncomputable def indeterminates : Parameters (MvPolynomial (Fin 11) ℤ) :=
  Parameters.ofValues MvPolynomial.X

private theorem indeterminates_D_ne_zero : indeterminates.D ≠ 0 := by
  let test : Fin 11 → ℤ := fun i => if i.val = 3 ∨ i.val = 5 ∨ i.val = 7 then 1 else 0
  have htest : MvPolynomial.eval test indeterminates.D = 1 := by
    norm_num [indeterminates, Parameters.ofValues, Parameters.D, Parameters.d1,
      Parameters.d2, Parameters.d3, Eisenstein.norm, test]
  intro h
  rw [h, map_zero] at htest
  exact zero_ne_one htest

private theorem indeterminates_cubeSum : (formula indeterminates).cubeSum = 0 := by
  have h : indeterminates.D ^ 3 * (formula indeterminates).cubeSum = 0 := by
    calc
      _ = ((formula indeterminates).scale indeterminates.D).cubeSum :=
        (Quadruple.cubeSum_scale _ _).symm
      _ = 0 := by rw [formula_mul_D, Quadruple.cubeSum_scale, cubic_cubeSum, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ indeterminates_D_ne_zero)

/-- Every choice of the eleven integer inputs produces a solution.
This includes inputs at which one or more of the three norms vanish. -/
theorem formula_cubeSum (p : Parameters ℤ) : (formula p).cubeSum = 0 := by
  let evaluate := MvPolynomial.eval p.values
  have hp : indeterminates.map evaluate = p := by
    ext <;> simp [evaluate, indeterminates, Parameters.ofValues, Parameters.map, Parameters.values]
  have h := congrArg evaluate indeterminates_cubeSum
  rw [map_zero, ← Quadruple.cubeSum_map, formula_map, hp] at h
  exact h


/-- The final cancellation in the inverse proof, once the integer lift has been recovered. -/
theorem formula_of_recovered_cubic (p : Parameters ℤ) (q : Quadruple ℤ)
    (hD : p.D ≠ 0) (h : cubic (recoveryVector p) = q.scale p.D) :
    formula p = q.scale p.k := by
  have scaled : (formula p).scale p.D = (q.scale p.k).scale p.D := by
    rw [formula_mul_D, h]
    ext <;> simp only [Quadruple.scale] <;> ring
  exact Quadruple.ext
    (mul_left_cancel₀ hD (congrArg Quadruple.x scaled))
    (mul_left_cancel₀ hD (congrArg Quadruple.y scaled))
    (mul_left_cancel₀ hD (congrArg Quadruple.z scaled))
    (mul_left_cancel₀ hD (congrArg Quadruple.w scaled))

theorem formula_zero_scale (p : Parameters ℤ) :
    formula { p with k := 0 } = ⟨0, 0, 0, 0⟩ := by
  ext <;> simp [formula, Quadruple.scale]
end FourCubes
