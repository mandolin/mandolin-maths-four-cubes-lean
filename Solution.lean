module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import FourCubes.Coverage

@[expose] public section

/-!
# Exact integer polynomial parametrization of the four-cube equation

The following definitions give the actual eleven-parameter map G of Section 1
of Wang Mite's English preprint v1.2. They do not specify an arbitrary map.
The Eisenstein coefficient pair (a,b) denotes a+b*omega, omega^2=-1-omega.
All operations in G are polynomial ring operations, with no division or
input restrictions. The two displayed headline claims concern this concrete map.
No lower bound on the number of maps or on the number of parameters is claimed.
-/

namespace FourCubes.Palomar

/-- Coefficients in the basis \(1,\omega\), with \(\omega^2=-1-\omega\). -/
structure Eisenstein (R : Type*) where
  re : R
  im : R

namespace Eisenstein

variable {R : Type*} [CommRing R]

/-- Multiplication of coefficient pairs using omega squared = -1 - omega. -/
def mul (a b : Eisenstein R) : Eisenstein R :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩

/-- Embed a scalar as a coefficient pair with second coordinate zero. -/
def scalar (r : R) : Eisenstein R := ⟨r, 0⟩

-- The statement uses only multiplication of coefficient pairs, not a monoid
-- law or an extensionality proof. This keeps its dependency closure arithmetic.
instance instMulEisenstein : Mul (Eisenstein R) where
  mul := mul

instance instAddEisenstein : Add (Eisenstein R) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩

instance instSubEisenstein : Sub (Eisenstein R) where
  sub a b := ⟨a.re - b.re, a.im - b.im⟩

/-- The coefficient pair for omega. -/
def omega : Eisenstein R := ⟨0, 1⟩
/-- Conjugation sends omega to -1 - omega. -/
def conj (a : Eisenstein R) : Eisenstein R := ⟨a.re - a.im, -a.im⟩
/-- The linear functional a + b*omega ↦ a - 2*b used in G. -/
def lambda (a : Eisenstein R) : R := a.re - 2 * a.im

/-- The factor e_i = r_i - s_i*omega. -/
def generator (r s : R) : Eisenstein R := ⟨r, -s⟩
/-- The norm of r - s*omega, equal to r² + r*s + s². -/
def norm (r s : R) : R := r ^ 2 + r * s + s ^ 2

end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)

/-- Eleven freely chosen parameters, in the order (u,v,n,r1,s1,r2,s2,r3,s3,t,k). -/
structure Parameters (R : Type*) where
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

/-- An ordered auxiliary triple. -/
structure Triple (R : Type*) where
  a : R
  b : R
  c : R

/-- An ordered quadruple, with coordinates (x,y,z,w). -/
structure Quadruple (R : Type*) where
  x : R
  y : R
  z : R
  w : R

namespace Quadruple

variable {R S : Type*}

/-- Multiply all four coordinates by the scalar d. -/
def scale [Mul R] (d : R) (q : Quadruple R) : Quadruple R :=
  ⟨d * q.x, d * q.y, d * q.z, d * q.w⟩

/-- The sum of the cubes of the four ordered coordinates. -/
def cubeSum [CommRing R] (q : Quadruple R) : R :=
  q.x ^ 3 + q.y ^ 3 + q.z ^ 3 + q.w ^ 3

/-- The permutation called rot in the preprint, with the first coordinate fixed. -/
def rotate (q : Quadruple R) : Quadruple R :=
  ⟨q.x, q.z, q.w, q.y⟩

end Quadruple

/-- The ordered six factors H_1,...,H_6. -/
structure SixFactors (R : Type*) where
  h1 : Eisenstein R
  h2 : Eisenstein R
  h3 : Eisenstein R
  h4 : Eisenstein R
  h5 : Eisenstein R
  h6 : Eisenstein R

section Formula

variable {R : Type*} [CommRing R]

/-- The first quadratic norm d_1. -/
def Parameters.d1 (p : Parameters R) : R := norm p.r1 p.s1
/-- The second quadratic norm d_2. -/
def Parameters.d2 (p : Parameters R) : R := norm p.r2 p.s2
/-- The third quadratic norm d_3. -/
def Parameters.d3 (p : Parameters R) : R := norm p.r3 p.s3
/-- The product of the three quadratic norms. -/
def Parameters.D (p : Parameters R) : R := p.d1 * p.d2 * p.d3

/-- The first direction vector (r,s,0); also gives P_1 at (1,0). -/
def v1 (r s : R) : Triple R := ⟨r, s, 0⟩
/-- The second direction vector (r,s,r+s); also gives P_2 at (1,0). -/
def v2 (r s : R) : Triple R := ⟨r, s, r + s⟩
/-- The third direction vector (r,r,-s); also gives P_3 at (1,0). -/
def v3 (r s : R) : Triple R := ⟨r, r, -s⟩

/-- The first linear form a - omega*b. -/
def line1 (x : Triple R) : Eisenstein R :=
  scalar x.a - omega * scalar x.b

/-- The second linear form a - omega*b + (omega-1)*c. -/
def line2 (x : Triple R) : Eisenstein R :=
  line1 x + (omega - scalar 1) * scalar x.c

/-- The third linear form a - omega*b + (omega-conj omega)*c. -/
def line3 (x : Triple R) : Eisenstein R :=
  line1 x + (omega - conj omega) * scalar x.c

/-- The fourth linear form a - omega*b + (conj omega-1)*c. -/
def line4 (x : Triple R) : Eisenstein R :=
  line1 x + (conj omega - scalar 1) * scalar x.c

/-- The fifth linear form b + omega*c. -/
def line5 (x : Triple R) : Eisenstein R :=
  scalar x.b + omega * scalar x.c

/-- The sixth linear form a + conj omega*c. -/
def line6 (x : Triple R) : Eisenstein R :=
  scalar x.a + conj omega * scalar x.c

/-- The six linear forms evaluated on the same triple. -/
def lines (x : Triple R) : SixFactors R :=
  ⟨line1 x, line2 x, line3 x, line4 x, line5 x, line6 x⟩

/-- One row of equation (2), with the conjugated factor from the j-th pair. -/
def lift (z : Triple R) (eBar beta : Eisenstein R) (d t : R)
    (v pi pj : Triple R) (line : Triple R → Eisenstein R) : Eisenstein R :=
  eBar * beta * (scalar d * line z + scalar t * line v) +
    scalar (t * d) * (beta * line pi + eBar * line pj)

/-- The six explicit lifted factors H_1,...,H_6 in the paper. -/
def factors (p : Parameters R) : SixFactors R :=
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

/-- The four signed lambda-products before multiplication by k. -/
def products (h : SixFactors R) : Quadruple R :=
  ⟨lambda (conj h.h1 * h.h3 * h.h6), -lambda (conj h.h2 * h.h4 * conj h.h6),
    -lambda (h.h1 * conj h.h4 * conj h.h5), lambda (h.h2 * conj h.h3 * h.h5)⟩

/-- The four coordinates of the paper's eleven-parameter polynomial map G. -/
def formula (p : Parameters R) : Quadruple R :=
  (products (factors p)).scale p.k

end Formula


/-!
The statement surface above is duplicated independently from Challenge.
The original proofs are connected by a coordinate-preserving definitional
equality. No hypothesis, parameter or output order is dropped.
-/

/-- Identical eleven coordinates in the original proof development. -/
def toCoreParameters (p : Parameters ℤ) : FourCubes.Parameters ℤ :=
  ⟨p.u, p.v, p.n, p.r1, p.s1, p.r2, p.s2, p.r3, p.s3, p.t, p.k⟩

/-- Inverse of the parameter representation change. -/
def fromCoreParameters (p : FourCubes.Parameters ℤ) : Parameters ℤ :=
  ⟨p.u, p.v, p.n, p.r1, p.s1, p.r2, p.s2, p.r3, p.s3, p.t, p.k⟩

/-- The eleven-coordinate representation change is a right inverse. -/
private theorem toCoreParameters_fromCoreParameters (p : FourCubes.Parameters ℤ) :
    toCoreParameters (fromCoreParameters p) = p := by
  cases p
  rfl

/-- Identical four ordered output coordinates in the original development. -/
def toCore (q : Quadruple ℤ) : FourCubes.Quadruple ℤ :=
  ⟨q.x, q.y, q.z, q.w⟩

/-- Inverse of the output representation change. -/
def fromCore (q : FourCubes.Quadruple ℤ) : Quadruple ℤ :=
  ⟨q.x, q.y, q.z, q.w⟩

private theorem toCore_injective : Function.Injective toCore := by
  intro a b h
  exact congrArg fromCore h

private theorem toCore_rotate (q : Quadruple ℤ) :
    toCore q.rotate = (toCore q).rotate := rfl

-- This is coordinate-by-coordinate definitional equality, not an assumed
-- equivalence of the two formulae. No proof of a monoid law is needed.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem toCore_formula (p : Parameters ℤ) :
    toCore (formula p) = FourCubes.formula (toCoreParameters p) := by
  rfl

/-- Every choice of eleven unrestricted integer inputs gives a solution.
This includes vanishing norms, zero coordinates and k = 0. -/
theorem formula_sound (p : Parameters ℤ) : (formula p).cubeSum = 0 := by
  have h := FourCubes.formula_cubeSum (toCoreParameters p)
  rw [← toCore_formula] at h
  exact h

/-- Exact ordered integer coverage by G and the two fixed cyclic permutations
of its last three coordinates, with the first coordinate fixed. -/
theorem complete_ordered_solution (x : Quadruple ℤ) :
    x.cubeSum = 0 ↔ ∃ P : Parameters ℤ,
      formula P = x ∨ (formula P).rotate = x ∨ (formula P).rotate.rotate = x := by
  constructor
  · intro h
    have hc : (toCore x).cubeSum = 0 := h
    obtain ⟨p, hp⟩ := (FourCubes.ordered_four_cube_equation (toCore x)).mp hc
    refine ⟨fromCoreParameters p, ?_⟩
    rcases hp with hp | hp | hp
    · left
      apply toCore_injective
      simpa only [toCore_formula, toCore_rotate,
        toCoreParameters_fromCoreParameters] using hp
    · right; left
      apply toCore_injective
      simpa only [toCore_formula, toCore_rotate,
        toCoreParameters_fromCoreParameters] using hp
    · right; right
      apply toCore_injective
      simpa only [toCore_formula, toCore_rotate,
        toCoreParameters_fromCoreParameters] using hp
  · rintro ⟨p, hp⟩
    change (toCore x).cubeSum = 0
    apply (FourCubes.ordered_four_cube_equation (toCore x)).mpr
    refine ⟨toCoreParameters p, ?_⟩
    rcases hp with hp | hp | hp
    · left
      simpa only [toCore_formula, toCore_rotate] using congrArg toCore hp
    · right; left
      simpa only [toCore_formula, toCore_rotate] using congrArg toCore hp
    · right; right
      simpa only [toCore_formula, toCore_rotate] using congrArg toCore hp

end FourCubes.Palomar
