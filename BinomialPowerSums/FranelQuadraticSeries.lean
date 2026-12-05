import BinomialPowerSums.FranelTraceCoordinates
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # The two quadratic pullbacks of Franel's self-adjoint operator

All identities take place at the origin in ℚ[[X]]. The explicit leading
coefficients are regular there, although the derivative of B vanishes.
-/

namespace BinomialPowerSums.Franel.QuadraticSeries

open PowerSeries
open scoped PowerSeries

noncomputable section

abbrev Series := PowerSeries ℚ
abbrev cast := PowerSeries.map (Int.castRingHom ℚ)
abbrev d := PowerSeries.derivative ℚ

def A : Series := cast Quadratic.a
def J : Series := cast Quadratic.j
def B : Series := cast Quadratic.b
def h : Series := cast Quadratic.wj
def g : Series := cast Quadratic.wa

private def L (n : ℕ) : Series := 1 + (n : Series)*X
private def I (n : ℕ) : Series := cast (Quadratic.recip (n : ℤ))

private theorem cast_linear (n : ℕ) : cast (Quadratic.linear (n : ℤ)) = L n := by
  simp [Quadratic.linear, cast, L, map_natCast PowerSeries.C]

private theorem LI (n : ℕ) : L n * I n = 1 := by
  simpa only [map_mul, map_one, cast_linear, I] using
    congrArg cast (Quadratic.linear_mul_recip (n : ℤ))

@[simp] private theorem constant_I (n : ℕ) : constantCoeff (I n) = 1 := by
  simpa [L] using congrArg constantCoeff (LI n)

private theorem dL (n : ℕ) : d (L n) = n := by
  simp [L, Derivation.leibniz, smul_eq_mul, d]

private theorem dI (n : ℕ) : d (I n) = -(n : Series) * I n^2 := by
  have h := congrArg d (LI n)
  simp only [Derivation.leibniz, smul_eq_mul, dL, Derivation.map_one_eq_zero] at h
  linear_combination (I n)*h - (d (I n))*(LI n)

private theorem A_eq : A = X*(L 2*I 4^2) := by
  simp [A, Quadratic.a, Quadratic.linear, I, L, cast, map_ofNat PowerSeries.C, map_ofNat (PowerSeries.map (Int.castRingHom ℚ))]

private theorem J_eq : J = X*(-(L 4*I 2^2)) := by
  simp [J, Quadratic.j, Quadratic.linear, I, L, cast, map_ofNat PowerSeries.C, map_ofNat (PowerSeries.map (Int.castRingHom ℚ))]

private theorem B_eq : B = X^2*(I 2*I 4) := by simp [B, Quadratic.b, I]
private theorem h_eq : h = L 4 * I 2 := by
  simp [h, Quadratic.wj, Quadratic.linear, I, L, cast, map_ofNat PowerSeries.C, map_ofNat (PowerSeries.map (Int.castRingHom ℚ))]

private theorem g_eq : g = L 2 * I 4 := by
  simp [g, Quadratic.wa, Quadratic.linear, I, L, cast, map_ofNat PowerSeries.C, map_ofNat (PowerSeries.map (Int.castRingHom ℚ))]

def KA : Series := X*L 2*L 3*L 6*I 4^3
def KJ : Series := X*L 4*L 3*L 6*I 2^3
def KB : Series := C (1/2 : ℚ)*X*L 3*L 6*I 2*I 4

@[simp] theorem KB_constant : constantCoeff KB = 0 := by simp [KB]

theorem KB_coeff_one : coeff 1 KB = 1/2 := by
  rw [show KB = X * (C (1/2 : ℚ)*L 3*L 6*I 2*I 4) by unfold KB; ring,
    show 1 = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  simp [L]

theorem KB_linear : coeff 1 KB ≠ 0 := by rw [KB_coeff_one]; norm_num

private theorem twice_half : 2*(C (1/2 : ℚ) : Series) = 1 := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

/-- After differentiating the two reciprocal series, all nine identities are
polynomial equalities in X, I 2 and I 4. Gröbner reduction uses the relations
(1 + 2X) I 2 = (1 + 4X) I 4 = 1 and the constant identity 2(1/2) = 1. -/
private theorem identities :
    KA * d A = A*(1+A)*(1-8*A) ∧ KA*h^2=2*KB ∧
    h*d (KA*d h) = (2+8*A)*d A*h^2-2*((2+8*B)*d B) ∧
    KJ * d J = J*(1+J)*(1-8*J) ∧ KJ*g^2=2*KB ∧
    g*d (KJ*d g) = (2+8*J)*d J*g^2-2*((2+8*B)*d B) ∧
    KB * d B = B*(1+B)*(1-8*B) ∧
    h*d A+g*d J+4*d B = 0 ∧ g*h = 1 := by
  have h2 : (1+2*X)*I 2=1 := LI 2
  have h4 : (1+4*X)*I 4=1 := LI 4
  have hhalf := twice_half
  repeat' constructor
  all_goals
    simp only [A_eq,J_eq,B_eq,h_eq,g_eq,KA,KB,KJ,Derivation.leibniz,
      Derivation.leibniz_pow, map_add, map_neg, smul_eq_mul, nsmul_eq_mul,
      dI, PowerSeries.derivative_X, Derivation.map_one_eq_zero,
      d.map_natCast, L]
    norm_num
    grobner

/-- The leading coefficient and the two gauge identities on the A branch. -/
theorem A_branch :
    KA * d A = A*(1+A)*(1-8*A) ∧ KA*h^2=2*KB ∧
    h*d (KA*d h) = (2+8*A)*d A*h^2-2*((2+8*B)*d B) :=
  ⟨identities.1, identities.2.1, identities.2.2.1⟩

/-- The analogous three identities for the conjugate branch. -/
theorem J_branch :
    KJ * d J = J*(1+J)*(1-8*J) ∧ KJ*g^2=2*KB ∧
    g*d (KJ*d g) = (2+8*J)*d J*g^2-2*((2+8*B)*d B) :=
  ⟨identities.2.2.2.1, identities.2.2.2.2.1, identities.2.2.2.2.2.1⟩

theorem B_leading : KB * d B = B*(1+B)*(1-8*B) := identities.2.2.2.2.2.2.1

theorem trace_derivative : h*d A+g*d J+4*d B = 0 := identities.2.2.2.2.2.2.2.1

theorem gauges_inverse : g*h = 1 := identities.2.2.2.2.2.2.2.2

end
end BinomialPowerSums.Franel.QuadraticSeries
