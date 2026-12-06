import BinomialPowerSums.CentralBinomialSeries
import BinomialPowerSums.CubicApery
import BinomialPowerSums.EtaleDerivations
import BinomialPowerSums.FactorCriterion
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # An elliptic period for Dixon's alternating cubes

Consider the cubic `y² + xy + ty = x³` and put `Y = 2y + x + t`. In the
coordinates `x, u = t/x`, its invariant differential `dx/Y` has the form
`K(x,u) dx/x`, where `((1+u)²+4x) K² = 1` and `K(0,0) = 1`.
Formal residue at fixed parameter reads off the diagonal of this kernel.
We determine that diagonal, including the polynomial corrections for rational
representatives, and give an exact differential for the Picard–Fuchs equation.
-/

namespace BinomialPowerSums.DixonElliptic

open PowerSeries
open scoped PowerSeries
noncomputable section

/-- Tate’s cubic with marked point (0,0). -/
def curve {R : Type*} [CommRing R] (t : R) : WeierstrassCurve R := ⟨1, 0, t, 0, 0⟩

theorem discriminant {R : Type*} [CommRing R] (t : R) :
    (curve t).Δ = t ^ 3 * (1 - 27 * t) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Completing the square gives the double cover in the variables of the period. -/
theorem complete_square {R : Type*} [CommRing R] {t x y : R}
    (h : y ^ 2 + x * y + t * y = x ^ 3) :
    (2 * y + x + t) ^ 2 = 4 * x ^ 3 + (x + t) ^ 2 := by
  linear_combination 4 * h

/-- The generic member is an elliptic curve over the rational parameter field. -/
instance : (curve (RatFunc.X : RatFunc ℚ)).IsElliptic where
  isUnit := by
    rw [discriminant, isUnit_iff_ne_zero]
    apply mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
    change 1 - 27 * (RatFunc.X : RatFunc ℚ) ≠ 0
    have hp : (1 - 27 * Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h
      have he := congrArg (Polynomial.eval 0) h
      norm_num at he
    simpa only [map_sub, map_mul, map_one, map_ofNat, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero hp


/-- The scalar Picard–Fuchs operator in the parameter of the cubic. -/
def picardFuchs {R : Type*} [CommRing R] (t : R) (d : R → R) (a : R) : R :=
  t * (1 - 27 * t) * d (d a) + (1 - 54 * t) * d a - 6 * a

/-- The numerator of the primitive in the exact-differential identity. -/
def primitiveNumerator {R : Type*} [CommRing R] (t x : R) : R :=
  x * (48 * x ^ 3 + 16 * x ^ 2 + 12 * t * x + x + t - 6 * t ^ 2)

variable {K : Type*} [Field K] [CharZero K]

/-- On the double cover obtained by completing the square, applying the
Picard–Fuchs operator to the invariant differential gives an exact differential.
The partial derivatives fix the other independent coordinate. -/
theorem picardFuchs_exact (dt dx : Derivation ℤ K K) {t x y : K}
    (hy : y ^ 2 = 4 * x ^ 3 + (x + t) ^ 2) (hy0 : y ≠ 0)
    (dt_t : dt t = 1) (dt_x : dt x = 0) (dx_t : dx t = 0) (dx_x : dx x = 1) :
    picardFuchs t dt y⁻¹ = dx (primitiveNumerator t x / y ^ 3) := by
  have dt_y : dt y = (x + t) / y := by
    apply (eq_div_iff hy0).2
    have c : dt (4 : K) = 0 := dt.map_natCast 4
    have h := congrArg dt hy
    simp [Derivation.leibniz, Derivation.leibniz_pow, dt_t, dt_x, c, smul_eq_mul] at h
    linear_combination h / 2
  have dx_y : dx y = (6 * x ^ 2 + x + t) / y := by
    apply (eq_div_iff hy0).2
    have c : dx (4 : K) = 0 := dx.map_natCast 4
    have h := congrArg dx hy
    simp [Derivation.leibniz, Derivation.leibniz_pow, dx_t, dx_x, c, smul_eq_mul] at h
    linear_combination h / 2
  have du : dt y⁻¹ = -(x + t) / y ^ 3 := by
    rw [Derivation.leibniz_inv, smul_eq_mul, dt_y]
    field_simp
  have ddu : dt (dt y⁻¹) = (3 * (x + t) ^ 2 - y ^ 2) / y ^ 5 := by
    rw [du, Derivation.leibniz_div]
    simp [Derivation.leibniz_pow, dt_y, dt_t, dt_x, smul_eq_mul]
    field_simp
    ring
  let g := 192 * x ^ 3 + 48 * x ^ 2 + 24 * t * x + 2 * x + t - 6 * t ^ 2
  have dg : dx (primitiveNumerator t x) = g := by
    have c₁ : dx (48 : K) = 0 := dx.map_natCast 48
    have c₂ : dx (16 : K) = 0 := dx.map_natCast 16
    have c₃ : dx (12 : K) = 0 := dx.map_natCast 12
    have c₄ : dx (6 : K) = 0 := dx.map_natCast 6
    simp [primitiveNumerator, g, c₁, c₂, c₃, c₄, Derivation.leibniz, Derivation.leibniz_pow,
      dx_x, dx_t, smul_eq_mul]
    ring
  have dprim : dx (primitiveNumerator t x / y ^ 3) =
      (g * y ^ 2 - 3 * primitiveNumerator t x * (6 * x ^ 2 + x + t)) / y ^ 5 := by
    rw [Derivation.leibniz_div, dg]
    simp [Derivation.leibniz_pow, dx_y, smul_eq_mul]
    field_simp
  rw [picardFuchs, ddu, du, dprim]
  calc
    _ = (t * (1 - 27 * t) * (3 * (x + t) ^ 2 - y ^ 2) -
        (1 - 54 * t) * (x + t) * y ^ 2 - 6 * (y ^ 2) ^ 2) / y ^ 5 := by
          field_simp
          ring
    _ = _ := by rw [hy]; dsimp [g, primitiveNumerator]; ring


abbrev Plane := MvPolynomial (Fin 2) ℚ
abbrev PlaneField := FractionRing Plane
abbrev Closure := AlgebraicClosure PlaneField

open RelativePeriodAlgebra
attribute [local instance 2000] Ring.toIntAlgebra

local instance : Algebra.FormallyEtale Plane PlaneField :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Plane)
local instance : Algebra.FormallyEtale PlaneField Closure :=
  Algebra.FormallyEtale.of_isSeparable _ _

/-- The two independent generic coordinates, in an algebraic closure of ℚ(t,x). -/
def coordinate (i : Fin 2) : Closure :=
  algebraMap PlaneField Closure (algebraMap Plane PlaneField (MvPolynomial.X i))

/-- The coordinateDerivative derivatives on ℚ(t,x), extended by separability. -/
def coordinateDerivative (i : Fin 2) : Derivation ℤ Closure Closure :=
  liftEtale Closure (liftEtale PlaneField ((MvPolynomial.pderiv i : Derivation ℚ Plane Plane).restrictScalars ℤ))

theorem partial_coordinate (i j : Fin 2) :
    coordinateDerivative i (coordinate j) = if i = j then 1 else 0 := by
  unfold coordinateDerivative coordinate
  rw [liftEtale_algebraMap, liftEtale_algebraMap]
  change algebraMap PlaneField Closure (algebraMap Plane PlaneField
    (MvPolynomial.pderiv i (MvPolynomial.X j))) = _
  simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, eq_comm]

private theorem radicand_ne_zero :
    4 * coordinate 1 ^ 3 + (coordinate 1 + coordinate 0) ^ 2 ≠ 0 := by
  let f : Plane := 4 * MvPolynomial.X 1 ^ 3 + (MvPolynomial.X 1 + MvPolynomial.X 0) ^ 2
  have hf : f ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) h
    norm_num [f] at e
  have h₁ := (map_ne_zero_iff (algebraMap Plane PlaneField) (IsFractionRing.injective Plane PlaneField)).2 hf
  have h₂ := (map_ne_zero_iff (algebraMap PlaneField Closure) (algebraMap PlaneField Closure).injective).2 h₁
  simpa only [f, coordinate, map_add, map_mul, map_pow, map_ofNat] using h₂

private theorem has_branch : ∃ y : Closure,
    y ^ 2 = 4 * coordinate 1 ^ 3 + (coordinate 1 + coordinate 0) ^ 2 ∧ y ≠ 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (4 * coordinate 1 ^ 3 + (coordinate 1 + coordinate 0) ^ 2)
    (by decide : 0 < 2)
  refine ⟨y,hy,fun h ↦ radicand_ne_zero ?_⟩
  rw [← hy, h]
  norm_num

/-- The certificate on the generic algebraic branch. The two derivations extend
the coordinate derivatives on ℚ(t,x); the chosen root lies over that field. -/
theorem generic_exact_differential :
    ∃ y : Closure, y ^ 2 = 4 * coordinate 1 ^ 3 + (coordinate 1 + coordinate 0) ^ 2 ∧
      y ≠ 0 ∧ picardFuchs (coordinate 0) (coordinateDerivative 0) y⁻¹ =
        coordinateDerivative 1 (primitiveNumerator (coordinate 0) (coordinate 1) / y ^ 3) := by
  obtain ⟨y,hy,hz⟩ := has_branch
  exact ⟨y,hy,hz, picardFuchs_exact _ _ hy hz
    (by simp [partial_coordinate]) (by simp [partial_coordinate])
    (by simp [partial_coordinate]) (by simp [partial_coordinate])⟩

abbrev Inner := ℚ⟦X⟧
abbrev Surface := Inner⟦X⟧
private def vPow (d : ℕ) : Inner :=
  rescale (-1 : ℚ) ((invOneSubPow ℚ d).val)

private theorem v_pow (d : ℕ) : vPow 1 ^ d = vPow d := by
  induction d with
  | zero => simp [vPow, invOneSubPow_zero]
  | succ d ih =>
    rw [pow_succ, ih]
    simp only [vPow, invOneSubPow_add, Units.val_mul, map_mul]

private theorem v_unit : (1 + X : Inner) * vPow 1 = 1 := by
  have h := (invOneSubPow ℚ 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  simpa [vPow] using congrArg (rescale (-1 : ℚ)) h

private def rawBranch (s : Inner) : Surface :=
  rescale (-(vPow 1 ^ 2)) (PowerSeries.map (C : ℚ →+* Inner) s)

/-- In independent variables x and u=t/x, the relative invariant differential
is the constant-term kernel times dx/x. -/
private def branch (s : Inner) : Surface := C (vPow 1) * rawBranch s

private theorem branch_quadratic (s : Inner) (hs : (1 - 4 * X) * s ^ 2 = 1) :
    (C (1 + X : Inner) ^ 2 + 4 * X) * branch s ^ 2 = 1 := by
  have h := congrArg (rescale (-(vPow 1 ^ 2))) (congrArg (PowerSeries.map (C : ℚ →+* Inner)) hs)
  simp only [map_one, map_sub, map_mul, map_pow, map_ofNat, map_X, rescale_X] at h
  calc
    _ = ((C (1 + X : Inner) * C (vPow 1)) ^ 2 + 4 * C (vPow 1) ^ 2 * X) *
        rawBranch s ^ 2 := by unfold branch; ring
    _ = (1 - 4 * (C (-(vPow 1 ^ 2)) * X)) * rawBranch s ^ 2 := by
      rw [← map_mul, v_unit, map_one, map_neg, map_pow]
      ring
    _ = 1 := h

private theorem branch_diagonal (s : Inner) (cs : ∀ n, coeff n s = (n.centralBinom : ℚ)) (n : ℕ) :
    coeff n (coeff n (branch s)) = (n.centralBinom : ℚ) * ((2*n+n).choose (2*n) : ℚ) := by
  calc
    _ = coeff n (C (((-1 : ℚ) ^ n) * (n.centralBinom : ℚ)) * vPow (2*n+1)) := by
      rw [branch, coeff_C_mul, rawBranch, coeff_rescale, coeff_map, cs, ← v_pow (2*n+1),
        pow_add, pow_one, pow_mul]
      rw [neg_eq_neg_one_mul (vPow 1 ^ 2), mul_pow]
      simp only [map_mul, map_pow, map_neg, map_one]
      congr 1
      ring
    _ = _ := by
      simp only [coeff_C_mul, vPow, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose,
        coeff_mk]
      have h : (-1 : ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
      linear_combination n.centralBinom * ((2*n+n).choose (2*n) : ℚ) * h

private theorem factorial_identity (a : ℕ → ℚ) (a0 : a 0 = 1)
    (step : ∀ n : ℕ, ((n : ℚ) + 1)^2 * a (n+1) =
      3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * a n) (n : ℕ) :
    a n * (n.factorial : ℚ) ^ 3 = ((3*n).factorial : ℚ) := by
  induction n with
  | zero => simp [a0]
  | succ n ih =>
    rw [show 3*(n+1) = (3*n+2)+1 by omega, Nat.factorial_succ (3*n+2),
      Nat.factorial_succ (3*n+1), Nat.factorial_succ (3*n), Nat.factorial_succ n]
    push_cast
    linear_combination ((n : ℚ)+1) * (n.factorial : ℚ)^3 * step n +
      3 * ((n : ℚ)+1) * (3*(n:ℚ)+1) * (3*(n:ℚ)+2) * ih

private theorem diagonal_eq (a : ℕ → ℚ) (a0 : a 0 = 1)
    (step : ∀ n : ℕ, ((n : ℚ) + 1)^2 * a (n+1) =
      3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * a n) (n : ℕ) :
    (n.centralBinom : ℚ) * ((2*n+n).choose (2*n) : ℚ) = a n := by
  have h := factorial_identity a a0 step n
  apply mul_right_cancel₀ (show (n.factorial : ℚ)^3 ≠ 0 by positivity)
  rw [h, Nat.centralBinom]
  have h₁ := Nat.add_choose_mul_factorial_mul_factorial n n
  have h₂ := Nat.add_choose_mul_factorial_mul_factorial n (2*n)
  rw [show n+n=2*n by omega] at h₁
  rw [show n+2*n=2*n+n by omega, show 2*n+n=3*n by omega] at h₂
  rw [show 2*n+n=3*n by omega]
  have e₁ : ((2*n).choose n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
      ((2*n).factorial : ℚ) := by exact_mod_cast h₁
  have e₂ : ((3*n).choose (2*n) : ℚ) * (n.factorial : ℚ) * ((2*n).factorial : ℚ) =
      ((3*n).factorial : ℚ) := by exact_mod_cast h₂
  linear_combination ((3*n).choose (2*n) : ℚ) * (n.factorial : ℚ) * e₁ + e₂

private def theta (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative ℚ f

private theorem coeff_theta (f : ℚ⟦X⟧) (n : ℕ) : coeff n (theta f) = n * coeff n f := by
  cases n <;> simp [theta, coeff_derivative, mul_comm]

private theorem annihilates (a : ℕ → ℚ)
    (step : ∀ n : ℕ, ((n : ℚ) + 1)^2 * a (n+1) =
      3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * a n) :
    picardFuchs X (derivative ℚ) (PowerSeries.mk a) = 0 := by
  let f := PowerSeries.mk a
  have e : theta (theta f) =
      X * (C (27 : ℚ) * theta (theta f) + C (27 : ℚ) * theta f + C (6 : ℚ) * f) := by
    ext n
    cases n with
    | zero => simp [coeff_theta]
    | succ n =>
      rw [coeff_succ_X_mul]
      simp only [coeff_theta, map_add, coeff_C_mul, Nat.cast_succ, f, coeff_mk]
      linear_combination step n
  have hx : X * picardFuchs X (derivative ℚ) f = 0 := by
    simp only [theta, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_ofNat] at e
    unfold picardFuchs
    linear_combination e
  exact (mul_eq_zero.mp hx).resolve_left X_ne_zero

/-- The branch at the formal origin of the two-variable chart. -/
def periodKernel : Surface := branch CentralBinomialGeometry.seed

/-- The residue after setting u=t/x, calculated coefficient by coefficient. -/
def diagonal (f : Surface) : Inner := mk fun n ↦ coeff n (coeff n f)

theorem periodKernel_quadratic :
    (C (1 + X : Inner) ^ 2 + 4 * X) * periodKernel ^ 2 = 1 :=
  branch_quadratic _ CentralBinomialGeometry.seed_quadratic

private theorem step_rat (n : ℕ) :
    ((n : ℚ) + 1) ^ 2 * (alternating 3 (n+1) : ℚ) =
    3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * (alternating 3 n : ℚ) := by
  exact_mod_cast alternating_three_step n

/-- Every diagonal coefficient of the algebraic kernel is Dixon's signed sum. -/
theorem diagonal_periodKernel :
    diagonal periodKernel = mk (fun n ↦ (alternating 3 n : ℚ)) := by
  ext n
  simp only [diagonal, coeff_mk, periodKernel]
  rw [branch_diagonal _ (fun k ↦ by simp [CentralBinomialGeometry.seed])]
  exact diagonal_eq (fun k ↦ (alternating 3 k : ℚ)) (by simp) step_rat n

theorem periodKernel_normalized : coeff 0 (coeff 0 periodKernel) = 1 := by
  simpa [diagonal] using congrArg (coeff 0) diagonal_periodKernel

/-- The scalar equation for the same residue as in the geometric certificate. -/
theorem periodKernel_picardFuchs :
    picardFuchs X (derivative ℚ) (diagonal periodKernel) = 0 := by
  rw [diagonal_periodKernel]
  exact annihilates _ step_rat

/-- The kernel is the coefficient of the invariant differential dx/(2y+x+t)
relative to dx/x on an actual formal point of the elliptic family (t=xu). -/
theorem periodKernel_on_curve :
    let t := (X : Surface) * C (X : Inner)
    ∃ y : Surface, (curve t).toAffine.Equation X y ∧ (2 * y + X + t) * periodKernel = X := by
  intro t
  let b := C (1 + X : Inner) ^ 2 + 4 * (X : Surface)
  let Y := X * b * periodKernel
  have hb : b * periodKernel ^ 2 = 1 := periodKernel_quadratic
  have hk : Y * periodKernel = X := by
    dsimp [Y]
    linear_combination (X : Surface) * hb
  have hy : Y ^ 2 = 4 * X ^ 3 + (X + t) ^ 2 := by
    calc
      _ = X ^ 2 * b * (b * periodKernel ^ 2) := by dsimp [Y]; ring
      _ = _ := by rw [hb]; dsimp [b, t]; rw [map_add, map_one]; ring
  let h := algebraMap ℚ Surface (1/2)
  have hh : 2 * h = 1 := by
    change 2 * algebraMap ℚ Surface (1 / 2) = 1
    rw [← map_ofNat (algebraMap ℚ Surface) 2, ← map_mul]
    norm_num
  let y := h * (Y - X - t)
  have hY : 2 * y + X + t = Y := by
    dsimp [y]
    linear_combination (Y - X - t) * hh
  refine ⟨y, ?_, hY ▸ hk⟩
  apply ((curve t).toAffine.equation_iff _ _).2
  simp only [curve, one_mul, zero_mul, add_zero]
  have htwo : (2 : Surface) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hh
    exact zero_ne_one hh
  apply mul_left_cancel₀ (pow_ne_zero 2 htwo)
  calc
    _ = Y ^ 2 - (X + t) ^ 2 := by rw [← hY]; ring
    _ = _ := by rw [hy]; ring

open Filter FactorCriterion in
private theorem cubic_tail_of_minimal {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating 3 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating 3 n : ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n : ℂ))) : ∃ N, CubicSolutionFrom N u := by
  have hd := hm.unique (alternating_three_least_order (K := ℂ))
  subst d
  have hl' : Q 1 ≠ 0 := hl
  have hreg : ∀ᶠ n : ℕ in atTop, RatFunc.eval (RingHom.id ℂ) (n : ℂ) (Q 1) ≠ 0 := by
    filter_upwards [ArithmeticTransfer.eventually_eval_ne_zero (RatFunc.num_ne_zero hl'),
      ArithmeticTransfer.eventually_eval_ne_zero (Q 1).denom_ne_zero] with n ha hb
    exact div_ne_zero ha hb
  apply eventually_atTop.mp
  filter_upwards [hf, hu, hreg] with n ha hb hq
  let q := fun j : Fin 2 ↦ RatFunc.eval (RingHom.id ℂ) (n : ℂ) (Q j)
  have pair (v : ℕ → ℂ) (hv : applyOp Q v n = 0) : q 0 * v n + q 1 * v (n+1) = 0 := by
    change (∑ j : Fin 2, q j * v (n+j.val)) = 0 at hv
    rw [Fin.sum_univ_two] at hv
    exact hv
  change q 1 ≠ 0 at hq
  have hA := pair _ ha
  have hB := pair _ hb
  have detC : (u (n+1) : ℂ) * (alternating 3 n : ℂ) = (u n : ℂ) * (alternating 3 (n+1) : ℂ) := by
    apply mul_left_cancel₀ hq
    linear_combination (alternating 3 n : ℂ) * hB - (u n : ℂ) * hA
  have det : u (n+1) * (alternating 3 n : ℚ) = u n * (alternating 3 (n+1) : ℚ) := by exact_mod_cast detC
  have hs : ((n : ℚ) + 1) ^ 2 * (alternating 3 (n+1) : ℚ) =
    3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * (alternating 3 n : ℚ) := by
    exact_mod_cast alternating_three_step n
  apply mul_right_cancel₀ (show (alternating 3 n : ℚ) ≠ 0 by exact_mod_cast (alternating_three_pos n).ne')
  linear_combination ((n : ℚ) + 1) ^ 2 * det + u n * hs

open Filter FactorCriterion in
/-- A polynomial and a scalar multiple of this elliptic residue give the
whole series of every rational representative for a least cubic recurrence. -/
theorem minimal_alternating_three_period {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating 3 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating 3 n : ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ (p : Polynomial ℚ) (c : ℚ),
      mk u = (p : Inner) + C c * diagonal periodKernel := by
  obtain ⟨N,hN⟩ := cubic_tail_of_minimal Q hl hm hf u hu
  obtain ⟨c,tail,_⟩ := cubic_solution_scalar hN
  let f := mk u - C c * diagonal periodKernel
  let p := trunc N f
  have hp : (p : Inner) = f := by
    ext n
    simp only [p, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · simp [f, diagonal_periodKernel, tail n (Nat.le_of_not_gt hn)]
  exact ⟨p, c, by rw [hp]; simp [f]⟩

end
end BinomialPowerSums.DixonElliptic
