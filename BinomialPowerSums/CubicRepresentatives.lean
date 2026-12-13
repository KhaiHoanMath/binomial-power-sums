import BinomialPowerSums.FranelSeedOrder
import BinomialPowerSums.FranelTraceEquation
import BinomialPowerSums.InhomogeneousConsequences
import BinomialPowerSums.MiddleConstituent

/-! # Exact differential orders of representatives in the two cubic families

Both seed equations have self-adjoint form with a simple zero of the
leading polynomial at the origin. A formal solution is determined by
its constant term. The rational-output formula therefore detects every
nonzero finite change to a scalar multiple of a seed.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation PowerSeries
open scoped PowerSeries RatFunc Classical Polynomial
noncomputable section

local notation "D" => PowerSeries.derivative ℚ

private theorem self_adjoint_equation (K R : ℚ[X]) (hk : K ≠ 0) :
    ∃ P : Fin (2+1) → RatFunc ℚ, P (Fin.last 2) ≠ 0 ∧ ∀ v : Series,
      RationalOperatorAnnihilates P v ↔ D ((K : Series) * D v) = (R : Series) * v := by
  let A : Fin (2+1) → ℚ[X] := ![-R,K.derivative,K]
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  refine ⟨fun i ↦ φ (A i), (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr hk, ?_⟩
  intro v
  rw [rationalOperatorAnnihilates_iff_of_clear _ 1 A one_ne_zero
    (fun i ↦ by rw [map_one, one_mul]), Fin.sum_univ_three]
  change ((-R : ℚ[X]) : Series) * v + (K.derivative : Series) * D v +
    (K : Series) * D (D v) = 0 ↔ _
  rw [Polynomial.coe_neg, Derivation.leibniz, derivative_coe, smul_eq_mul, smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

/-- The scalar criterion from a simple zero of a self-adjoint equation. -/
theorem InhomogeneousFormula.self_adjoint_cases {f g : Series} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ} (h : InhomogeneousFormula f g μ L z)
    (h2 : IsLeast {d | HasRationalOrderAtMost d f} 2) (hf : constantCoeff f = 1)
    (K R : ℚ[X]) (hk : constantCoeff (K : Series) = 0) (hk' : coeff 1 (K : Series) ≠ 0)
    (he : D ((K : Series) * D f) = (R : Series) * f) :
    μ = 2 ∧ (z = 0 ↔ g = C (constantCoeff g) * f) ∧
    IsLeast {n | HasRationalOrderAtMost n g} (if g = C (constantCoeff g) * f then 2 else 3) := by
  have hμ : μ = 2 := h.seedOrder.unique h2
  have hK : K ≠ 0 := by rintro rfl; simp at hk'
  obtain ⟨P,hP,hiff⟩ := self_adjoint_equation K R hK
  have hs (c : ℚ) : D ((K : Series) * D (C c * f)) = (R : Series) * (C c * f) := by
    rw [Derivation.leibniz D (C c) f, derivative_C, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, mul_left_comm, Derivation.leibniz, derivative_C,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, he, mul_left_comm]
  have hz : z = 0 ↔ g = C (constantCoeff g) * f := by
    constructor
    · intro h0
      have hg := (hiff g).mp ((h.annihilates_iff_of_zero h0 P).mpr ((hiff f).mpr he))
      apply sub_eq_zero.mp
      refine Franel.self_adjoint_zero_of_constant_zero _ (R : Series) _ hk hk' (by simp [hf]) ?_
      rw [map_sub D g, mul_sub, map_sub, hg, hs, mul_sub]
    · intro hg
      by_contra hn
      have ha : RationalOperatorAnnihilates P g := by
        rw [hg, hiff]
        exact hs _
      have hb : μ + 1 ≤ 2 := (h.inhomogeneous hn).1.2 ⟨P,⟨Fin.last 2,hP⟩,ha⟩
      omega
  refine ⟨hμ,hz,?_⟩
  split_ifs with hh
  · simpa [hμ] using (h.homogeneous (hz.mpr hh)).1
  · simpa [hμ] using (h.inhomogeneous (mt hz.mp hh)).1

/-- Proposition 11.1 for ordinary cubes, with arbitrary initial perturbations. -/
theorem InhomogeneousFormula.franel_cases {g : Series} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula Franel.primarySeries g μ L z) :
    μ = 2 ∧ (z = 0 ↔ g = C (constantCoeff g) * Franel.primarySeries) ∧
    IsLeast {n | HasRationalOrderAtMost n g}
      (if g = C (constantCoeff g) * Franel.primarySeries then 2 else 3) := by
  let x := Polynomial.X (R := ℚ)
  apply h.self_adjoint_cases Franel.cubic_seed_least_differential_order
    (by simp [Franel.primarySeries]) (x * ((1+x)*(1-Polynomial.C 8*x)))
    (Polynomial.C 2+Polynomial.C 8*x)
  · simp [x]
  · simp [x, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  · simp only [x, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X, map_ofNat PowerSeries.C]
    exact Franel.primary_self_adjoint

/-- Proposition 11.1 for alternating cubes, with arbitrary initial perturbations. -/
theorem InhomogeneousFormula.dixon_cases {g : Series} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ)) g μ L z) :
    μ = 2 ∧ (z = 0 ↔ g = C (constantCoeff g) *
      (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ))) ∧
    IsLeast {n | HasRationalOrderAtMost n g} (if g = C (constantCoeff g) *
      (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ)) then 2 else 3) := by
  let x := Polynomial.X (R := ℚ)
  apply h.self_adjoint_cases DixonElliptic.least_rational_order_two
    (by simp) (x * (1-Polynomial.C 27*x)) (Polynomial.C 6)
  · simp [x]
  · simp [x, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  · have hp := DixonElliptic.periodKernel_picardFuchs
    rw [DixonElliptic.diagonal_periodKernel, DixonElliptic.picardFuchs] at hp
    simp only [x, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_sub,
      Polynomial.coe_C, Polynomial.coe_X, Derivation.leibniz, smul_eq_mul, derivative_X,
      map_sub, Derivation.map_one_eq_zero, derivative_C]
    simp only [map_ofNat PowerSeries.C]
    linear_combination hp

end
end BinomialPowerSums.DifferentialBound
