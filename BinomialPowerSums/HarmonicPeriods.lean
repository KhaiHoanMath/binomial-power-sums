import BinomialPowerSums.DeformationCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Rational cube integrals in the deformation coefficients -/

namespace BinomialPowerSums.HarmonicPeriods

open Companions MeasureTheory Set Finset MvPolynomial

noncomputable section

/-- The chain of integration for a harmonic number of weight `q`. -/
def cube (q : ℕ) : Set (Fin q → ℝ) := univ.pi (fun _ ↦ Icc 0 1)

private theorem compact_cube (q : ℕ) : IsCompact (cube q) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

/-- A monomial in the product of independent unit-interval coordinates. -/
theorem integral_product_pow (q e : ℕ) :
    (∫ x in cube q, (∏ i, x i)^e) = ((e+1:ℝ)⁻¹)^q := by
  have h : (∫ x in Icc (0:ℝ) 1, x^e) = (e+1:ℝ)⁻¹ := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num),integral_pow]
    simp
  rw [cube,volume_pi,Measure.restrict_pi_pi]
  simp_rw [← Finset.prod_pow]
  simpa [h] using integral_fintype_prod_eq_pow (ι := Fin q)
    (μ := volume.restrict (Icc (0:ℝ) 1)) (fun x : ℝ ↦ x^e)

/-- The polynomial extension of the harmonic integrand across its removable
singularity at the corner of the cube. -/
def kernel (q a : ℕ) (x : Fin q → ℝ) : ℝ := ∑ e ∈ range a, (∏ i, x i)^e

/-- The generalized harmonic number is a period of a polynomial over the unit cube. -/
theorem integral_kernel (q a : ℕ) :
    (∫ x in cube q, kernel q a x) = (harmonicPower q a : ℝ) := by
  unfold kernel harmonicPower reciprocalWeight
  rw [integral_finsetSum]
  · simp [integral_product_pow]
  · intro e _
    exact (show Continuous (fun x : Fin q → ℝ ↦ (∏ i, x i)^e) by fun_prop).continuousOn.integrableOn_compact (compact_cube q)

/-- The rational expression in the harmonic-period identity has the same
integral on the closed cube as its polynomial extension. -/
theorem integral_rational_kernel (q a : ℕ) (hq : 0 < q) :
    (∫ x in cube q, (1 - (∏ i, x i)^a) / (1 - ∏ i, x i)) = (harmonicPower q a : ℝ) := by
  let U : Set (Fin q → ℝ) := Set.univ.pi (fun _ ↦ Ioo 0 1)
  have he : U =ᵐ[volume] cube q := Measure.pi_Ioo_ae_eq_pi_Icc
  rw [← integral_kernel, setIntegral_congr_set he.symm, setIntegral_congr_set (f := kernel q a) he.symm]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  intro x hx
  have hlt : ∏ i, x i < 1 := by
    have h := Finset.prod_lt_prod_of_nonempty (s := (Finset.univ : Finset (Fin q)))
      (g := fun _ ↦ (1:ℝ)) (fun i _ ↦ (hx i (Set.mem_univ i)).1) (fun i _ ↦ (hx i (Set.mem_univ i)).2)
      ⟨⟨0,hq⟩,Finset.mem_univ _⟩
    simpa using h
  exact (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mpr (geom_sum_mul_neg _ _).symm

/-- The harmonic input tagged by side and by degree minus one. -/
def harmonicInput (a b : ℕ) (v : Bool × ℕ) : ℚ := harmonicPower (v.2+1) (if v.1 then b else a)

/-- In every Taylor degree there is one rational polynomial, independent of
the row and column, expressing the deformed coefficient in harmonic periods.
Its monomials all have total harmonic weight equal to the Taylor degree. -/
theorem exists_deformation_polynomial (r d : ℕ) :
    ∃ P : MvPolynomial (Bool × ℕ) ℚ, IsWeightedHomogeneous (fun v : Bool × ℕ ↦ v.2+1) P d ∧
      ∀ a b, eval (harmonicInput a b) P = deformationCoeff r a b d := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => exact ⟨1, isWeightedHomogeneous_one ℚ _, by simp⟩
    | succ d =>
      choose P hp he using fun i : Fin (d+1) ↦ ih (d-i.val) (by omega)
      let L (i : Fin (d+1)) : MvPolynomial (Bool × ℕ) ℚ :=
        X (false,i.val) + C ((-1:ℚ)^(i.val+1)) * X (true,i.val)
      refine ⟨C ((r:ℚ)/(d+1)) * ∑ i, P i * L i, ?_, ?_⟩
      · apply IsWeightedHomogeneous.C_mul
        apply IsWeightedHomogeneous.sum
        intro i _
        have hL : IsWeightedHomogeneous (fun v : Bool × ℕ ↦ v.2+1) (L i) (i.val+1) :=
          (isWeightedHomogeneous_X ℚ _ (false,i.val)).add ((isWeightedHomogeneous_X ℚ _ (true,i.val)).C_mul _)
        simpa only [show d-i.val+(i.val+1)=d+1 by omega] using (hp i).mul hL
      · intro a b
        simp only [map_mul, eval_C, map_sum, L, map_add, eval_X, he, harmonicInput, Bool.false_eq_true,
          if_false, if_true]
        have h := deformationCoeff_succ r a b d
        rw [← Fin.sum_univ_eq_sum_range] at h
        have hn : (d+1:ℚ) ≠ 0 := by positivity
        field_simp
        linarith

end
end BinomialPowerSums.HarmonicPeriods
