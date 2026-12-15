import BinomialPowerSums.OrdinarySecondDigitJacobian

/-!
# Separate differentiation of a polynomial identity

For one chosen exponent, differentiate the normalized companion series
at that exponent and freeze the rest. The resulting sum vanishes for
every rational polynomial relation. The proof applies the second-digit
identity on each homogeneous component.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open MvPolynomial Finset
open scoped PowerSeries
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ]
variable {e : ι → ℕ} {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {t : σ → ι → ℚ⟦X⟧}

theorem direction_zero (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (h : ∀ j, Law e (w j) (x j) (t j)) (P : MvPolynomial σ ℚ)
    (hP : aeval x P = 0) : direction x t P = 0 := by
  classical
  let s := P.support.image (Finsupp.weight w)
  have hs : ∑ d ∈ s, weightedHomogeneousComponent w d P = P := by
    ext1 m
    rw [coeff_sum]
    simp only [coeff_weightedHomogeneousComponent]
    by_cases hm : coeff m P = 0
    · simp [hm]
    · have hm' : Finsupp.weight w m ∈ s :=
        mem_image_of_mem _ (mem_support_iff.mpr hm)
      simp [hm']
  have hd (d : ℕ) := (polynomial_relation he hr h P hP d).2
  funext i
  rw [← hs]
  have hsum : ∑ d ∈ s, direction x t (weightedHomogeneousComponent w d P) i = 0 := by
    simp [hd]
  simp only [direction,map_sum,Finset.sum_mul] at hsum ⊢
  rw [sum_comm]
  exact hsum

/-- Quotient by the seed in actual exponent and companion notation. -/
def ratio (r j : ℕ) : ℚ⟦X⟧ := quotient r (2*j)

theorem separate [DecidableEq ι] (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (label : σ → ι) (j : σ → ℕ) (P : MvPolynomial σ ℚ)
    (hP : aeval (fun k ↦ ratio (e (label k)) (j k)) P = 0) (i : ι) :
    ∑ k with label k = i,
      aeval (fun k ↦ ratio (e (label k)) (j k)) (pderiv k P) *
        AperyConstants.euler (ratio (e (label k)) (j k)) = 0 := by
  have hh := direction_zero he hr (fun k ↦ Law.quotient (label k)
    (show 2 ≤ e (label k) by have := hr (label k); omega) (2*j k)) P hP
  have hv := congrFun hh i
  rw [sum_filter]
  simpa only [direction,ratio,Pi.zero_apply,mul_ite,mul_zero,eq_comm] using hv

end
end BinomialPowerSums.Coincident.DigitTangent
