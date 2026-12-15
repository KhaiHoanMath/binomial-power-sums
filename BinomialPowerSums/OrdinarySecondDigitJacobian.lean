import BinomialPowerSums.OrdinarySecondDigitPolynomial

/-!
# Separate Jacobian identities in every prime weight

The variables can be indexed by any finite type. Their labels need
only specify the exponent and the positive companion index. Repeated
indices and repeated exponents are allowed.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset MvPolynomial
open scoped PowerSeries
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ]
variable {e : ι → ℕ} {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {t : σ → ι → ℚ⟦X⟧}

/-- For an arbitrary relation, each weighted homogeneous component is
a relation with vanishing directional derivative in every label. -/
theorem polynomial_relation (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (h : ∀ j, Law e (w j) (x j) (t j)) (P : MvPolynomial σ ℚ)
    (hP : aeval x P = 0) (d : ℕ) :
    aeval x (weightedHomogeneousComponent w d P) = 0 ∧
      direction x t (weightedHomogeneousComponent w d P) = 0 := by
  classical
  have hz : aeval x (weightedHomogeneousComponent w d P) = 0 := by
    let m := fun k : P.support ↦ monomial k.val (P.coeff k.val)
    have hsum : ∑ k : P.support, aeval x (m k) = 0 := by
      rw [← map_sum,← Finset.attach_eq_univ]
      dsimp only [m]
      rw [Finset.sum_attach P.support (fun x ↦ monomial x (coeff x P)),P.as_sum.symm,hP]
    have htop := weight_zero (fun k : P.support ↦ Finsupp.weight w k.val)
      (fun k ↦ aeval x (m k)) (fun k ↦ direction x t (m k))
      (fun k ↦ monomial_law h _ _) hsum d
    rw [weightedHomogeneousComponent_apply,map_sum,Finset.sum_filter,← Finset.sum_attach,
      Finset.attach_eq_univ]
    exact htop
  have hd := homogeneous_law h (weightedHomogeneousComponent w d P)
    (weightedHomogeneousComponent_isWeightedHomogeneous d P)
  rw [hz] at hd
  exact ⟨hz,hd.zero_tangent he hr⟩

end
end BinomialPowerSums.Coincident.DigitTangent
