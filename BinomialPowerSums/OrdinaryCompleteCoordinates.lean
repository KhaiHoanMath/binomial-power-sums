import BinomialPowerSums.OrdinaryCompleteTangent

/-!
# Adjoining rational functions of fresh ordinary exponents

The base may contain every ordinary row outside the selected exponents,
including infinitely many repeated indices. It need not be given with
any algebraic independence proof. For each selected exponent we may
adjoin a nonconstant rational expression in its normalized rows.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PrimeJet HarmonicDigits AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

variable {σ : Type*}

/-- One nonzero direction per new coordinate suffices, provided that
it kills the base and all the other new coordinates. -/
theorem independent_over_constants (A : Subalgebra K L) (e : σ → Exponent) (x : σ → L)
    (hA : ∀ i, A ≤ (constants (e i)).toSubalgebra)
    (hm : ∀ i, ∃ u, Tangent (e i) (x i) u ∧ u ≠ 0)
    (hc : ∀ i j, i ≠ j → x j ∈ constants (e i)) : AlgebraicIndependent A x := by
  classical
  have hind (s : Finset σ) : AlgebraicIndepOn A x (s : Set σ) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [coe_empty]
      exact algebraicIndependent_empty_type_iff.mpr (fun _ _ h ↦ Subtype.ext h)
    | insert i s hi ih =>
      rw [coe_insert]
      apply ih.insert
      obtain ⟨u,hu,hne⟩ := hm i
      let B := Algebra.adjoin A (x '' (s : Set σ))
      have hB : B.restrictScalars K ≤ (constants (e i)).toSubalgebra := by
        intro y hy
        change y ∈ B at hy
        induction hy using Algebra.adjoin_induction with
        | mem z hz =>
          obtain ⟨j,hj,rfl⟩ := hz
          exact hc i j (by rintro rfl; exact hi hj)
        | algebraMap a => exact hA i a.property
        | add _ _ _ _ hz hw => exact add_mem hz hw
        | mul _ _ _ _ hz hw => exact mul_mem hz hw
      exact Transcendental.of_tower_top_of_subalgebra_le hB (hu.transcendental hne)
  refine algebraicIndependent_of_finite_type fun s hs ↦ ?_
  simpa only [Set.Finite.coe_toFinset] using hind hs.toFinset

theorem rationalLift_ne_zero {f : ℚ⟦X⟧} (hf : f ≠ 0) : rationalLift f ≠ 0 := by
  intro h
  have he : liftQ f = 0 := by
    apply IsFractionRing.injective ℂ⟦X⟧ L
    rw [map_zero]
    exact h
  apply hf
  ext n
  simpa using congrArg (PowerSeries.coeff n) he

theorem coordinate_moving (r : Exponent) {f g : ℚ⟦X⟧}
    (hf : f ∈ Algebra.adjoin ℚ (Set.range (ratio r.val)))
    (hg : g ∈ Algebra.adjoin ℚ (Set.range (ratio r.val)))
    (hd : g ≠ 0) (hne : ∀ q : ℚ, f ≠ q • g) :
    ∃ u, Tangent r (rationalLift f / rationalLift g) u ∧ u ≠ 0 := by
  have ht := (PolynomialTangent.individual (r:=r) r hf).tangent.div
    (PolynomialTangent.individual (r:=r) r hg).tangent (rationalLift_ne_zero hd)
  rw [if_pos rfl,if_pos rfl] at ht
  refine ⟨_,ht,div_ne_zero ?_ (pow_ne_zero _ (rationalLift_ne_zero hd))⟩
  simpa only [slope,map_sub,map_mul,mul_comm] using rationalLift_ne_zero (slope_ne hd hne)

theorem coordinate_fixed {r s : Exponent} (hrs : r ≠ s) {f : ℚ⟦X⟧}
    (hf : f ∈ Algebra.adjoin ℚ (Set.range (ratio s.val))) : rationalLift f ∈ constants r := by
  have ht := (PolynomialTangent.individual (r:=r) s hf).tangent
  rw [if_neg hrs] at ht
  exact ht

/-- The base field is only constrained by the vanishing of the chosen
directions. In particular, the elements of the base may use arbitrary
repetitions of all indices at all other exponents. -/
theorem coordinates_over (A : Subalgebra K L) (e : σ → Exponent) (he : Function.Injective e)
    (hA : ∀ i, A ≤ (constants (e i)).toSubalgebra) (f g : σ → ℚ⟦X⟧)
    (hf : ∀ i, f i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i).val)))
    (hg : ∀ i, g i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i).val)))
    (hd : ∀ i, g i ≠ 0) (hne : ∀ i, ∀ q : ℚ, f i ≠ q • g i) :
    AlgebraicIndependent A (fun i ↦ rationalLift (f i) / rationalLift (g i)) := by
  refine independent_over_constants A e _ hA
    (fun i ↦ coordinate_moving (e i) (hf i) (hg i) (hd i) (hne i)) ?_
  intro i j hij
  exact div_mem (coordinate_fixed (he.ne hij) (hf j)) (coordinate_fixed (he.ne hij) (hg j))

end
end BinomialPowerSums.Coincident.DigitTangent
