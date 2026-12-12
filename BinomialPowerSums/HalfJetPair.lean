import BinomialPowerSums.HalfEuler
import BinomialPowerSums.HalfIndependence

/-! # The first two jets of the degree-two alternating companion

The two half-prime directions both vanish to order one. The Euler
derivative separates them, so the companion and its derivative are
independent over the field of all seed derivatives.
-/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries PrimeJet CompanionJets Companions AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private abbrev E := field seeds
private abbrev incl := algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)

private theorem X_mem : incl X ∈ E := by
  have h := E.algebraMap_mem (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ))
  change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) ∈ E at h
  rw [← RatFunc.coe_coe, Polynomial.coe_X] at h
  exact h

/-- A simple zero in each direction gives two independent jets. -/
theorem independent_jets_of_directions (u : ℕ → ℚ) {a b : ℚ⟦X⟧}
    (h : Directions (mk u) (X*a) (X*b))
    (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (ht : Transcendental (field seeds) (series u)) :
    AlgebraicIndependent (field seeds) (fun k : Fin 2 ↦ jet u k.val) := by
  rw [← lift_mk] at ht
  have hi := independent_of_det h h.euler (euler_det ha hb) ht
  apply independent_of_mem_adjoin hi
  let A := Algebra.adjoin E (Set.range (fun k : Fin 2 ↦ jet u k.val))
  have hj (i : Fin 2) : jet u i.val ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  intro i
  fin_cases i
  · change incl (liftQ (mk u)) ∈ A
    rw [show incl (liftQ (mk u)) = jet u 0 from lift_derivatives u 0]
    exact hj 0
  · change incl (liftQ (euler (mk u))) ∈ A
    rw [euler,map_mul,show liftQ X = X from by simp [liftQ],map_mul,
      show incl (liftQ (derivative ℚ (mk u))) = jet u 1 from lift_derivatives u 1]
    exact A.mul_mem (A.algebraMap_mem (⟨_,X_mem⟩ : E)) (hj 1)

/-- Uniformly for every alternating exponent at least four, the
degree-two companion and its first derivative are algebraically
independent over all derivatives of all seeds of both families. -/
theorem alternating_jets (s : ℕ) (hs : 3 ≤ s) :
    AlgebraicIndependent (field seeds)
      (fun k : Fin 2 ↦ jet (alternatingCompanion (s+1) 1) k.val) := by
  have h := alternating_directions s hs
  rw [mul_left_comm (C (halfScale s)) X,mul_left_comm (C (residual s)) X] at h
  apply independent_jets_of_directions _ h
  · have hc : 0 < halfScale s := by
      rw [halfScale,half_coefficient_one]
      have : (2:ℚ) < s := by exact_mod_cast (show 2 < s by omega)
      exact div_pos (mul_pos (by positivity) (sub_pos.mpr this)) (by decide)
    rw [map_mul,constantCoeff_C,H_zero]
    exact mul_ne_zero hc.ne' (mul_ne_zero (by norm_num) (by positivity))
  · have hc : 0 < residual s := odd_residual_pos s hs
    rw [map_mul,constantCoeff_C,F_zero,mul_one]
    exact hc.ne'
  · obtain ⟨k,rfl⟩ : ∃ k, s=k+3 := ⟨s-3,by omega⟩
    let i : Fin (Label.alternating (k+1)).width := ⟨1,by simp only [Label.width]; omega⟩
    exact (companion_row _ i).transcendental (show 0 < i.val from Nat.zero_lt_succ 0)
      Set.subset_union_left

end
end BinomialPowerSums.HalfBlocks
