import BinomialPowerSums.SeedMixtureIndicial
import BinomialPowerSums.SeedJetExtensions

/-!
# Unrestricted derivative pairs of every seed

Lucas descent makes an algebraic derivative quotient rational. The
lower derivative has nonzero constant coefficient, so a proportionality
can be made regular at zero. The indicial obstruction then applies.
One can retain one arbitrary jet of every other seed simultaneously.
-/

namespace BinomialPowerSums.SeedMixture

open DifferentialBound Polynomial CompanionJets LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

private theorem regular_fraction (x y : ℤ⟦X⟧) (hy : PowerSeries.constantCoeff y ≠ 0)
    (U V : ℤ[X]) (hU : U ≠ 0) (he : (U : ℤ⟦X⟧) * x = (V : ℤ⟦X⟧) * y) :
    ∃ A B : ℤ[X], A.coeff 0 ≠ 0 ∧ (A : ℤ⟦X⟧) * x = (B : ℤ⟦X⟧) * y := by
  induction n : U.natDegree using Nat.strong_induction_on generalizing U V with
  | h n ih =>
    by_cases h0 : U.coeff 0 = 0
    · have h := congrArg PowerSeries.constantCoeff he
      rw [map_mul,map_mul,constantCoeff_coe,constantCoeff_coe,h0,zero_mul] at h
      obtain ⟨A,rfl⟩ := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨B,rfl⟩ := Polynomial.X_dvd_iff.mpr ((mul_eq_zero.mp h.symm).resolve_right hy)
      have hA : A ≠ 0 := right_ne_zero_of_mul hU
      rw [natDegree_X_mul hA] at n
      rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,mul_assoc] at he
      exact ih _ (by omega : A.natDegree < _) A B hA
        (mul_left_cancel₀ (by simpa only [Polynomial.coe_X] using
          (PowerSeries.X_ne_zero (R := ℤ))) he) rfl
    · exact ⟨U,V,h0,he⟩

private theorem map_seed (f : Label) (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) ((PowerSeries.derivative ℤ)^[k] (seed f)) =
      (PowerSeries.derivative ℚ)^[k] (PowerSeries.mk (f.companion f.seedIndex)) := by
  induction k with
  | zero =>
    cases f <;> ext n <;> simp [seed,Label.companion,Label.seedIndex,
      Companions.ordinaryCompanion_zero,Companions.alternatingCompanion_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply',derivative_base_change,ih,Function.iterate_succ_apply']

private theorem double_root (f : Label) {d : ℕ} {Q : Fin (d+1) → ℚ[X]}
    (h : EulerEquation Q (f.companion f.seedIndex)) : X^2 ∣ Q 0 := by
  cases f with
  | ordinary s =>
    simp only [EulerEquation,Label.companion,Label.seedIndex,Companions.ordinaryCompanion_zero] at h
    exact (pow_dvd_pow X (by omega : 2 ≤ s+3-1)).trans
      (SeedSharp.ordinary_indicial (by omega : 2 ≤ s+3) h)
  | alternating s =>
    simp only [EulerEquation,Label.companion,Label.seedIndex,Companions.alternatingCompanion_zero] at h
    exact (pow_dvd_pow X (by omega : 2 ≤ s+3-1)).trans
      (SeedSharp.alternating_indicial (by omega : 2 ≤ s+3) h)

private theorem ratio_of_lt (f : Label) {k l : ℕ} (hkl : k < l) :
    Transcendental K
      (jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k) := by
  intro ha
  have ha' : IsAlgebraic K
      (complexSeries ((PowerSeries.derivative ℤ)^[l] (seed f)) /
        complexSeries ((PowerSeries.derivative ℤ)^[k] (seed f))) := by
    simpa only [complex_seed_derivative] using ha
  have hk := seed_derivative_constant_ne_zero f k
  obtain ⟨U,V,hU,he⟩ := (seed_digits f).derivative_quotient_rational k l hkl.le hk ha'
  obtain ⟨A,B,hA,h⟩ := regular_fraction _ _ hk U V hU he
  have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h
  simp only [map_mul,← Polynomial.polynomial_map_coe,map_seed] at hm
  refine no_regular_pair (double_root f) hkl _ _ ?_ hm
  rw [coeff_map]
  simpa using hA

/-- For every ordinary and alternating seed and every two distinct
derivative orders, the quotient is transcendental over ℂ(z). -/
theorem seed_ratio (f : Label) {k l : ℕ} (hkl : k ≠ l) :
    Transcendental K
      (jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k) := by
  rcases hkl.lt_or_gt with h|h
  · exact ratio_of_lt f h
  · intro ha
    exact ratio_of_lt f h (by simpa only [inv_div] using ha.inv)

/-- Algebraic independence for any two distinct derivative orders,
including orders arbitrarily far above the rank of the block. -/
theorem seed_derivative_pair (f : Label) {k l : ℕ} (hkl : k ≠ l) :
    AlgebraicIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l] :=
  seed_jet_pair_of_transcendental_ratio f k l (seed_ratio f hkl)

/-- One arbitrary derivative from every other seed can be kept. -/
theorem pair_with_all_others (f : Label) {k l : ℕ} (hkl : k ≠ l) (d : Label → ℕ) :
    AlgebraicIndependent K
      (Sum.elim ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l]
        (fun g : ↥(({f} : Set Label)ᶜ) => jet (g.val.companion g.val.seedIndex) (d g.val))) :=
  seed_pair_with_remaining_jets f k l (seed_derivative_pair f hkl) d

end
end BinomialPowerSums.SeedMixture
