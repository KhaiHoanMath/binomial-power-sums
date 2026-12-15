import BinomialPowerSums.SignedComplete

/-!
# A common digit window

Transport the ordinary second digit through substitution of minus the
square. At odd primes this substitution commutes with the expansion by
the prime. Hence both signs have the same two-digit window.
-/

namespace BinomialPowerSums.CompleteMixed

open Finset Filter PowerSeries Coincident DigitTangent HarmonicDigits SignedFreedom.Digits
open scoped PowerSeries
noncomputable section

private theorem expand_even {p : ℕ} (hp : p ≠ 0) (ho : Odd p) (f : ℚ⟦X⟧) :
    evenExpansion (expand p hp f) = expand p hp (evenExpansion f) := by
  have hr : rescale (-1 : ℚ) (expand p hp f) = expand p hp (rescale (-1) f) := by
    ext n
    by_cases hn : p ∣ n
    · obtain ⟨k,rfl⟩ := hn
      rw [coeff_rescale,coeff_expand_mul,coeff_expand_mul,coeff_rescale,pow_mul,
        ho.neg_one_pow]
    · rw [coeff_rescale,coeff_expand_of_not_dvd _ _ _ hn,
        coeff_expand_of_not_dvd _ _ _ hn,mul_zero]
  simp only [evenExpansion,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
    hr,← expand_mul]
  congr 2
  exact Nat.mul_comm _ _

private theorem ev_C (c : ℚ) : evenExpansion (C c) = C c := by
  ext n
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [coeff_evenExpansion,coeff_C,coeff_C]
    by_cases h : k=0 <;> simp [h]
  · rw [hk,coeff_evenExpansion_odd,coeff_C,if_neg (by omega)]

private theorem ev_coeff (p n : ℕ) (hp : p.Prime) (f : ℚ⟦X⟧) :
    padicNorm p (coeff n (evenExpansion f)) ≤ padicNorm p (coeff (n/2) f) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [coeff_evenExpansion,padicNorm.mul,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hu : padicNorm p ((-1:ℚ)^k) = 1 := by
      rcases neg_one_pow_eq_or ℚ k with hv | hv <;> rw [hv] <;> simp
    rw [hu,one_mul]
  · subst n
    rw [coeff_evenExpansion_odd,padicNorm.zero]
    exact padicNorm.nonneg _

private theorem ev_approx {p : ℕ} (hp : p.Prime) {x f t : ℚ⟦X⟧} (h : Approx p x f t) :
    Approx p (evenExpansion x) (evenExpansion f) (evenExpansion t) := by
  refine ⟨fun n hn ↦ (ev_coeff p n hp f).trans (h.base _ (by omega)),
    fun n hn ↦ (ev_coeff p n hp t).trans (h.tangent _ (by omega)),?_⟩
  intro n hn
  have he := (ev_coeff p n hp (C (p:ℚ)⁻¹ * (x-f) - t)).trans_lt (h.error _ (by omega))
  simpa only [map_sub,map_mul,ev_C] using he

theorem ordinary_approx {r p : ℕ} (hr : 3 ≤ r) (hp : p.Prime) (ho : 2 < p) (j : ℕ) :
    Approx p (C ((p:ℚ)^(2*j))*evenExpansion (ratio r j))
      (expand p hp.ne_zero (evenExpansion (ratio r j)))
      (evenExpansion (multiplier r p hp.ne_zero) *
        expand p hp.ne_zero (evenExpansion (AperyConstants.euler (ratio r j)))) := by
  have he := ev_approx hp (quotient_approx hp ho (by omega : 2 ≤ r) (2*j))
  rw [map_mul, ev_C, expand_even _ (hp.odd_of_ne_two ho.ne'), map_mul,
    expand_even _ (hp.odd_of_ne_two ho.ne')] at he
  exact he

theorem ordinary_factor {p b : ℕ} (hp : p ≠ 0) (hb : b < p) (r : ℕ) :
    coeff b (evenExpansion (multiplier r p hp)) =
      coeff b (evenExpansion (normalized r)) := by
  obtain ⟨k,hk | hk⟩ : ∃ k, b=2*k ∨ b=2*k+1 := ⟨b/2,by omega⟩
  · rw [hk,coeff_evenExpansion,coeff_evenExpansion,coeff_multiplier _ _ _ (by omega : k < p)]
  · rw [hk,coeff_evenExpansion_odd,coeff_evenExpansion_odd]

end
end BinomialPowerSums.CompleteMixed
