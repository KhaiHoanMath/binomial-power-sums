import BinomialPowerSums.CoincidentRationalDigitLaw
import BinomialPowerSums.FullPrimeFlow

/-!
# The full-prime law in a shorter window

Taking the even part of a series leaves a two-digit law up to
`2*n < p²`. This interval contains every fixed multiple of the prime
for all sufficiently large primes, so the same jumps remain available.
-/

namespace BinomialPowerSums.SignedFreedom

open PowerSeries Filter PrimeJet SharedPrime Coincident.HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- The full-prime residue law after extracting the even terms. -/
def Law (f : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, 2*n < p^2 →
    padicNorm p ((p:ℚ)*coeff n f - if p ∣ n then coeff (n/p) f else 0) < 1

theorem law_of_full {f : ℚ⟦X⟧} (hf : EventualDigitLaw f) : Law f := by
  filter_upwards [hf] with p h hp n hn using h hp n (by omega)

theorem Law.zero : Law (0 : ℚ⟦X⟧) := by
  filter_upwards with p hp n hn
  simp

theorem Law.add {f g : ℚ⟦X⟧}
    (hf : Law f) (hg : Law g) : Law (f+g) := by
  filter_upwards [hf,hg] with p hf hg hp n hn
  let : Fact p.Prime := ⟨hp⟩
  have h := padicNorm.nonarchimedean.trans_lt (max_lt (hf hp n hn) (hg hp n hn))
  have he : (p:ℚ)*coeff n (f+g) - (if p ∣ n then coeff (n/p) (f+g) else 0) =
      ((p:ℚ)*coeff n f - if p ∣ n then coeff (n/p) f else 0) +
      ((p:ℚ)*coeff n g - if p ∣ n then coeff (n/p) g else 0) := by
    simp only [map_add]
    split_ifs <;> ring
  rw [he]
  exact h

theorem Law.smul {f : ℚ⟦X⟧} (hf : Law f) (q : ℚ) :
    Law (q • f) := by
  filter_upwards [hf,rational_norm_le_one q] with p hf hq hp n hn
  let : Fact p.Prime := ⟨hp⟩
  have h : padicNorm p (q*((p:ℚ)*coeff n f -
      if p ∣ n then coeff (n/p) f else 0)) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (hq hp)).trans_lt (hf hp n hn)
  have he : (p:ℚ)*coeff n (q • f) - (if p ∣ n then coeff (n/p) (q • f) else 0) =
      q*((p:ℚ)*coeff n f - if p ∣ n then coeff (n/p) f else 0) := by
    simp only [coeff_smul,smul_eq_mul]
    split_ifs <;> ring
  rw [he]
  exact h

theorem Law.sub {f g : ℚ⟦X⟧}
    (hf : Law f) (hg : Law g) : Law (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- A nonzero rational constant cannot obey this weight-one residue law. -/
theorem Law.constant_zero {f : ℚ⟦X⟧} (hf : Law f) :
    coeff 0 f = 0 := by
  by_contra hc
  have hbad : ∀ᶠ p : ℕ in atTop, ¬p.Prime := by
    filter_upwards [hf,rational_norm_eq_one hc] with p hf hu hp
    let : Fact p.Prime := ⟨hp⟩
    have h := hf hp 0 (by simpa using pow_pos hp.pos 2)
    simp only [dvd_zero,if_true,Nat.zero_div] at h
    have hs : padicNorm p ((p:ℚ)*coeff 0 f) < 1 := by
      rw [padicNorm.mul,hu hp,mul_one]
      exact padicNorm.padicNorm_p_lt_one hp.one_lt
    have hh := padicNorm.sub.trans_lt (max_lt hs h)
    rw [sub_sub_cancel,hu hp] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbad
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes N
  exact hN p hpN hp

/-- Before the first nonzero high-digit coefficient, all coefficients are
integral at every sufficiently large prime. -/
theorem Law.before {f : ℚ⟦X⟧} (hf : Law f)
    (a : ℕ) (hz : ∀ i < a, coeff i f = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < a*p, denExponent p (coeff n f) = 0 := by
  filter_upwards [hf,eventually_gt_atTop (2*a)] with p hf hap hp n hn
  have hnp : 2*n < p^2 := by nlinarith
  have h := hf hp n hnp
  have hna : n/p < a := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn
  simp only [hz _ hna,ite_self,sub_zero] at h
  exact den_zero_of_scaled_small hp _ h

/-- The first nonzero rational coefficient gives a strict denominator jump
at its prime multiple. No integrality assumption on that coefficient is needed. -/
theorem Law.jump {f : ℚ⟦X⟧} (hf : Law f)
    (a : ℕ) (ha : 0 < a) (hz : ∀ i < a, coeff i f = 0)
    (hc : coeff a f ≠ 0) : Jump (fun p ↦ a*p) 0 f := by
  filter_upwards [hf,hf.before a hz,eventually_gt_atTop (2*a),rational_norm_eq_one hc]
    with p hf hb hap hu hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hb hp, ?_⟩
  have hn : 2*(a*p) < p^2 := by nlinarith [hp.pos]
  have h := hf hp (a*p) hn
  rw [if_pos (dvd_mul_left p a),Nat.mul_div_cancel a hp.pos] at h
  by_contra! hle
  have hs : padicNorm p ((p:ℚ)*coeff (a*p) f) < 1 := by
    simpa only [pow_one] using
      (HalfBlocks.scale_lt_iff hp (by decide : 0 < 1) _).mpr (by omega)
  have hh := padicNorm.sub.trans_lt (max_lt hs h)
  rw [sub_sub_cancel,hu hp] at hh
  exact (lt_irrefl _ hh)


def shortSpace : Submodule ℚ ℚ⟦X⟧ where
  carrier := {f | Law f}
  zero_mem' := Law.zero
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' := fun q _ hf ↦ hf.smul q

theorem Law.first {f : ℚ⟦X⟧} (hf : Law f) :
    FullPrimeBlocks.First f (C (coeff 1 f)) := by
  constructor
  · filter_upwards [hf,rational_norm_le_one (coeff 1 f),eventually_gt_atTop 4]
      with p h h₁ ho hp
    let : Fact p.Prime := ⟨hp⟩
    constructor
    · intro n hn
      have hn' : n < p := hn
      have hh := h hp n (by nlinarith)
      rw [Nat.div_eq_of_lt hn',hf.constant_zero,ite_self,sub_zero] at hh
      have hz := den_zero_of_scaled_small hp _ hh
      rw [← Rat.num_div_den (coeff n f),padicNorm.div,
        (padicNorm.nat_eq_one_iff _).mpr (fun hd =>
          (hp.factorization_pos_of_dvd (Rat.den_nz _) hd).ne' hz),div_one]
      exact padicNorm.of_int _
    · intro n hn
      change padicNorm p ((p:ℚ)*coeff n f) ≤ 1
      have hn' : n < 2*p := hn
      have hh := h hp n (by nlinarith)
      have hi : n/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn'
      have ht : padicNorm p (if p ∣ n then coeff (n/p) f else 0) ≤ 1 := by
        split
        · interval_cases n/p
          · simp [hf.constant_zero]
          · exact h₁ hp
        · simp
      simpa only [sub_add_cancel] using padicNorm.nonarchimedean.trans (max_le hh.le ht)
  · intro n
    filter_upwards [hf,eventually_gt_atTop (n+5)] with p h ho hp
    have hh := h hp (p+n) (by nlinarith)
    have hd : p ∣ p+n ↔ n=0 := by
      rw [Nat.dvd_add_right (dvd_refl _)]
      constructor
      · intro h
        by_contra hn
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).not_gt (by omega)
      · rintro rfl
        exact dvd_zero _
    simp only [hd,Nat.add_div_left _ hp.pos,Nat.div_eq_of_lt (by omega : n < p),zero_add] at hh
    simpa only [FullPrimeBlocks.w,FullPrimeBlocks.m,pow_one,one_mul,coeff_C] using hh

end
end BinomialPowerSums.SignedFreedom
