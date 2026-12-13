import BinomialPowerSums.CoincidentHarmonicSeparation
import BinomialPowerSums.HalfCancellation

/-! # A rational vector space of self-reproducing prime residues

The exceptional primes may depend on the series. This makes the digit law
stable under every rational linear combination, as required for elimination
of arbitrarily many initial coefficients.
-/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries Filter PrimeJet SharedPrime
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- The scaled first two prime digits reproduce the high-digit coefficient,
outside a finite set of primes. -/
def EventualDigitLaw (f : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, n < p^2 →
    padicNorm p ((p:ℚ)*coeff n f - if p ∣ n then coeff (n/p) f else 0) < 1

theorem DigitLaw.eventual {f : ℚ⟦X⟧} (hf : DigitLaw f) : EventualDigitLaw f := by
  filter_upwards with p hp n hn
  exact hf p n hp hn

theorem rational_norm_le_one (q : ℚ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p q ≤ 1 := by
  filter_upwards [eventually_gt_atTop q.den] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hd : ¬p ∣ q.den := fun h ↦ hp.not_ge (Nat.le_of_dvd q.den_pos h)
  rw [← Rat.num_div_den q,padicNorm.div,
    (padicNorm.nat_eq_one_iff _).mpr hd,div_one]
  exact padicNorm.of_int _

theorem rational_norm_eq_one {q : ℚ} (hq : q ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p q = 1 := by
  filter_upwards [eventually_gt_atTop q.den,eventually_gt_atTop q.num.natAbs]
    with p hd hn hp
  let : Fact p.Prime := ⟨hp⟩
  have hd' : ¬p ∣ q.den := fun h ↦ hd.not_ge (Nat.le_of_dvd q.den_pos h)
  have hn' : ¬(p:ℤ) ∣ q.num := by
    rw [Int.ofNat_dvd_left]
    exact fun h ↦ hn.not_ge (Nat.le_of_dvd
      (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)) h)
  rw [← Rat.num_div_den q,padicNorm.div,
    (padicNorm.nat_eq_one_iff _).mpr hd',
    (padicNorm.int_eq_one_iff _).mpr hn',div_self one_ne_zero]

theorem EventualDigitLaw.zero : EventualDigitLaw (0 : ℚ⟦X⟧) := by
  filter_upwards with p hp n hn
  simp

theorem EventualDigitLaw.add {f g : ℚ⟦X⟧}
    (hf : EventualDigitLaw f) (hg : EventualDigitLaw g) : EventualDigitLaw (f+g) := by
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

theorem EventualDigitLaw.smul {f : ℚ⟦X⟧} (hf : EventualDigitLaw f) (q : ℚ) :
    EventualDigitLaw (q • f) := by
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

theorem EventualDigitLaw.sub {f g : ℚ⟦X⟧}
    (hf : EventualDigitLaw f) (hg : EventualDigitLaw g) : EventualDigitLaw (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- A nonzero rational constant cannot obey this weight-one residue law. -/
theorem EventualDigitLaw.constant_zero {f : ℚ⟦X⟧} (hf : EventualDigitLaw f) :
    coeff 0 f = 0 := by
  by_contra hc
  have hbad : ∀ᶠ p : ℕ in atTop, ¬p.Prime := by
    filter_upwards [hf,rational_norm_eq_one hc] with p hf hu hp
    let : Fact p.Prime := ⟨hp⟩
    have h := hf hp 0 (pow_pos hp.pos 2)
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
theorem EventualDigitLaw.before {f : ℚ⟦X⟧} (hf : EventualDigitLaw f)
    (a : ℕ) (hz : ∀ i < a, coeff i f = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < a*p, denExponent p (coeff n f) = 0 := by
  filter_upwards [hf,eventually_gt_atTop a] with p hf hap hp n hn
  have hnp : n < p^2 := by nlinarith
  have h := hf hp n hnp
  have hna : n/p < a := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn
  simp only [hz _ hna,ite_self,sub_zero] at h
  exact den_zero_of_scaled_small hp _ h

/-- The first nonzero rational coefficient gives a strict denominator jump
at its prime multiple. No integrality assumption on that coefficient is needed. -/
theorem EventualDigitLaw.jump {f : ℚ⟦X⟧} (hf : EventualDigitLaw f)
    (a : ℕ) (ha : 0 < a) (hz : ∀ i < a, coeff i f = 0)
    (hc : coeff a f ≠ 0) : Jump (fun p ↦ a*p) 0 f := by
  filter_upwards [hf,hf.before a hz,eventually_gt_atTop a,rational_norm_eq_one hc]
    with p hf hb hap hu hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hb hp, ?_⟩
  have hn : a*p < p^2 := by nlinarith [hp.pos]
  have h := hf hp (a*p) hn
  rw [if_pos (dvd_mul_left p a),Nat.mul_div_cancel a hp.pos] at h
  by_contra! hle
  have hs : padicNorm p ((p:ℚ)*coeff (a*p) f) < 1 := by
    simpa only [pow_one] using
      (HalfBlocks.scale_lt_iff hp (by decide : 0 < 1) _).mpr (by omega)
  have hh := padicNorm.sub.trans_lt (max_lt hs h)
  rw [sub_sub_cancel,hu hp] at hh
  exact (lt_irrefl _ hh)

theorem EventualDigitLaw.supported_before {f : ℚ⟦X⟧} (hf : EventualDigitLaw f)
    (a b : ℕ) (hba : b < a) (hz : ∀ i < a, coeff i f = 0) :
    Supported (fun p ↦ b*p) 0 (liftQ f : LaurentSeries ℂ) := by
  refine ⟨f, ?_, rfl⟩
  intro d
  filter_upwards [hf.before a hz,eventually_gt_atTop (a+d)] with p hf hp hp' _ n hn
  rw [hf hp' n (by nlinarith : n < a*p)]
  exact Nat.zero_le _

/-- All rational series with the residue law form a vector subspace. -/
def digitSpace : Submodule ℚ ℚ⟦X⟧ where
  carrier := {f | EventualDigitLaw f}
  zero_mem' := EventualDigitLaw.zero
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' := fun q _ hf ↦ hf.smul q

theorem normalized_mem_digitSpace (r : ℕ) (hr : 0 < r) : normalized r ∈ digitSpace :=
  (normalized_digitLaw r hr).eventual

end
end BinomialPowerSums.Coincident.HarmonicDigits
