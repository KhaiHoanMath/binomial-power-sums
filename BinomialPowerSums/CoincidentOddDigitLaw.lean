import BinomialPowerSums.CoincidentRationalDigitLaw

/-!
# Rational series with the odd-prime-digit residue law

The residue at row n is supported when p divides 2n+1. Its high digit
is n/p, and its common sign is (-1)^((p-1)/2). Rational elimination is
allowed outside finitely many exceptional primes.
-/

namespace BinomialPowerSums.Coincident.OddDigitLaw

open PowerSeries Filter PrimeJet SharedPrime HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def EventualLaw (f : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, 2*n+1 < p^2 →
    padicNorm p ((p:ℚ)*coeff n f - (-1:ℚ)^((p-1)/2)*
      (if p ∣ 2*n+1 then coeff (n/p) f else 0)) < 1

def index (a p : ℕ) : ℕ := a*p+(p-1)/2

theorem index_tendsto (a : ℕ) : Tendsto (index a) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (2*N+1)] with p hp
  dsimp [index]
  omega

theorem sign_norm (p : ℕ) (hp : p.Prime) :
    padicNorm p ((-1:ℚ)^((p-1)/2)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases neg_one_pow_eq_or ℚ ((p-1)/2) with h | h <;> rw [h] <;> simp

theorem EventualLaw.zero : EventualLaw (0 : ℚ⟦X⟧) := by
  filter_upwards with p hp n hn
  simp

theorem EventualLaw.add {f g : ℚ⟦X⟧}
    (hf : EventualLaw f) (hg : EventualLaw g) : EventualLaw (f+g) := by
  filter_upwards [hf,hg] with p hf hg hp n hn
  let : Fact p.Prime := ⟨hp⟩
  have h := padicNorm.nonarchimedean.trans_lt (max_lt (hf hp n hn) (hg hp n hn))
  have he : (p:ℚ)*coeff n (f+g) - (-1:ℚ)^((p-1)/2)*
      (if p ∣ 2*n+1 then coeff (n/p) (f+g) else 0) =
      ((p:ℚ)*coeff n f - (-1:ℚ)^((p-1)/2)*
        (if p ∣ 2*n+1 then coeff (n/p) f else 0)) +
      ((p:ℚ)*coeff n g - (-1:ℚ)^((p-1)/2)*
        (if p ∣ 2*n+1 then coeff (n/p) g else 0)) := by
    simp only [map_add]
    split_ifs <;> ring
  rw [he]
  exact h

theorem EventualLaw.smul {f : ℚ⟦X⟧} (hf : EventualLaw f) (q : ℚ) :
    EventualLaw (q • f) := by
  filter_upwards [hf,rational_norm_le_one q] with p hf hq hp n hn
  let : Fact p.Prime := ⟨hp⟩
  have h : padicNorm p (q*((p:ℚ)*coeff n f - (-1:ℚ)^((p-1)/2)*
      (if p ∣ 2*n+1 then coeff (n/p) f else 0))) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (hq hp)).trans_lt (hf hp n hn)
  have he : (p:ℚ)*coeff n (q • f) - (-1:ℚ)^((p-1)/2)*
      (if p ∣ 2*n+1 then coeff (n/p) (q • f) else 0) =
      q*((p:ℚ)*coeff n f - (-1:ℚ)^((p-1)/2)*
        (if p ∣ 2*n+1 then coeff (n/p) f else 0)) := by
    simp only [coeff_smul,smul_eq_mul]
    split_ifs <;> ring
  rw [he]
  exact h

theorem EventualLaw.sub {f g : ℚ⟦X⟧}
    (hf : EventualLaw f) (hg : EventualLaw g) : EventualLaw (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- The odd divisible row has precisely the middle low digit. -/
theorem remainder_of_dvd (p n : ℕ) (hp : 0 < p) (hd : p ∣ 2*n+1) :
    n % p = (p-1)/2 := by
  have hr := Nat.mod_lt n hp
  have he := Nat.mod_add_div n p
  have hw : 2*n+1 = p*(2*(n/p))+(2*(n%p)+1) := by nlinarith
  rw [hw] at hd
  have hd' := (Nat.dvd_add_right (dvd_mul_right p (2*(n/p)))).mp hd
  obtain ⟨k,hk⟩ := hd'
  have hkpos : 0 < k := by
    by_contra! h
    have hkzero : k = 0 := Nat.eq_zero_of_le_zero h
    rw [hkzero,mul_zero] at hk
    omega
  have hklt : k < 2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left p h
    nlinarith
  have hkone : k = 1 := by omega
  rw [hkone,mul_one] at hk
  omega

theorem index_double (a p : ℕ) (hp : Odd p) :
    2*index a p+1 = p*(2*a+1) := by
  obtain ⟨m,hm⟩ := hp
  have hhalf : 2*((p-1)/2)+1 = p := by omega
  dsimp [index]
  nlinarith

theorem index_div (a p : ℕ) (hp : 0 < p) : index a p / p = a := by
  have hm : (p-1)/2 < p := by omega
  rw [index,Nat.mul_comm a p,Nat.mul_add_div hp,Nat.div_eq_of_lt hm,Nat.add_zero]

/-- Every coefficient strictly before the first nonzero odd high digit
is integral at all sufficiently large primes. -/
theorem EventualLaw.before {f : ℚ⟦X⟧} (hf : EventualLaw f)
    (a : ℕ) (hz : ∀ i < a, coeff i f = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < index a p,
      denExponent p (coeff n f) = 0 := by
  filter_upwards [hf,eventually_gt_atTop (2*a+5)] with p hf hap hp n hn
  have hm : (p-1)/2 < p := by omega
  have hnp : 2*n+1 < p^2 := by dsimp [index] at hn; nlinarith
  have h := hf hp n hnp
  by_cases hd : p ∣ 2*n+1
  · have hr := remainder_of_dvd p n hp.pos hd
    have hna : n/p < a := by
      by_contra! he
      have hmul := Nat.mul_le_mul_right p he
      have hdiv := Nat.mod_add_div n p
      dsimp [index] at hn
      rw [hr] at hdiv
      nlinarith
    rw [if_pos hd,hz _ hna,mul_zero,sub_zero] at h
    exact den_zero_of_scaled_small hp _ h
  · rw [if_neg hd,mul_zero,sub_zero] at h
    exact den_zero_of_scaled_small hp _ h

/-- Unlike the ordinary digit law, the first nonzero coefficient is
allowed at index zero: its prime jump is still divergent. -/
theorem EventualLaw.jump {f : ℚ⟦X⟧} (hf : EventualLaw f)
    (a : ℕ) (hz : ∀ i < a, coeff i f = 0) (hc : coeff a f ≠ 0) :
    Jump (index a) 0 f := by
  filter_upwards [hf,hf.before a hz,eventually_gt_atTop (2*a+5),rational_norm_eq_one hc]
    with p hf hb hap hu hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hb hp,?_⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hdouble := index_double a p ho
  have hn : 2*index a p+1 < p^2 := by nlinarith
  have h := hf hp (index a p) hn
  rw [if_pos (hdouble ▸ dvd_mul_right p (2*a+1)),index_div a p hp.pos] at h
  by_contra! hle
  have hs : padicNorm p ((p:ℚ)*coeff (index a p) f) < 1 := by
    simpa only [pow_one] using
      (HalfBlocks.scale_lt_iff hp (by decide : 0 < 1) _).mpr (by omega)
  have hh := padicNorm.sub.trans_lt (max_lt hs h)
  rw [sub_sub_cancel,padicNorm.mul,sign_norm p hp,hu hp,one_mul] at hh
  exact lt_irrefl _ hh

theorem EventualLaw.supported_before {f : ℚ⟦X⟧} (hf : EventualLaw f)
    (a b : ℕ) (hba : b < a) (hz : ∀ i < a, coeff i f = 0) :
    Supported (index b) 0 (liftQ f : LaurentSeries ℂ) := by
  refine ⟨f,?_,rfl⟩
  intro d
  filter_upwards [hf.before a hz,eventually_gt_atTop d] with p hf hp hp' _ n hn
  rw [hf hp' n (by
    have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hba)
    dsimp [index] at hn ⊢
    nlinarith)]
  exact Nat.zero_le _

def space : Submodule ℚ ℚ⟦X⟧ where
  carrier := {f | EventualLaw f}
  zero_mem' := EventualLaw.zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun q _ hf => hf.smul q

end
end BinomialPowerSums.Coincident.OddDigitLaw
