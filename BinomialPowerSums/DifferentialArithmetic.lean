import BinomialPowerSums.DifferentialWindows
import BinomialPowerSums.AlternatingDenominators
import BinomialPowerSums.AlternatingShiftedLifting
import BinomialPowerSums.ShiftedLifting
import BinomialPowerSums.AlternatingIntervals

/-! Prime windows for the lower bound on the order of a generating differential equation. -/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset Companions ArithmeticTransfer

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (x : ℚ) :
    padicNorm p x ≤ (p:ℚ)^(denExponent p x) := by
  by_cases hx : x=0
  · subst x; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

private theorem norm_eq_den_power {p : ℕ} (hp : p.Prime) (x : ℚ)
    (hd : 0 < denExponent p x) :
    padicNorm p x = (p:ℚ)^(denExponent p x) := by
  have hx : x≠0 := by rintro rfl; simp [denExponent] at hd
  have hv : p ∣ x.den := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization x.den_nz).mpr (show 1 ≤ denExponent p x from hd)
  have hnum : ¬ p ∣ x.num.natAbs := by
    intro h
    have hg := Nat.dvd_gcd h hv
    rw [x.reduced] at hg
    exact hp.not_dvd_one hg
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def, padicValInt,
    ← Nat.factorization_def _ hp, Nat.factorization_eq_zero_of_not_dvd hnum]
  simp

private theorem norm_le_of_den_le {p : ℕ} (hp : p.Prime) (x : ℚ) {d : ℕ}
    (hd : denExponent p x ≤ d) : padicNorm p x ≤ (p:ℚ)^d :=
  (norm_le_den_power hp x).trans (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hd)

private theorem window_of_eventuallyEq {u v : ℕ → ℚ} {I : ℕ → ℕ} {w t : ℕ}
    (h : PrimeWindow v I w t) (he : u =ᶠ[atTop] v) (hI : Tendsto I atTop atTop) :
    PrimeWindow u I w t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let C := ∏ n ∈ range N, (u n).den
  have hpos : 0<C := prod_pos fun n _ ↦ (u n).den_pos
  filter_upwards [h, hI.eventually_ge_atTop N,eventually_gt_atTop C] with p hp hi hC pp
  refine ⟨by rw [hN _ hi]; exact (hp pp).1, fun n hn ↦ ?_⟩
  by_cases hnn : N ≤ n
  · rw [hN _ hnn]; exact (hp pp).2 n hn
  · have hz : ¬p ∣ (u n).den := fun hd ↦ hC.not_ge
      (Nat.le_of_dvd hpos (hd.trans (dvd_prod_of_mem _ (mem_range.mpr (by omega)))))
    exact norm_le_of_den_le pp _ (by simp [denExponent, Nat.factorization_eq_zero_of_not_dvd hz])

/-- The ordinary window includes every coefficient of the chosen eventual representative. -/
theorem ordinary_prime_window (s J : ℕ) (hJ : 0<J) (c : ℕ→ℚ) (hc : c J≠0)
    (u : ℕ→ℚ) (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*ordinaryCompanion (s+1) j n) :
    PrimeWindow u id (2*J) 0 := by
  apply window_of_eventuallyEq (he := he) (hI := tendsto_id)
  obtain ⟨K,hK⟩ := ordinary_combination_primePower_exponent (s+1) J (by omega) c hc
  obtain ⟨B,hB⟩ := combo_exponent_upper (s+1) J c
  filter_upwards [eventually_gt_atTop (K+B)] with p hp pp
  have hval := hK p (by omega) pp 1 (by omega)
  simp only [pow_one,mul_one] at hval
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simp only [id_eq]
    rw [norm_eq_den_power pp _ (by rw [hval]; omega),hval,add_zero]
  · apply norm_le_of_den_le pp
    have h := hB p (by omega) pp n
    simpa [Nat.log_of_lt (show n<p from hn)] using h

/-- The alternating family has new prime factors both at the half-prime index and at
the prime index. The first window saves one power relative to the second. -/
theorem alternating_prime_windows (s J : ℕ) (hJ : 0<J) (hs : 2*J < s) (c : ℕ→ℚ)
    (hc : c J≠0) (u : ℕ→ℚ)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*alternatingCompanion (s+1) j n) :
    PrimeWindow u id 1 (2*J-1) ∧ PrimeWindow u (fun p ↦ (p+1)/2) (2*J-1) 0 := by
  let v := fun n ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j n
  obtain ⟨K,hK⟩ := alternating_combination_prime_windows s J hs c hc
  obtain ⟨B,hB⟩ := alternating_combination_upper_interval s J hJ c
  obtain ⟨A,hA,hclear⟩ := alternating_combination_clearing (s+1) J c
  have H : ∀ᶠ p : ℕ in atTop, p.Prime →
      denExponent p (v p) = 2*J ∧ denExponent p (v ((p+1)/2)) = 2*J-1 ∧
      (∀ n<p, denExponent p (v n) ≤ 2*J-1) ∧
      (∀ n<(p+1)/2, denExponent p (v n) = 0) := by
    filter_upwards [eventually_gt_atTop (A+B+K+2)] with p hp pp
    have hpow := hK p (by omega) pp
    have h₁ := (pp.pow_dvd_iff_le_factorization (v p).den_nz).mp hpow.1
    have h₂ := (pp.pow_dvd_iff_le_factorization (v ((p+1)/2)).den_nz).mp hpow.2
    have hu (n : ℕ) (hn : n<p) : denExponent p (v n) ≤ 2*J-1 := by
      simpa [v, denExponent] using hB p (by omega) pp n n hn
    have hr (n : ℕ) : denExponent p (v n) ≤ 2*J*p.log (2*n) := by
      have h := ord_mono (v n).den_nz (mul_ne_zero hA.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))) (hclear n) p
      have hz : ¬p ∣ A := fun d ↦ (by omega : ¬ p ≤ A) (Nat.le_of_dvd hA d)
      simpa only [denExponent, Nat.factorization_mul hA.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hz, zero_add, Nat.factorization_pow,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.factorization_lcmUpto _ pp] using h
    have hp2 : 2<p := by omega
    have hl : p.log (2*p) = 1 := Nat.log_eq_one_iff'.mpr ⟨by omega, by
      nlinarith [Nat.mul_lt_mul_of_pos_right hp2 pp.pos]⟩
    refine ⟨le_antisymm (by simpa [hl] using hr p) h₁, le_antisymm (hu _ (by omega)) h₂, hu, ?_⟩
    intro n hn
    have hk : 2*n<p := by omega
    simpa [Nat.log_of_lt hk] using hr n
  have hhalf : Tendsto (fun p : ℕ ↦ (p+1)/2) atTop atTop := by
    refine tendsto_atTop.mpr fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  constructor
  · apply window_of_eventuallyEq (he := he) (hI := tendsto_id)
    filter_upwards [H] with p hp pp
    obtain ⟨h₁,_,hu,_⟩ := hp pp
    refine ⟨?_, fun n hn ↦ norm_le_of_den_le pp _ (hu n hn)⟩
    change padicNorm p (v p) = _
    rw [norm_eq_den_power pp _ (by rw [h₁]; omega),h₁]
    congr 1; omega
  · apply window_of_eventuallyEq (he := he) (hI := hhalf)
    filter_upwards [H] with p hp pp
    obtain ⟨_,h₂,_,hu⟩ := hp pp
    refine ⟨?_, fun n hn ↦ norm_le_of_den_le pp _ (hu n hn).le⟩
    change padicNorm p (v ((p+1)/2)) = _
    rw [norm_eq_den_power pp _ (by rw [h₂]; omega),h₂, add_zero]

private theorem combo_tracks {v : ℕ→ℕ→ℚ} {seed δ : ℕ→ℚ} (J : ℕ) (c : ℕ→ℚ)
    (u : ℕ→ℚ) (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*v j n)
    (ht : ∀ j b, Tracks (fun p ↦ (p:ℚ)^(2*j)*v j (p+b)) (δ j*seed b)) (b : ℕ) :
    Tracks (fun p ↦ (p:ℚ)^(2*J)*u (p+b)) ((c J*δ J)*seed b) := by
  have h (j : Fin (J+1)) :
      Tracks (fun p ↦ c j*((p:ℚ)^(2*J)*v j (p+b))) (if j.val=J then c J*(δ J*seed b) else 0) := by
    by_cases hj : j.val=J
    · simpa [hj] using (Tracks.const (c J)).mul (ht J b)
    · have hlt : 2*j.val < 2*J := by have := j.isLt; omega
      simpa [hj] using (Tracks.const (c j)).mul ((ht j b).higher_weight hlt)
  have hs := Tracks.sum h
  have hsum : (∑ j : Fin (J+1), if j.val=J then c J*(δ J*seed b) else 0) =
      (c J*δ J)*seed b := by
    rw [Finset.sum_eq_single (Fin.last J)]
    · simp [mul_assoc]
    · intro j _ hj; exact if_neg (fun e ↦ hj (Fin.ext e))
    · simp
  rw [hsum] at hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [hs,eventually_ge_atTop N] with p hp hn pp
  have he' := hN (p+b) (by omega)
  rw [he', ← Fin.sum_univ_eq_sum_range (fun j ↦ c j*v j (p+b)) (J+1), mul_sum]
  simpa only [mul_left_comm] using hp pp

/-- The ordinary shifted-prime residue is a nonzero fixed scalar times the seed. -/
theorem ordinary_shifted_tracks (s J : ℕ) (c : ℕ→ℚ) (hc : c J≠0)
    (u : ℕ→ℚ) (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*ordinaryCompanion (s+1) j n) :
    ∃ κ : ℚ, κ≠0 ∧ ∀ b, Tracks (fun p ↦ (p:ℚ)^(2*J)*u (p+b)) (κ*(ordinary (s+1) b:ℚ)) := by
  let δ := fun j : ℕ ↦ ((2*(s+2*j).choose s:ℕ):ℚ)
  refine ⟨c J*δ J, mul_ne_zero hc ?_, combo_tracks (δ := δ) J c u he (ordinaryCompanion_tracks s)⟩
  have h : 0 < (s+2*J).choose s := Nat.choose_pos (by omega)
  dsimp [δ]; positivity

/-- The alternating shifted-prime residue has the same nonvanishing property. -/
theorem alternating_shifted_tracks (s J : ℕ) (hJ : 2*J < s) (c : ℕ→ℚ) (hc : c J≠0)
    (u : ℕ→ℚ) (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*alternatingCompanion (s+1) j n) :
    ∃ κ : ℚ, κ≠0 ∧ ∀ b, Tracks (fun p ↦ (p:ℚ)^(2*J)*u (p+b)) (κ*(alternating (s+1) b:ℚ)) := by
  refine ⟨c J*alternatingCompanion (s+1) J 1,
    mul_ne_zero hc (alternatingCompanion_seed_pos s J hJ).ne',?_⟩
  exact combo_tracks (v := alternatingCompanion (s+1))
    (δ := fun j ↦ alternatingCompanion (s+1) j 1) (seed := fun b ↦ (alternating (s+1) b : ℚ))
    J c u he (alternatingCompanion_tracks s)

end BinomialPowerSums.DifferentialBound
