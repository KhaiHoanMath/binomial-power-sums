import BinomialPowerSums.HalfWronskian

/-! # Cancellation throughout a translated half-prime block -/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries Filter Finset PrimeJet AperyConstants
open scoped PowerSeries
noncomputable section

theorem scale_lt_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    padicNorm p ((p:ℚ)^k*x) < 1 ↔ denExponent p x < k := by
  let : Fact p.Prime := ⟨hp⟩
  have hpow (u : ℕ) : padicNorm p ((p:ℚ)^u) = ((p:ℚ)^u)⁻¹ := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ,padicNorm.mul,ih,padicNorm.padicNorm_p_of_prime,mul_inv]
  have hq : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
  by_cases hx : x=0
  · subst x; simp [denExponent,hk]
  rw [padicNorm.mul,hpow,inv_mul_lt_iff₀ (by positivity),mul_one,
    padicNorm.eq_zpow_of_nonzero hx,← zpow_natCast,zpow_lt_zpow_iff_right₀ hq,
    padicValRat_def,padicValInt,← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,
    denExponent]
  by_cases hd : p ∣ x.den
  · have hnum : ¬ p ∣ x.num.natAbs := by
      intro h
      have hg := Nat.dvd_gcd h hd
      rw [x.reduced] at hg
      exact hp.not_dvd_one hg
    rw [Nat.factorization_eq_zero_of_not_dvd hnum]
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  omega

private def model (h : ℚ⟦X⟧) (m : ℕ) (q : ℚ) (ij : ℕ × ℕ) :=
  2*q * (coeff ij.1 (X^m * euler h) * coeff ij.2 h -
    coeff ij.1 (X^m * h) * coeff ij.2 (euler h))

private theorem model_sum (h : ℚ⟦X⟧) (m n : ℕ) (q : ℚ) :
    ∑ ij ∈ antidiagonal n, model h m q ij = 0 := by
  have he : (X^m * euler h)*h - (X^m*h)*euler h = 0 := by ring
  have hg := congrArg (coeff n) he
  rw [map_sub,coeff_mul,coeff_mul,map_zero] at hg
  unfold model
  rw [← mul_sum,sum_sub_distrib,hg,mul_zero]

private theorem small_term {p : ℕ} (hp : p.Prime) {u v z : ℚ} {a b : ℕ}
    (hu : padicNorm p (u-z) < 1) (hz : padicNorm p z ≤ 1) (hv : padicNorm p v ≤ 1) :
    padicNorm p (((p:ℚ)+2*a-2*b)*u*v - 2*((a:ℚ)-b)*z*v) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : padicNorm p ((p:ℚ)+2*a-2*b) ≤ 1 := by
    rw [show (p:ℚ)+2*a-2*b = (((p:ℤ)+2*a-2*b : ℤ) : ℚ) by push_cast; rfl]
    exact padicNorm.of_int _
  apply close_right hp _ hv
  rw [show ((p:ℚ)+2*a-2*b)*u-2*((a:ℚ)-b)*z =
    ((p:ℚ)+2*a-2*b)*(u-z)+p*z by ring]
  apply lt_of_le_of_lt padicNorm.nonarchimedean
  rw [padicNorm.mul,padicNorm.mul]
  exact max_lt ((mul_le_of_le_one_left (padicNorm.nonneg _) hc).trans_lt hu)
    ((mul_le_of_le_one_right (padicNorm.nonneg _) hz).trans_lt
      (padicNorm.padicNorm_p_lt_one hp.one_lt))

private theorem scaled_terms {p i j k : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hi : edge p ≤ i) {q : ℚ} {x h : ℚ⟦X⟧}
    (hu : padicNorm p ((p:ℚ)^k*coeff i x - q*coeff (i-edge p) h) < 1)
    (hz : padicNorm p (q*coeff (i-edge p) h) ≤ 1) (hv : padicNorm p (coeff j h) ≤ 1) :
    padicNorm p ((p:ℚ)^k * term x h (i,j) - model h (edge p) q (i,j)) < 1 := by
  have ha : 2*(i:ℚ)-1 = (p:ℚ)+2*((i-edge p:ℕ):ℚ) := by
    rw [Nat.cast_sub hi]; linear_combination edge_eq hp ho
  simp only [term,model,coeff_X_pow_mul',if_pos hi,coeff_euler,ha]
  convert small_term (a := i-edge p) (b := j) hp hu hz hv using 2
  ring

/-- If the leading half-prime block is proportional to h, the translated
Wronskian loses one denominator power at every fixed offset. -/
theorem skew_supported {k : ℕ} (hk : 1 ≤ k) {x h : ℚ⟦X⟧}
    (hx : Jump edge (k+1) x) (hh : h ∈ rationalRing edge 1) (q : ℕ → ℚ)
    (hq : ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p (q p) ≤ 1)
    (hr : ∀ b, ∀ᶠ p : ℕ in atTop, p.Prime →
      padicNorm p ((p:ℚ)^(k+2)*coeff (edge p+b) x - q p*coeff b h) < 1) :
    skew x h ∈ rationalRing edge (k+1) := by
  intro d
  have hall := (eventually_all_finset (range (d+1))).mpr (fun i _ =>
    (hr i).and (ArithmeticTransfer.Tracks.const (coeff i h)).integral)
  filter_upwards [hx,hh d,hq,hall,eventually_gt_atTop 2] with p h₁ h₂ h₃ h₄ ho hp hd n hn
  let : Fact p.Prime := ⟨hp⟩
  have hb (b : ℕ) (hb : b ≤ d) := h₄ b (mem_range_succ_iff.mpr hb)
  rw [coeff_skew]
  by_cases hl : n < edge p
  · apply early_terms (by omega) (h₁ hp).1 (fun i hi => h₂ hp hd i (by omega)) hl.le
    rintro ⟨a,b⟩ hab
    have he : a+b=n := mem_antidiagonal.mp hab
    exact ⟨he,by dsimp; omega⟩
  rw [allowance,if_neg (by omega)]
  apply Nat.le_of_lt_succ
  apply (scale_lt_iff hp (show 0 < k+2 by omega) _).mp
  rw [mul_sum,← sub_zero (∑ _ ∈ _, _),← model_sum h (edge p) n (q p),← sum_sub_distrib]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨i,j⟩ hij
  have he : i+j=n := mem_antidiagonal.mp hij
  by_cases hi : edge p ≤ i
  · obtain ⟨hu,hv⟩ := hb (i-edge p) (by omega)
    rw [Nat.add_sub_of_le hi] at hu
    apply scaled_terms hp ho hi (hu hp) _ ((hb j (by omega)).2 hp)
    rw [padicNorm.mul]
    exact mul_le_one₀ (h₃ hp) (padicNorm.nonneg _) (hv hp)
  simp only [model,coeff_X_pow_mul',if_neg hi,zero_mul,sub_zero,mul_zero]
  apply (scale_lt_iff hp (show 0 < k+2 by omega) _).mpr
  exact (den_term ((h₁ hp).1 i (by omega))).trans_lt ((h₂ hp hd j (by omega)).trans_lt
    (by unfold allowance; split <;> omega))

end
end BinomialPowerSums.HalfBlocks
