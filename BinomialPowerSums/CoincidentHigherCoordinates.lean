import BinomialPowerSums.WeightedPrimeBlocks
import BinomialPowerSums.CoincidentFamilyRecovery

/-! # The harmonic first residue at every positive companion index -/
namespace BinomialPowerSums.Coincident.HigherIndex
open PowerSeries Filter Finset Companions ArithmeticTransfer PrimeJet SharedPrime
open HarmonicDigits WeightedPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def amplitude (s j : ℕ) : ℚ := (2*(s+2*j).choose s : ℕ)

theorem amplitude_pos (s j : ℕ) : 0 < amplitude s j := by
  dsimp only [amplitude]
  exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (Nat.choose_pos (by omega : s ≤ s+2*j))

theorem first_amplitude (s j : ℕ) : (first s j : ℚ) = 2^(2*j)*amplitude s j := by
  simp only [first,amplitude,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (q : ℚ) :
    padicNorm p q ≤ (p:ℚ)^(denExponent p q) := by
  by_cases hq : q=0
  · subst q; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hq,← zpow_natCast,denExponent,
    Nat.factorization_def _ hp,padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

theorem W_safe (s t j : ℕ) (hj : 0 < j) : Safe (2*j-1) (W s t j) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn
    exact (norm_le_den_power hp _).trans_eq (by rw [W_before s t j hp hn,pow_zero])
  · intro n hn
    have hd := W_drop s t hp ho hj hn
    have hb : padicNorm p (coeff n (W s t j)) ≤ (p:ℚ)^(2*j-1) :=
      (norm_le_den_power hp _).trans
        (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega))
    rw [padicNorm.mul,scale_norm hp]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)))

def direction (s t j : ℕ) : ℚ⟦X⟧ :=
  C ((first s j:ℚ)*amplitude t j)*(F s*OrdinaryBlocks.H t) -
    C ((first t j:ℚ)*amplitude s j)*(F t*OrdinaryBlocks.H s)

private def error (s j p : ℕ) : ℚ⟦X⟧ :=
  C ((p:ℚ)^(2*j-1))*U s j -
    (C (amplitude s j/(p:ℚ))*(X^p*F s) +
      C (amplitude s j)*(X^p*OrdinaryBlocks.H s))

private theorem error_small (s j p n : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hs : 1 ≤ s) (hj : 0 < j) (hn : n < 2*p) :
    padicNorm p (coeff n (error s j p)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [error,map_sub,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases hnp : n < p
  · rw [if_neg hnp.not_ge,if_neg hnp.not_ge,mul_zero,mul_zero,add_zero,sub_zero]
    have hu : padicNorm p (coeff n (U s j)) ≤ 1 :=
      (norm_le_den_power hp _).trans_eq (by rw [before s j hp hnp,pow_zero])
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) hu).trans_lt
      (scale_small hp (by omega : 0 < 2*j-1))
  rw [if_pos (by omega),if_pos (by omega),U,F,OrdinaryBlocks.H,
    coeff_mk,coeff_mk,coeff_mk]
  have h := ordinary_next_prime s j (n-p) p hp ho (by omega) hs hj
  rw [Nat.add_sub_of_le (by omega : p ≤ n)] at h
  simpa only [amplitude,sub_sub] using h

theorem W_first (s t j : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hj : 0 < j) :
    First (2*j-1) (W s t j) (direction s t j) := by
  refine ⟨by omega,W_safe s t j hj,?_⟩
  intro n
  filter_upwards [eventually_gt_atTop (n+2)] with p hlarge hp
  let : Fact p.Prime := ⟨hp⟩
  have hprod (a b : ℕ) (hb : 1 ≤ b) : padicNorm p (coeff (p+n)
      (C (first a j:ℚ)*(F a*error b j p))) < 1 := by
    rw [coeff_C_mul,padicNorm.mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _))
    rw [coeff_mul]
    apply padicNorm.sum_lt' _ zero_lt_one
    rintro ⟨i,l⟩ hil
    have he := mem_antidiagonal.mp hil
    simp only [F,coeff_mk,padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt
      (error_small b j p l hp (by omega) hb hj (by omega))
  have hident : C ((p:ℚ)^(2*j-1))*W s t j-X^p*direction s t j =
      C (first s j:ℚ)*(F s*error t j p)-C (first t j:ℚ)*(F t*error s j p) := by
    simp only [W,error,direction,first_amplitude,div_eq_mul_inv,map_mul]
    ring
  have h := padicNorm.sub.trans_lt (max_lt (hprod s t ht) (hprod t s hs))
  rw [← map_sub,← hident,map_sub,coeff_C_mul,coeff_X_pow_mul',
    if_pos (by omega),Nat.add_sub_cancel_left] at h
  exact h

def scaling (j s : ℕ) : ℚ⟦X⟧ :=
  C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹)*(inverse 3*inverse (s+1))

def coordinate (j s : ℕ) : ℚ⟦X⟧ := scaling j s*W 2 s j

theorem scaling_constant (j s : ℕ) (hj : 0 < j) :
    First (2*j-1) (scaling j s) 0 := by
  have hi (r : ℕ) : First (2*j-1) (inverse r) 0 :=
    First.const (by omega) (inverse_mem r FullPrimeBlocks.window 0)
  have h := (First.rational_constant (by omega : 0 < 2*j-1)
    ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹)).mul ((hi 3).mul (hi (s+1)))
  simpa only [scaling,zero_mul,mul_zero,add_zero] using h

theorem scaling_direction (j s : ℕ) :
    scaling j s*direction 2 s j = normalized (s+1)-normalized 3 := by
  have hd : 2^(2*j)*amplitude 2 j*amplitude s j ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by positivity) (amplitude_pos 2 j)) (amplitude_pos s j))
  have hi : C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹) *
      C (2^(2*j)*amplitude 2 j*amplitude s j) = (1:ℚ⟦X⟧) := by
    rw [← map_mul,inv_mul_cancel₀ hd,map_one]
  have h3 : inverse 3*F 2=1 := by rw [seed_eq]; exact inverse_seed 3
  have hs : inverse (s+1)*F s=1 := by rw [seed_eq]; exact inverse_seed (s+1)
  unfold scaling direction
  rw [first_amplitude,first_amplitude]
  rw [show 2^(2*j)*amplitude s j*amplitude 2 j =
      2^(2*j)*amplitude 2 j*amplitude s j by ring]
  calc
    _ = (C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹)*
        C (2^(2*j)*amplitude 2 j*amplitude s j))*
        ((inverse 3*F 2)*(OrdinaryBlocks.H s*inverse (s+1))-
          (inverse (s+1)*F s)*(OrdinaryBlocks.H 2*inverse 3)) := by ring
    _ = _ := by rw [hi,h3,hs]; simp only [one_mul,HarmonicDigits.harmonic_eq,normalized]

theorem coordinate_first (j s : ℕ) (hj : 0 < j) (hs : 1 ≤ s) :
    First (2*j-1) (coordinate j s) (normalized (s+1)-normalized 3) := by
  have h := (scaling_constant j s hj).mul (W_first 2 s j (by decide) hs hj)
  simpa only [coordinate,zero_mul,zero_add,scaling_direction] using h

def affineCoordinate (j r : ℕ) : ℚ⟦X⟧ :=
  coordinate j (r-1)-C ((r:ℚ)-3)*coordinate j 3

theorem affineCoordinate_first (j r : ℕ) (hj : 0 < j) (hr : 5 ≤ r) :
    First (2*j-1) (affineCoordinate j r) (affineHarmonic r) := by
  have hy : First (2*j-1) (coordinate j (r-1)) (normalized r-normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      coordinate_first j (r-1) hj (by omega)
  have h := hy.sub ((First.rational_constant (by omega : 0 < 2*j-1) ((r:ℚ)-3)).mul
    (coordinate_first j 3 hj (by decide)))
  convert h using 1
  · rfl
  · simp only [affineHarmonic,zero_mul,zero_add,map_sub,map_natCast,map_ofNat]
    ring

theorem harmonic_invariant (j r : ℕ) (hj : 2 ≤ j) (hr : 0 < r) :
    First (2*j-1) (affineHarmonic r) 0 :=
  (First.of_full (affineHarmonic_first r hr)).raise (by omega)

theorem reference_invariant (j : ℕ) (hj : 2 ≤ j) : First (2*j-1) a 0 :=
  (First.of_full a_first).raise (by omega)

end
end BinomialPowerSums.Coincident.HigherIndex
