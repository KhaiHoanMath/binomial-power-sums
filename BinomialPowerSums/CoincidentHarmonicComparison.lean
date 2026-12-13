import BinomialPowerSums.CoincidentHarmonicAsymptotics
import Mathlib.NumberTheory.Harmonic.Defs

/-! # Comparing harmonic means under binomial powers

The symmetric harmonic weight decreases towards the center of a binomial
row. Increasing the exponent therefore decreases its weighted mean.
This is a finite rational inequality; no analytic limit is assumed.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset Companions
noncomputable section

private theorem weighted_comparison {ι : Type*} (s : Finset ι)
    (w a b : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, (a i-a j)*(b i-b j) ≤ 0) :
    (∑ i ∈ s,w i) * (∑ i ∈ s,w i*a i*b i) ≤
      (∑ i ∈ s,w i*a i) * (∑ i ∈ s,w i*b i) := by
  have h : (∑ i ∈ s, ∑ j ∈ s,
      w i*w j*((a i-a j)*(b i-b j))) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    apply sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i hi) (hw j hj))
      (hab i hi j hj)
  have he : (∑ i ∈ s, ∑ j ∈ s,
      w i*w j*((a i-a j)*(b i-b j))) =
      2*((∑ i ∈ s,w i)*(∑ i ∈ s,w i*a i*b i)-
        (∑ i ∈ s,w i*a i)*(∑ i ∈ s,w i*b i)) := by
    simp_rw [show ∀ i j, w i*w j*((a i-a j)*(b i-b j)) =
      (w i*a i*b i)*w j-(w i*a i)*(w j*b j)-
        (w i*b i)*(w j*a j)+w i*(w j*a j*b j) by intros; ring]
    simp_rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
    ring
  rw [he] at h
  linarith

def symmetricWeight (n k : ℕ) : ℚ :=
  _root_.harmonic n - (_root_.harmonic k+_root_.harmonic (n-k))/2

theorem symmetricWeight_symm {n k : ℕ} (hk : k ≤ n) :
    symmetricWeight n (n-k) = symmetricWeight n k := by
  simp only [symmetricWeight,Nat.sub_sub_self hk]
  ring

theorem symmetricWeight_step {n k : ℕ} (hk : k < n/2) :
    symmetricWeight n (k+1) ≤ symmetricWeight n k := by
  have hnk : n-k=(n-(k+1))+1 := by omega
  have hle : ((n-k:ℕ):ℚ)⁻¹ ≤ ((k+1:ℕ):ℚ)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast (show k+1 ≤ n-k by omega)
  unfold symmetricWeight
  rw [harmonic_succ,hnk,harmonic_succ]
  have he : (((n-(k+1))+1:ℕ):ℚ)⁻¹ = ((n-k:ℕ):ℚ)⁻¹ := by rw [← hnk]
  rw [he]
  linarith

theorem symmetricWeight_antitone {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) :
    symmetricWeight n b ≤ symmetricWeight n a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (symmetricWeight_step (by omega)).trans (ih (by omega))

private theorem choose_mono_middle {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem centered_half {n k : ℕ} (hk : k ≤ n) : min k (n-k) ≤ n/2 := by omega

private theorem choose_centered {n k : ℕ} (hk : k ≤ n) :
    n.choose (min k (n-k)) = n.choose k := by
  by_cases h : k ≤ n-k
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega),Nat.choose_symm hk]

private theorem weight_centered {n k : ℕ} (hk : k ≤ n) :
    symmetricWeight n (min k (n-k)) = symmetricWeight n k := by
  by_cases h : k ≤ n-k
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega),symmetricWeight_symm hk]

theorem choose_weight_antivary (n q : ℕ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ((n.choose i:ℚ)^q-(n.choose j:ℚ)^q)*
      (symmetricWeight n i-symmetricWeight n j) ≤ 0 := by
  rw [← choose_centered hi,← choose_centered hj,
    ← weight_centered hi,← weight_centered hj]
  rcases le_total (min i (n-i)) (min j (n-j)) with h | h
  · apply mul_nonpos_of_nonpos_of_nonneg
    · apply sub_nonpos.mpr
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast choose_mono_middle h (centered_half hj)
    · exact sub_nonneg.mpr (symmetricWeight_antitone h (centered_half hj))
  · apply mul_nonpos_of_nonneg_of_nonpos
    · apply sub_nonneg.mpr
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast choose_mono_middle h (centered_half hi)
    · exact sub_nonpos.mpr (symmetricWeight_antitone h (centered_half hi))

theorem raw_symmetric (r n : ℕ) :
    raw r n = ∑ k ∈ range (n+1),(n.choose k:ℚ)^r*symmetricWeight n k := by
  have hreflect : (∑ k ∈ range (n+1),(n.choose k:ℚ)^r*_root_.harmonic (n-k)) =
      ∑ k ∈ range (n+1),(n.choose k:ℚ)^r*_root_.harmonic k := by
    have h := sum_range_reflect (fun k ↦ (n.choose k:ℚ)^r*_root_.harmonic k) (n+1)
    simp only [Nat.add_sub_cancel] at h
    convert h using 1
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk)]
  unfold raw harmonicWeight symmetricWeight
  change (∑ k ∈ range (n+1),(n.choose k:ℚ)^r*
    (_root_.harmonic n-_root_.harmonic k)) = _
  simp_rw [mul_sub,← mul_div_assoc,mul_add,sum_sub_distrib,← sum_div,sum_add_distrib]
  rw [hreflect]
  ring

/-- The finite harmonic mean for any positive exponent is bounded by
the mean for the ordinary binomial distribution. -/
theorem raw_mean_le_binomial (r n : ℕ) (hr : 1 ≤ r) :
    raw r n * (ordinary 1 n:ℚ) ≤ raw 1 n * (ordinary r n:ℚ) := by
  have h := weighted_comparison (range (n+1))
    (fun k ↦ (n.choose k:ℚ)) (fun k ↦ (n.choose k:ℚ)^(r-1))
    (symmetricWeight n) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i hi j hj ↦ choose_weight_antivary n (r-1)
      (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj))
  have hp (k : ℕ) : (n.choose k:ℚ)*(n.choose k:ℚ)^(r-1)=(n.choose k:ℚ)^r := by
    rw [← pow_succ',Nat.sub_add_cancel hr]
  simp_rw [hp] at h
  rw [← raw_symmetric r n] at h
  have hraw : (∑ k ∈ range (n+1),(n.choose k:ℚ)*symmetricWeight n k)=raw 1 n := by
    rw [raw_symmetric]
    simp only [pow_one]
  rw [hraw] at h
  have ho (q : ℕ) : (ordinary q n:ℚ)=∑ k ∈ range (n+1),(n.choose k:ℚ)^q := by
    simp only [ordinary,Nat.cast_sum,Nat.cast_pow]
  rw [ho r,ho 1]
  simpa only [pow_one,mul_comm] using h

end
end BinomialPowerSums.Coincident.HarmonicRank
