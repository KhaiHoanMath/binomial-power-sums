import BinomialPowerSums.DominantRoot
import BinomialPowerSums.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The dominant ordinary characteristic root

Dividing the ordinary row sums by `(2^r)^n` gives a decreasing positive
sequence with a polynomial lower bound. For each fixed shift width it has
arbitrarily long-indexed windows with ratios as close to one as desired.
These windows force the root `2^r` for every complex polynomial recurrence.
-/

namespace BinomialPowerSums.Moment

open Finset Filter Topology Polynomial

private theorem flat_window (a : ℕ → ℝ) (r M : ℕ) (hpos : ∀ n, 0 < a n)
    (hlo : ∀ n : ℕ, 1 ≤ ((n:ℝ)+1)^r * a n) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (N : ℕ) :
    ∃ n ≥ N, c < a (n+M)/a n := by
  by_contra! h
  have hiter (t : ℕ) : a (N+t*M) ≤ a N * c^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ha := (div_le_iff₀ (hpos (N+t*M))).mp (h (N+t*M) (by omega))
      calc
        _ = a (N+t*M+M) := by rw [Nat.succ_mul, Nat.add_assoc]
        _ ≤ c * a (N+t*M) := ha
        _ ≤ c * (a N * c^t) := mul_le_mul_of_nonneg_left ih hc
        _ = _ := by rw [pow_succ]; ring
  let C := ((N:ℝ) + M + 1)^r * a N
  have hsmall := (tendsto_pow_const_mul_const_pow_of_lt_one r hc hc').const_mul C
  have hsmall' : Tendsto (fun t : ℕ ↦ C * ((t:ℝ)^r * c^t)) atTop (𝓝 0) := by simpa using hsmall
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℕ)).and (hsmall'.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  have hbound : ((N+t*M:ℕ):ℝ) + 1 ≤ ((N:ℝ)+M+1)*t := by
    push_cast
    have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (sub_nonneg.mpr htR)]
  have hh : 1 ≤ C * ((t:ℝ)^r * c^t) := calc
    _ ≤ (((N+t*M:ℕ):ℝ)+1)^r * a (N+t*M) := hlo _
    _ ≤ (((N:ℝ)+M+1)*t)^r * (a N*c^t) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hbound r) (hiter t) (hpos _).le (by positivity)
    _ = _ := by rw [mul_pow]; dsimp [C]; ring
  linarith

private theorem ordinary_step_le (r n : ℕ) (hr : 0 < r) :
    ordinary r (n+1) ≤ 2^r * ordinary r n := by
  have hsplit : (∑ k ∈ range (n+1), (n.choose (k+1))^r) + 1 = ordinary r n := by
    unfold ordinary
    have h := sum_range_succ' (fun k ↦ (n.choose k)^r) n
    rw [sum_range_succ (fun k ↦ n.choose (k+1)^r) n]
    simpa [zero_pow hr.ne'] using h.symm
  have hsum : ordinary r (n+1) = 1 + ∑ k ∈ range (n+1), (n.choose k + n.choose (k+1))^r := by
    unfold ordinary
    rw [sum_range_succ']
    simp [Nat.choose_succ_succ, add_comm]
  rw [hsum]
  have hh := sum_le_sum (s := range (n+1)) (fun i _ ↦ add_pow_le (Nat.zero_le (n.choose i))
    (Nat.zero_le (n.choose (i+1))) r)
  rw [← mul_sum, sum_add_distrib] at hh
  have hr' : 2^r = 2^(r-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hr]
  have hp : 1 ≤ 2^(r-1) := Nat.one_le_pow _ _ (by decide)
  change (∑ i ∈ range (n+1), (n.choose i + n.choose (i+1))^r) ≤
    2^(r-1) * (ordinary r n + _) at hh
  rw [hr']
  nlinarith [Nat.mul_le_mul_left (2^(r-1)) hsplit.le]

private theorem ordinary_lower (r n : ℕ) : (2^r)^n ≤ (n+1)^r * ordinary r n := by
  have hm : 2^n ≤ (n+1)*n.choose (n/2) := by
    rw [← Nat.sum_range_choose]
    simpa [Nat.mul_comm] using (sum_le_sum (s := range (n+1)) (fun i _ ↦ Nat.choose_le_middle i n))
  have hmid : n.choose (n/2)^r ≤ ordinary r n :=
    single_le_sum (f := fun i ↦ n.choose i^r) (fun i _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
  calc
    _ = (2^n)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((n+1)*n.choose (n/2))^r := Nat.pow_le_pow_left hm _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hmid

/-- In every nonzero exponent, the ordinary spectrum value at `k=0` is a root
of the principal polynomial of *every* eventual polynomial recurrence. -/
theorem ordinary_dominant_characteristic_root (r : ℕ) (hr : 0 < r)
    {M D : ℕ} (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0) :
    (leadingColumn p D).IsRoot ((2:ℂ)^r) := by
  let b : ℝ := 2^r
  let a (n : ℕ) : ℝ := (ordinary r n : ℝ)/b^n
  have hb : 0 < b := by dsimp [b]; positivity
  have hp (n : ℕ) : 0 < a n := div_pos (by exact_mod_cast ordinary_pos r n) (pow_pos hb n)
  have hm : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    change (ordinary r (n+1):ℝ)/b^(n+1) ≤ (ordinary r n:ℝ)/b^n
    rw [pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hb _) hb) (pow_pos hb _)]
    have hx : (ordinary r (n+1):ℝ) ≤ b*(ordinary r n:ℝ) := by dsimp [b]; exact_mod_cast ordinary_step_le r n hr
    nlinarith [mul_le_mul_of_nonneg_right hx (pow_pos hb n).le]
  have hlo (n : ℕ) : 1 ≤ ((n:ℝ)+1)^r * a n := by
    rw [show ((n:ℝ)+1)^r * a n = ((n:ℝ)+1)^r * (ordinary r n:ℝ) / b^n from by dsimp [a]; ring,
      le_div_iff₀ (pow_pos hb n), one_mul]
    dsimp [b]
    exact_mod_cast ordinary_lower r n
  have hex (k : ℕ) : ∃ n ≥ k, 1-(1/((k:ℝ)+1)) < a (n+M)/a n := by
    apply flat_window a r M hp hlo _ _ k
    · have : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    · have : 0 < 1 / ((k:ℝ)+1) := by positivity
      linarith
  choose g hg hflat using hex
  have hcof : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  apply leadingColumn_root_of_shift_limits p hd (fun n ↦ (ordinary r n : ℂ)) _ hcof hu
  intro j
  have hlim : Tendsto (fun k ↦ a (g k+j.val)/a (g k)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ ↦ 1-(1/((k:ℝ)+1))) (h := fun _ ↦ 1)
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds
    · intro k
      exact (hflat k).le.trans (div_le_div_of_nonneg_right (hm (by have := j.isLt; omega)) (hp _).le)
    · intro k
      exact (div_le_one (hp _)).mpr (hm (by omega))
  have hs := hlim.mul_const (b^j.val)
  have he : (fun k ↦ a (g k+j.val)/a (g k) * b^j.val) =
      (fun k ↦ (ordinary r (g k+j.val):ℝ) / (ordinary r (g k):ℝ)) := by
    funext k
    dsimp [a]
    rw [pow_add]
    field_simp [hb.ne']
  rw [he, one_mul] at hs
  simpa [b] using hs.ofReal

end BinomialPowerSums.Moment
