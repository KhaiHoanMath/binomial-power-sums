import BinomialPowerSums.Companions
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Norm

/-! # Archimedean bounds for the deformed binomial coefficients

For a fixed degree cutoff `d`, the supremum of the first `d+1` coefficients
of a product is bounded by `d+1` times the product of the two suprema.
Applying this to the geometric factors gives exponential bounds in the row
index for each of the two rational companion spaces.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private def BoundedThrough (d : ℕ) (f : PowerSeries ℚ) (A : ℚ) : Prop :=
  ∀ i ≤ d, |coeff i f| ≤ A

private theorem bounded_one (d : ℕ) : BoundedThrough d 1 1 := by
  intro i _
  simp only [coeff_one]
  split_ifs <;> norm_num

private theorem bounded_mul {d : ℕ} {f g : PowerSeries ℚ} {A B : ℚ}
    (hf : BoundedThrough d f A) (hg : BoundedThrough d g B) :
    BoundedThrough d (f*g) ((d+1)*A*B) := by
  have hA := (abs_nonneg _).trans (hf 0 d.zero_le)
  have hB := (abs_nonneg _).trans (hg 0 d.zero_le)
  intro i hi
  rw [coeff_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ antidiagonal i, A * B := by
      apply sum_le_sum
      intro p hp
      rw [abs_mul]
      gcongr
      · exact hf _ ((Finset.HasAntidiagonal.antidiagonal.fst_le hp).trans hi)
      · exact hg _ ((Finset.HasAntidiagonal.antidiagonal.snd_le hp).trans hi)
    _ = (i+1) * (A*B) := by simp [Nat.card_antidiagonal]
    _ ≤ (d+1) * (A*B) := by gcongr
    _ = _ := by ring

private theorem bounded_pow {d : ℕ} {f : PowerSeries ℚ} {A : ℚ}
    (hf : BoundedThrough d f A) (r : ℕ) : BoundedThrough d (f^r) (((d+1)*A)^r) := by
  induction r with
  | zero => simpa using bounded_one d
  | succ r ih =>
    rw [pow_succ, pow_succ]
    convert bounded_mul ih hf using 1
    ring

private theorem bounded_side {d : ℕ} {w : ℕ → ℚ} (hw : ∀ i, |w i| ≤ 1) (k : ℕ) :
    BoundedThrough d (side w k) ((d+1)^k) := by
  induction k with
  | zero => simpa [side] using bounded_one d
  | succ k ih =>
    have hg : BoundedThrough d (geometric (w k)) 1 := by
      intro b _
      simpa [abs_pow] using pow_le_one₀ (abs_nonneg _) (hw k) (n := b)
    have hm := bounded_mul ih hg
    rw [side, prod_range_succ, pow_succ]
    simpa only [side, mul_one, mul_comm ((d : ℚ)+1)] using hm

/-- A uniform exponential base for the coefficients through degree `d` of row `N`. -/
def heightBase (r d : ℕ) : ℚ := 2 * (2 * (d+1)^2)^r

private theorem heightBase_one_le (r d : ℕ) : 1 ≤ heightBase r d := by
  unfold heightBase
  have h : 1 ≤ 2 * ((d:ℚ)+1)^2 := by nlinarith [show 0 ≤ (d:ℚ) by positivity]
  linarith [one_le_pow₀ h (n := r)]

/-- A simultaneous archimedean bound on all coefficients through degree `d`. -/
theorem row_height_bound (e : ℤ) (he : |(e:ℚ)| ≤ 1) (r N d : ℕ) (w : ℕ → ℚ)
    (hw : ∀ i, |w i| ≤ 1) {i : ℕ} (hi : i ≤ d) :
    |coeff i (row e r N w)| ≤ heightBase r d ^ (N+1) := by
  let D : ℚ := d+1
  have hD : 1 ≤ D := by dsimp [D]; linarith [show 0 ≤ (d:ℚ) by positivity]
  have h2 : (1:ℚ) ≤ 2 := by norm_num
  have hstep (k : ℕ) (hk : k ≤ N) :
      BoundedThrough d ((side w k * side (fun h ↦ -w h) (N-k)) ^ r) ((D^(N+2))^r) := by
    have hn : ∀ h, |-w h| ≤ 1 := by simpa only [abs_neg] using hw
    have H := bounded_pow (bounded_mul (bounded_side (d := d) hw k) (bounded_side hn (N-k))) r
    change BoundedThrough d _ ((D*(D * D^k * D^(N-k)))^r) at H
    convert H using 1
    congr 1
    rw [show N+2 = k+(N-k)+2 by omega, pow_add, pow_add]
    ring
  have hc (k : ℕ) : |((e^k * (N.choose k:ℤ)^r : ℤ):ℚ)| ≤ ((2:ℚ)^N)^r := by
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (by positivity : (0:ℚ) ≤ N.choose k)]
    have he' := pow_le_one₀ (abs_nonneg _) he (n := k)
    calc
      _ ≤ 1 * ((N.choose k : ℚ)^r) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr; exact_mod_cast Nat.choose_le_two_pow N k
  unfold row
  rw [map_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (N+1), ((2:ℚ)^N)^r * (D^(N+2))^r := by
      apply sum_le_sum
      intro k hk
      rw [← map_intCast (C (R := ℚ)) (e^k * (N.choose k:ℤ)^r), coeff_C_mul, abs_mul]
      exact mul_le_mul (hc k) (hstep k (mem_range_succ_iff.mp hk) i hi) (abs_nonneg _) (by positivity)
    _ = (N+1) * (((2:ℚ)^N * D^(N+2))^r) := by simp [mul_pow]
    _ ≤ 2^(N+1) * (((2:ℚ)^(N+1) * (D^2)^(N+1))^r) := by
      gcongr
      · exact_mod_cast (N+1).lt_two_pow_self.le
      · omega
      · rw [← pow_mul]; exact pow_le_pow_right₀ hD (by omega)
    _ = _ := by simp only [heightBase, D, mul_pow, ← pow_mul]; rw [Nat.mul_comm (N+1) r, Nat.mul_right_comm 2 (N+1) r]

private theorem abs_reciprocalWeight (i : ℕ) : |reciprocalWeight i| ≤ 1 := by
  rw [reciprocalWeight, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by norm_cast; omega)

theorem ordinaryCompanion_height {j J : ℕ} (hj : j ≤ J) (r n : ℕ) :
    |ordinaryCompanion r j n| ≤ heightBase r (2*J) ^ (n+1) :=
  row_height_bound 1 (by norm_num) r n (2*J) reciprocalWeight abs_reciprocalWeight (by omega)

theorem alternatingCompanion_height {j J : ℕ} (hj : j ≤ J) (r n : ℕ) :
    |alternatingCompanion r j n| ≤ (heightBase r (2*J)^2)^(n+1) := by
  have hn : (-1:PowerSeries ℚ)^n = C ((-1:ℚ)^n) := by simp
  rw [alternatingCompanion, alternatingSeries, hn, coeff_C_mul, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul]
  refine (row_height_bound (-1) (by norm_num) r (2*n) (2*J) reciprocalWeight abs_reciprocalWeight (by omega)).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (heightBase_one_le ..) (by omega)

/-- The coefficient-height condition for a power series with rational coefficients. -/
def HasExponentialHeight (u : ℕ → ℚ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n, |u n| ≤ (C:ℚ)^(n+1)

private theorem combination_height {ι : Type*} (t : Finset ι) (c : ι → ℚ) (u : ι → ℕ → ℚ) {B : ℚ}
    (hB : 1 ≤ B) (hu : ∀ j ∈ t, ∀ n, |u j n| ≤ B^(n+1)) :
    HasExponentialHeight (fun n ↦ ∑ j ∈ t, c j * u j n) := by
  let A := max 1 (∑ j ∈ t, |c j|)
  have hA : 1 ≤ A := le_max_left ..
  obtain ⟨C,hC⟩ := exists_nat_ge (A*B)
  have h1 : (1:ℚ) ≤ C := (one_le_mul_of_one_le_of_one_le hA hB).trans hC
  refine ⟨C, (by exact_mod_cast (lt_of_lt_of_le zero_lt_one h1) : 0 < C), fun n ↦ ?_⟩
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j ∈ t, |c j| * B^(n+1) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      gcongr
      exact hu _ hj _
    _ = (∑ j ∈ t, |c j|) * B^(n+1) := (sum_mul ..).symm
    _ ≤ A^(n+1) * B^(n+1) := by
      gcongr
      exact (le_max_right ..).trans (show A ≤ A^(n+1) from le_self_pow₀ hA (by omega))
    _ ≤ _ := by rw [← mul_pow]; gcongr

/-- Every finite rational linear combination of ordinary companions has exponential height. -/
theorem ordinary_combination_height (r J : ℕ) (c : ℕ → ℚ) :
    HasExponentialHeight (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :=
  combination_height (range (J+1)) c _ (heightBase_one_le r (2*J)) (fun _ hj _ ↦ ordinaryCompanion_height (mem_range_succ_iff.mp hj) ..)

/-- Every finite rational linear combination of alternating companions has exponential height. -/
theorem alternating_combination_height (r J : ℕ) (c : ℕ → ℚ) :
    HasExponentialHeight (fun n ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) :=
  combination_height (range (J+1)) c _ (one_le_pow₀ (heightBase_one_le r (2*J)))
    (fun _ hj _ ↦ alternatingCompanion_height (mem_range_succ_iff.mp hj) ..)

/-- Exponential height is unchanged under finite rational changes to a sequence. -/
theorem HasExponentialHeight.congr_eventually {u v : ℕ → ℚ}
    (hu : HasExponentialHeight u) (h : u =ᶠ[Filter.atTop] v) : HasExponentialHeight v := by
  obtain ⟨B,hB,hu⟩ := hu
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨A,hA⟩ := exists_nat_ge (∑ i ∈ range N, |v i|)
  refine ⟨max A B, hB.trans_le (le_max_right ..), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · rw [← hN n hn]
    exact (hu n).trans (by gcongr; exact_mod_cast le_max_right A B)
  · have hle : |v n| ≤ ∑ i ∈ range N, |v i| := single_le_sum (fun i _ ↦ abs_nonneg (v i))
        (mem_range.mpr (by omega : n < N))
    have h1 : 1 ≤ (max A B : ℕ) := by omega
    exact (hle.trans hA).trans ((by exact_mod_cast le_max_left A B : (A:ℚ) ≤ (max A B : ℕ)).trans
      (le_self_pow₀ (by exact_mod_cast h1) (by omega)))

/-- Archimedean height on any finite ordinary companion space. -/
theorem ordinary_fin_height (r m : ℕ) (c : Fin m → ℚ) :
    HasExponentialHeight (fun n ↦ ∑ j, c j * ordinaryCompanion r j.val n) :=
  combination_height univ c _ (heightBase_one_le r (2*m))
    (fun j _ _ ↦ ordinaryCompanion_height j.isLt.le ..)

/-- Archimedean height on any finite alternating companion space. -/
theorem alternating_fin_height (r m : ℕ) (c : Fin m → ℚ) :
    HasExponentialHeight (fun n ↦ ∑ j, c j * alternatingCompanion r j.val n) :=
  combination_height univ c _ (one_le_pow₀ (heightBase_one_le r (2*m)))
    (fun j _ _ ↦ alternatingCompanion_height j.isLt.le ..)

/-- One exponential bound works simultaneously for every complex embedding. -/
theorem HasExponentialHeight.conjugates {u : ℕ → ℚ} (hu : HasExponentialHeight u) :
    ∃ C : ℕ, 0 < C ∧ ∀ (σ : ℚ →+* ℂ) (n : ℕ), ‖σ (u n)‖ ≤ (C : ℝ)^(n+1) := by
  obtain ⟨C,hC,hu⟩ := hu
  refine ⟨C,hC,fun σ n ↦ ?_⟩
  rw [show σ (u n) = (u n : ℂ) by exact map_ratCast σ (u n), Complex.norm_ratCast, ← Rat.cast_abs]
  exact_mod_cast hu n

end
end BinomialPowerSums.Companions
