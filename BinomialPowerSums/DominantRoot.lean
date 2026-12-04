import BinomialPowerSums.MomentSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # A limiting shift ratio forces a root of the characteristic polynomial -/

namespace BinomialPowerSums.Moment

open Finset Filter Topology Polynomial

private theorem normalized_eval (p : ℂ[X]) (D : ℕ) (hd : p.natDegree ≤ D) :
    Tendsto (fun n : ℕ ↦ p.eval (n:ℂ) / (n:ℂ)^D) atTop (𝓝 (p.coeff D)) := by
  have hreal : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv : Tendsto (fun n : ℕ ↦ (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using hreal.ofReal
  have hsum := tendsto_finsetSum (range (D+1)) (fun j _ ↦
    (hInv.pow (D-j)).const_mul (p.coeff j))
  have he : (∑ j ∈ range (D+1), p.coeff j * (0:ℂ)^(D-j)) = p.coeff D := by
    rw [sum_eq_single D]
    · simp
    · intro j hj hjD
      have h : 0 < D-j := by simp only [mem_range] at hj; omega
      simp [zero_pow h.ne']
    · simp
  rw [he] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [eval_eq_sum_range' (n := D+1) (by omega : p.natDegree < D+1), sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ D := mem_range_succ_iff.mp hj
  have he' : (n:ℂ)^D = (n:ℂ)^j * (n:ℂ)^(D-j) := by rw [← pow_add, Nat.add_sub_of_le hj']
  rw [he', inv_pow]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- One may take limits along any cofinal family of row indices. This
includes, for example, even rows when the torus symbol changes sign. -/
theorem leadingColumn_root_of_shift_limits {M D : ℕ} (p : Fin (M+1) → ℂ[X])
    (hd : ∀ j, (p j).natDegree ≤ D) (u : ℕ → ℂ) (z : ℂ) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ) * u (n+j.val) = 0)
    (hlim : ∀ j : Fin (M+1), Tendsto (fun n ↦ u (a n+j.val) / u (a n)) atTop (𝓝 (z^j.val))) :
    (leadingColumn p D).IsRoot z := by
  have h := tendsto_finsetSum univ (fun j _ ↦ ((normalized_eval (p j) D (hd j)).comp ha).mul (hlim j))
  have hz : (fun n ↦ ∑ j, (((p j).eval (a n:ℂ) / (a n:ℂ)^D) * (u (a n+j.val) / u (a n)))) =ᶠ[atTop]
      fun _ ↦ (0:ℂ) := by
    filter_upwards [ha.eventually hu] with n hn
    calc
      _ = (∑ j, (p j).eval (a n:ℂ) * u (a n+j.val)) / ((a n:ℂ)^D * u (a n)) := by
        rw [sum_div]; apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [hn, zero_div]
  have hroot := tendsto_nhds_unique h (tendsto_const_nhds.congr' hz.symm)
  simpa [IsRoot, leadingColumn, eval_finsetSum] using hroot

/-- A nonzero eventual ratio limit is not necessary: a zero limit is also a
characteristic root for a sequence with nonzero terms on a tail. -/
theorem leadingColumn_root_of_ratio {M D : ℕ} (p : Fin (M+1) → ℂ[X])
    (hd : ∀ j, (p j).natDegree ≤ D) (u : ℕ → ℂ) (z : ℂ)
    (hn : ∀ᶠ n in atTop, u n ≠ 0)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*u (n+j.val) = 0)
    (hr : Tendsto (fun n ↦ u (n+1)/u n) atTop (𝓝 z)) : (leadingColumn p D).IsRoot z := by
  apply leadingColumn_root_of_shift_limits p hd u z tendsto_id hu
  have h (k : ℕ) : Tendsto (fun n ↦ u (n+k)/u n) atTop (𝓝 (z^k)) := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero]
      exact tendsto_const_nhds.congr' (hn.mono fun n h ↦ (div_self h).symm)
    | succ k ih =>
      rw [pow_succ]
      apply (ih.mul (hr.comp (tendsto_add_atTop_nat k))).congr'
      filter_upwards [(tendsto_add_atTop_nat k).eventually hn] with n h
      change u (n+k) / u n * (u (n+k+1) / u (n+k)) = u (n+(k+1)) / u n
      rw [← Nat.add_assoc]
      field_simp
  exact fun j ↦ h j.val

end BinomialPowerSums.Moment
