import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Linear independence from distinct dominant exponential bases -/
namespace BinomialPowerSums
open Finset Filter
open scoped Topology

/-- A family of sequences with nonzero limits after division by strictly
increasing positive exponential bases is linearly independent. -/
theorem linearIndependent_of_exponential_limits
    (f : ℕ → ℕ → ℝ) (b c : ℕ → ℝ)
    (hb : StrictMono b) (hbpos : ∀ n, 0 < b n) (hc : ∀ n, c n ≠ 0)
    (hl : ∀ n, Tendsto (fun r : ℕ ↦ f n r/(b n)^r) atTop (𝓝 (c n))) :
    LinearIndependent ℝ f := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra hai
  let t := s.filter fun j ↦ a j ≠ 0
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := t.max'_mem ht
  have ham : a m ≠ 0 := (mem_filter.mp hm).2
  have hsum (r : ℕ) : ∑ j ∈ t, a j * f j r = 0 := by
    have h := congrFun ha r
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    rw [← h]
    apply sum_subset (filter_subset _ _)
    intro j hj hjt
    have hz : a j = 0 := by
      by_contra hne
      exact hjt (mem_filter.mpr ⟨hj,hne⟩)
    simp [hz]
  have hterm (j : ℕ) (hj : j ∈ t) :
      Tendsto (fun r : ℕ ↦ (a j * f j r)/(b m)^r) atTop
        (𝓝 (if j=m then a m*c m else 0)) := by
    by_cases he : j=m
    · subst j
      simpa only [mul_div_assoc,ite_true] using (hl m).const_mul (a m)
    · have hjm : j < m := lt_of_le_of_ne (t.le_max' j hj) he
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hbpos j).le (hbpos m).le)
        ((div_lt_one (hbpos m)).mpr (hb hjm))
      have h := ((hl j).mul hp).const_mul (a j)
      simp only [mul_zero] at h
      rw [if_neg he]
      convert h using 1
      ext r
      rw [div_pow]
      field_simp [(hbpos j).ne',(hbpos m).ne']
  have hh := tendsto_finsetSum t hterm
  have hlim : (∑ j ∈ t, if j=m then a m*c m else (0:ℝ)) = a m*c m := by
    simp only [sum_ite_eq',if_pos hm]
  rw [hlim] at hh
  have hz : Tendsto (fun r : ℕ ↦ ∑ j ∈ t, (a j*f j r)/(b m)^r)
      atTop (𝓝 (0:ℝ)) := by
    have he (r : ℕ) : (∑ j ∈ t, (a j*f j r)/(b m)^r) = 0 := by
      rw [← sum_div,hsum,zero_div]
    simp only [he]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique hh hz
  exact (mul_ne_zero ham (hc m)) he

end BinomialPowerSums
