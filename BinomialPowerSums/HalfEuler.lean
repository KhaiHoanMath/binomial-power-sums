import BinomialPowerSums.HalfDirections
import BinomialPowerSums.AperyConstants

/-! # Euler derivatives of the two half-prime blocks

At a fixed offset in block `k`, the Euler multiplier reduces to
`n - k/2`. The iterated first block therefore has the same Euler
shift as the second block. This gives distinct weights for the
two derivations and a nonvanishing determinant at a simple zero.
-/

namespace BinomialPowerSums.HalfBlocks
open PowerSeries Filter ArithmeticTransfer PrimeJet AperyConstants
open scoped PowerSeries
noncomputable section

variable {x a b : ℚ⟦X⟧}

theorem Safe.euler (h : Safe x) : Safe (euler x) := by
  filter_upwards [h] with p g hp
  let : Fact p.Prime := ⟨hp⟩
  constructor <;> intro n hn <;> rw [coeff_euler]
  · rw [padicNorm.mul]
    exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) ((g hp).1 n hn)
  · rw [mul_left_comm,padicNorm.mul]
    exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) ((g hp).2 n hn)

private theorem m_tracks : Tracks (fun p ↦ (m p : ℚ)) (-1/2) := by
  have h := (Tracks.prime.add (Tracks.const (-1))).mul (Tracks.const (1/2))
  filter_upwards [h,eventually_gt_atTop 2] with p g hp2 hp
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2.ne'
  have he : (m p : ℚ) = ((p:ℚ)+ -1) * (1/2) := by
    rw [show m p = t from by unfold m; omega,ht]
    push_cast
    ring
  rw [he,show (-1/2 : ℚ) = (0 + -1)*(1/2) by ring]
  exact g hp

theorem AtBlock.euler {k : ℕ} (h : AtBlock k x a) :
    AtBlock k (euler x) (euler a - C ((k:ℚ)/2) * a) := by
  intro n
  have hm := ((Tracks.const k).mul m_tracks).add (Tracks.const n)
  have h' := hm.mul (h n)
  simp only [coeff_euler,map_sub,coeff_C_mul,Nat.cast_add,Nat.cast_mul]
  simp_rw [mul_left_comm (w _ ^ k)]
  rw [show (n:ℚ)*coeff n a - (k:ℚ)/2*coeff n a =
    ((k:ℚ)*(-1/2)+(n:ℚ))*coeff n a by ring]
  exact h'

theorem First.euler (h : First x a) :
    First (euler x) (euler a - C (1/2) * a) :=
  ⟨h.safe.euler,by simpa only [Nat.cast_one] using h.val.euler⟩

theorem Both.euler (h : Both x a b) :
    Both (euler x) (euler a - C (1/2) * a) (euler b - b) :=
  ⟨h.toFirst.euler,by simpa using h.second.euler⟩

theorem First.scale (h : First x a) (q : ℚ) : First (C q * x) (C q * a) := by
  have hc : First (C q) 0 := by
    apply Both.toFirst (b := 0)
    apply Both.const
    intro d
    filter_upwards [eventually_gt_atTop q.den] with p g _ _ n _
    rw [coeff_C]
    split
    · rw [den_zero_of_lt g]
      exact Nat.zero_le _
    · simp [denExponent]
  simpa only [zero_mul,zero_add] using hc.mul h

theorem Directions.euler (h : Directions x a b) :
    Directions (euler x) (euler a - C (1/2) * a) (euler b - b) := by
  obtain ⟨z,v,hz,hv,rfl⟩ := h
  have hu : First (euler a - C (1/2) * a) (euler v - v) := by
    have ht := hv.euler.add (hv.scale (-(1/2)))
    rw [map_neg,neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg,sub_sub,
      ← add_mul,← map_add,show (1/2:ℚ)+1/2 = 1 by norm_num,map_one,one_mul] at ht
    exact ht
  refine ⟨_,_,hz.euler,hu,?_⟩
  ext n
  simp only [two_mul,map_sub,map_add,coeff_euler]
  ring

private theorem euler_X (x : ℚ⟦X⟧) : euler (X * x) = X * (x + euler x) := by
  simp only [euler,Derivation.leibniz,smul_eq_mul,derivative_X,mul_one]
  ring

/-- If both components have a simple zero, the first nonzero coefficient
of their Euler determinant is minus half the product of the leading terms. -/
theorem euler_det (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    (X*a) * (euler (X*b) - X*b) ≠ (X*b) * (euler (X*a) - C (1/2) * (X*a)) := by
  intro he
  rw [euler_X,euler_X] at he
  have hh : a * euler b = b * (a + euler a - C (1/2) * a) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ)))
    linear_combination he
  have h := congrArg constantCoeff hh
  simp only [euler,map_add,map_sub,map_mul,constantCoeff_X,zero_mul,mul_zero,add_zero,
    constantCoeff_C] at h
  apply mul_ne_zero ha hb
  linear_combination -2 * h

end
end BinomialPowerSums.HalfBlocks
