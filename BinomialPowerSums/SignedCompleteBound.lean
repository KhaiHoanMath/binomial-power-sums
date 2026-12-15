import BinomialPowerSums.SignedCompleteCoefficients

/-!
# Comparing the seed coefficient and the marked coefficient

After one step from the diagonal the two endpoint terms contribute
strictly less than three quarters of the middle term. An elementary
binomial comparison then bounds the marked coefficient.
-/

namespace BinomialPowerSums.SignedComplete

open Finset Companions SeedGrowth
noncomputable section
set_option maxHeartbeats 650000

private theorem step (s k : ℕ) :
    (s+1+k).choose k * (s+1) = (s+k).choose k * (s+k+1) := by
  have h := (Nat.choose_mul_succ_eq (s+k) k).symm
  rw [show s+k+1-k = s+1 by omega] at h
  simpa only [show s+k+1 = s+1+k by omega] using h

private theorem endpoints (s j : ℕ) (hs : 2*j < s) :
    4 * seedSum s j < 3 * (2^(s+2*j) * (s+j).choose j) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hb : seedSum s j ≤ 2^(s+2*j) * (s+j).choose j := by
    rcases (show 2*j ≤ s by omega).eq_or_lt with he|he
    · subst s
      exact (seedSum_diagonal j).le
    exact (seedSum_lt_of_base he (by
      simpa only [show 2*j+2*j=4*j by omega,show 2*j+j=3*j by omega] using
        (seedSum_diagonal j).le)).le
  have hu : 4 * seedSum (s+1) j * (s+1)^2 <
      seedSum s j * (6*(s+1)*(s+j+1)) := by
    unfold seedSum
    rw [mul_sum,sum_mul,sum_mul]
    refine sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (by omega)⟩ ?_
    intro i hi
    let l := 2*j-i
    have he : i+l=2*j := by have := mem_range.mp hi; unfold l; omega
    have hf : 4*(s+i+1)*(s+l+1) < 6*(s+1)*(s+j+1) := by
      have hh : (s+i+1)*(s+l+1) ≤ (s+j+1)^2 := by
        have heq : (s:ℤ)+l+1 = 2*(s+j+1)-(s+i+1) := by omega
        have hx : ((s:ℤ)+i+1)*(s+l+1) ≤ (s+j+1)^2 := by
          rw [heq]
          nlinarith [sq_nonneg ((i:ℤ)-j)]
        exact_mod_cast hx
      nlinarith
    have hr := Nat.mul_lt_mul_of_pos_left hf
      (show 0 < 2^i * (s+i).choose i * (s+l).choose l from
        Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega)))
    change 4 * (2^i * (s+1+i).choose i * (s+1+l).choose l) * (s+1)^2 < _
    rw [show 4 * (2^i * (s+1+i).choose i * (s+1+l).choose l) * (s+1)^2 =
      4 * 2^i * ((s+1+i).choose i * (s+1)) * ((s+1+l).choose l * (s+1)) by ring,
      step,step]
    convert hr using 1
    ring
  apply Nat.lt_of_mul_lt_mul_right (a:=(s+1)^2)
  apply hu.trans_le
  apply (Nat.mul_le_mul_right _ hb).trans
  rw [show s.succ+2*j=s+2*j+1 by omega,pow_succ]
  change _ ≤ 3 * (2^(s+2*j)*2 * (s+1+j).choose j) * (s+1)^2
  rw [show 3 * (2^(s+2*j)*2 * (s+1+j).choose j) * (s+1)^2 =
    6 * 2^(s+2*j)*((s+1+j).choose j*(s+1))*(s+1) by ring,step]
  exact le_of_eq (by ring)

private theorem diagonal (j : ℕ) (hj : 0 < j) :
    2 * (2*j+2*j).choose (2*j) ≤ 2^(2*j) * (2*j+j).choose j := by
  have hu (i : ℕ) (hi : i ≤ j) :
      (2*j+(j+i)).choose (j+i) ≤ 4^i * (2*j+j).choose j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [←Nat.add_assoc j i 1,←Nat.add_assoc (2*j) (j+i) 1]
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (j+i))
      rw [←Nat.add_one_mul_choose_eq,pow_succ]
      have hh := Nat.mul_le_mul_left (2*j+(j+i)+1) (ih (by omega))
      apply hh.trans
      nlinarith [Nat.mul_le_mul_right (4^i * (2*j+j).choose j)
        (show 2*j+(j+i)+1 ≤ 4*(j+i+1) by omega)]
  have ht := hu (j-1) (by omega)
  rw [show j+(j-1)=2*j-1 by omega] at ht
  have hs := Nat.add_one_mul_choose_eq (2*j+(2*j-1)) (2*j-1)
  rw [show 2*j+(2*j-1)+1=2*j+2*j by omega,show 2*j-1+1=2*j by omega] at hs
  rw [pow_mul,show (2:ℕ)^2=4 by decide,show 4^j=4^(j-1)*4 from
    (pow_succ 4 (j-1)).symm ▸ (by rw [Nat.sub_add_cancel hj])]
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*j by omega)
  rw [mul_assoc 2,←hs]
  nlinarith [Nat.mul_le_mul_left (2*(2*j+2*j)) ht]

private theorem comparison (s j : ℕ) (hj : 0 < j) (hs : 2*j ≤ s) :
    (s-2*j) * 2 * (s+2*j).choose (2*j) ≤ 2^s * (s+j).choose j := by
  let f (n : ℕ) := if n = 2*j then 2 else if n = 2*j+1 then 3 else 2*(n-2*j)
  suffices f s * (s+2*j).choose (2*j) ≤ 2^s * (s+j).choose j from
    (Nat.mul_le_mul_right _ (show (s-2*j)*2 ≤ f s by unfold f; split_ifs <;> omega)).trans this
  induction s,hs using Nat.le_induction with
  | base =>
    rw [show f (2*j)=2 from if_pos rfl]
    exact diagonal j hj
  | succ s hs ih =>
    have hf : 2 * f (s+1) ≤ 3*f s := by unfold f; split_ifs <;> omega
    have hx : 3*(s+2*j+1) ≤ 4*(s+j+1) := by omega
    have hy : 2*f (s+1)*(s+2*j+1) ≤ f s*(4*(s+j+1)) := by
      apply (Nat.mul_le_mul_right _ hf).trans
      apply le_trans _ (Nat.mul_le_mul_left _ hx)
      exact le_of_eq (by ring)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*(s+1) by positivity)
    rw [show f (s+1)*(s+1+2*j).choose (2*j)*(2*(s+1)) =
      2*f (s+1)*((s+1+2*j).choose (2*j)*(s+1)) by ring,step,
      show 2^(s+1)*(s+1+j).choose j*(2*(s+1)) =
      4*2^s*((s+1+j).choose j*(s+1)) by rw [pow_succ]; ring,step]
    calc
      _ = (2*f (s+1)*(s+2*j+1))*(s+2*j).choose (2*j) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hy
      _ = f s * (s+2*j).choose (2*j) * (4*(s+j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem strict_gap (s j : ℕ) (hj : 0 < j) (hs : 2*j < s) :
    ((s:ℚ)+1) * HalfBlocks.amp s j < alternatingCompanion (s+1) j 1 := by
  have hm : HalfBlocks.amp s j * ((s:ℚ)+2*j) =
      ((s:ℚ)-2*j) * choose s (2*j) := by
    have he := choose_succ s (2*j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*j),eq_div_iff (by positivity),
      Nat.cast_sub (by omega : 1 ≤ 2*j)] at he
    push_cast at he
    rw [HalfBlocks.amp,marked_coeff s j hj]
    linear_combination 2 * he
  have hc : ((s:ℚ)-2*j) * 2 * choose s (2*j) ≤ 2^s * choose s j := by
    unfold choose
    have h := comparison s j hj hs.le
    have hh := (Nat.cast_le (α:=ℚ)).mpr h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hs.le] at hh
    push_cast at hh
    exact hh
  have hq : 2 * (((s:ℚ)+1) * HalfBlocks.amp s j) ≤ 2^s * choose s j := by
    have hpos : 0 < HalfBlocks.amp s j :=
      div_pos (by exact_mod_cast halfPrimeCoefficient_pos s j hs) (by decide)
    have hj' : (1:ℚ) ≤ j := by exact_mod_cast hj
    apply le_trans _ hc
    nlinarith
  have he : 4 * (seedSum s j:ℚ) < 3 * (2^(s+2*j) * choose s j) := by
    unfold choose
    exact_mod_cast endpoints s j hs
  have hi := seedNumerator_spec (s+1) j
  rw [seedNumerator_eq] at hi
  push_cast at hi
  rw [pow_add] at he
  rw [pow_succ,show (4:ℚ)^j=2^(2*j) by rw [pow_mul]; norm_num] at hi
  unfold choose at he hq
  apply lt_of_mul_lt_mul_left _ (show (0:ℚ) ≤ 2^(2*j) by positivity)
  nlinarith only [he,hi,mul_le_mul_of_nonneg_left hq (show (0:ℚ) ≤ 2^(2*j) by positivity)]

end
end BinomialPowerSums.SignedComplete
