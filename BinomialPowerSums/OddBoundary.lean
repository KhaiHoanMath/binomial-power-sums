import BinomialPowerSums.DeformedRows
import BinomialPowerSums.PolynomialResidues

/-! # The vanishing extra companion for odd alternating exponents -/

namespace BinomialPowerSums.OddBoundary

open Finset PowerSeries Companions
open DeformedRows (amplitude amplitude_left amplitude_right)

noncomputable section

private abbrev Series := PowerSeries ℚ

private def denominator (N k : ℕ) : Series :=
  ∏ l ∈ range (N+1), if l = k then 1 else C ((k:ℚ)-l)-X

/-- The deformation amplitude clears precisely the factors belonging to the
other poles of the factorial quotient. -/
private theorem amplitude_denominator (N k : ℕ) (hk : k ≤ N) :
    amplitude N k * denominator N k = (-1:Series)^(N-k) * (N.factorial:Series) := by
  induction N generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    simp [denominator,amplitude,side]
  | succ N ih =>
    cases k with
    | zero =>
      have e : denominator (N+1) 0 = denominator N 0 * -(C ((N:ℚ)+1)+X) := by
        rw [denominator,prod_range_succ]
        simp [denominator]
        ring_nf
        simp
      have h := amplitude_right N 0 (Nat.zero_le _)
      simp only [Nat.cast_zero,sub_zero] at h
      rw [e, show amplitude (N+1) 0 * (denominator N 0 * -(C ((N:ℚ)+1)+X)) =
        -(amplitude (N+1) 0*(C ((N:ℚ)+1)+X))*denominator N 0 by ring, h]
      rw [show -(C ((N:ℚ)+1)*amplitude N 0)*denominator N 0 =
        -C ((N:ℚ)+1)*(amplitude N 0*denominator N 0) by ring, ih _ (Nat.zero_le _)]
      simp [Nat.factorial_succ,pow_succ]
      ring
    | succ k =>
      have e : denominator (N+1) (k+1) = (C ((k:ℚ)+1)-X) * denominator N k := by
        rw [denominator,prod_range_succ']
        simp only [Nat.zero_ne_add_one,if_false,Nat.cast_zero,sub_zero,Nat.cast_succ,
          Nat.add_right_cancel_iff,add_sub_add_right_eq_sub,denominator]
        ring
      rw [e, ← mul_assoc, amplitude_left, mul_assoc, ih k (by omega)]
      simp [Nat.factorial_succ]
      ring

private theorem denominator_fin {N : ℕ} (i : Fin (N+1)) :
    denominator N i.val = ∏ j ∈ univ.erase i, (C ((i.val:ℚ)-(j.val:ℚ))-X : Series) := by
  unfold denominator
  rw [← Fin.prod_univ_eq_prod_range (fun l => if l = i.val then (1:Series) else C ((i.val:ℚ)-l)-X)]
  rw [← Finset.mul_prod_erase univ (fun j : Fin (N+1) =>
    if j.val = i.val then (1:Series) else C ((i.val:ℚ)-(j.val:ℚ))-X) (mem_univ i)]
  simp only [if_true,one_mul]
  apply prod_congr rfl
  intro j hj
  rw [if_neg (fun e => (mem_erase.mp hj).1 (Fin.ext e))]

/-- In every signed row, the coefficient in degree `2j` vanishes when the
exponent is `2j+1` and `j > 0`. -/
theorem signed_row_boundary (N j : ℕ) (hj : 0 < j) :
    coeff (2*j) (Companions.row (-1) (2*j+1) N reciprocalWeight) = 0 := by
  let r := 2*j+1
  let A := (-1:ℚ)^N*(N.factorial:ℚ)^r
  let F (i : Fin (N+1)) := (-1:Series)^i.val*(amplitude N i.val)^r
  have hs : ∑ i, coeff (2*j) (F i) = 0 := by
    apply sum_residue_coeff_zero N (2*j) (by omega) A
    intro i
    rw [Finset.prod_pow, ← denominator_fin]
    change (-1:Series)^i.val * amplitude N i.val ^ r * denominator N i.val ^ r = C A
    rw [mul_assoc, ← mul_pow, amplitude_denominator N _ (by have := i.isLt; omega),
      mul_pow, pow_right_comm (-1:Series) (N-i.val) r]
    have ho : Odd r := ⟨j,by simp [r,two_mul]⟩
    rw [ho.neg_one_pow,← mul_assoc,← pow_add,
      Nat.add_sub_of_le (by have := i.isLt; omega : i.val ≤ N)]
    simp [A]
  rw [← DeformedRows.row_one]
  change coeff (2*j) (∑ k ∈ range (N+1), ((-1:ℤ):Series)^k * amplitude N k ^ (2*j+1) *
    (1:Polynomial ℚ).eval₂ C (DeformedRows.node N k)) = 0
  simp only [Polynomial.eval₂_one,mul_one,Int.cast_neg,Int.cast_one,map_sum]
  rwa [← Fin.sum_univ_eq_sum_range (fun k => coeff (2*j) ((-1:Series)^k * amplitude N k ^ (2*j+1)))]

/-- The additional alternating coefficient at odd exponent is identically
zero, including `n = 0`. -/
theorem alternating_odd_boundary (j : ℕ) (hj : 0 < j) (n : ℕ) :
    alternatingCompanion (2*j+1) j n = 0 := by
  unfold alternatingCompanion alternatingSeries
  rw [show (-1:Series)^n = C ((-1:ℚ)^n) by simp, coeff_C_mul, signed_row_boundary _ _ hj, mul_zero]

end
end BinomialPowerSums.OddBoundary
