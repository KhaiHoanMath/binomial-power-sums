import BinomialPowerSums.SharedPrimeResidue
import BinomialPowerSums.SeedPositivity

/-!
# Separation of the first two ordinary residues

For fixed degree `2*j`, the ratio of the second ordinary residue to the first
is strictly increasing in the exponent. The two outer summands give a
nondecreasing contribution after normalization. The central term gives a
strict increase.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Companions SeedGrowth PowerSeries Finset

noncomputable section

/-- First ordinary residue after scaling by `(2*p)^(2*j)`, with exponent `s+1`. -/
def first (s j : ℕ) := 2^(2*j) * (2 * (s+2*j).choose s)

/-- Second ordinary residue with the same scaling. -/
def second (s j : ℕ) := 2^(s+1) * 4^j * (s+j).choose j + 2 * seedSum s j

theorem second_eq (s j : ℕ) : secondNumerator (s+1) j = (second s j : ℤ) := by
  let E := geometric (2:ℤ)^(s+1) * geometric (1:ℤ)^(s+1)
  have hminus : coeff (2*j) (geometric (-2:ℤ)^(s+1) * geometric (-1:ℤ)^(s+1)) =
      coeff (2*j) E := by
    have he : rescale (-1:ℤ) E = geometric (-2:ℤ)^(s+1) * geometric (-1:ℤ)^(s+1) := by
      simp [E, rescale_geometric]
    rw [← he, coeff_rescale, pow_mul]
    norm_num
  have hseries (r : ℕ) :
      row 1 r 2 (fun i => ((2/(i+1) : ℕ) : ℤ)) + row (-1) r 2 (fun i => ((2/(i+1) : ℕ) : ℤ)) =
      (geometric (-2) ^ r * geometric (-1) ^ r + geometric 2 ^ r * geometric 1 ^ r) +
      (geometric (-2) ^ r * geometric (-1) ^ r + geometric 2 ^ r * geometric 1 ^ r) := by
    norm_num [row, side, sum_range_succ, prod_range_succ, mul_pow]
    ring
  have he : secondNumerator (s+1) j - seedNumerator (s+1) j = 4 * (seedSum s j : ℤ) := by
    unfold secondNumerator seedNumerator
    rw [map_neg, sub_neg_eq_add, ← map_add, hseries]
    simp only [map_add, hminus, E, endpoint_coeff]
    ring
  rw [seedNumerator_eq] at he
  unfold second
  push_cast
  linarith

theorem first_pos (s j : ℕ) : 0 < first s j := by
  have hp : 0 < (s+2*j).choose s := Nat.choose_pos (by omega)
  unfold first
  positivity

private theorem advance (s v : ℕ) :
    (s+1+v).choose v * (s+1) = (s+v).choose v * (s+v+1) := by
  have h := (Nat.choose_mul_succ_eq (s+v) v).symm
  rw [show s+v+1-v = s+1 by omega] at h
  simpa only [show s+v+1 = s+1+v by omega] using h

private theorem outer_term (s v w : ℕ) :
    2^v * (s+v).choose v * (s+w).choose w * (s+(v+w)+1) ≤
      2^v * (s+1+v).choose v * (s+1+w).choose w * (s+1) := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < s+1)
  calc
    _ = 2^v * (s+v).choose v * (s+w).choose w * ((s+(v+w)+1)*(s+1)) := by ring
    _ ≤ 2^v * (s+v).choose v * (s+w).choose w * ((s+v+1)*(s+w+1)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    _ = 2^v * ((s+1+v).choose v * (s+1)) * ((s+1+w).choose w * (s+1)) := by
      rw [advance, advance]; ring
    _ = _ := by ring

private theorem outer (s j : ℕ) :
    seedSum s j * (s+2*j+1) ≤ seedSum (s+1) j * (s+1) := by
  unfold seedSum
  rw [sum_mul, sum_mul]
  apply Finset.sum_le_sum
  intro v hv
  have h := outer_term s v (2*j-v)
  rwa [Nat.add_sub_of_le (mem_range_succ_iff.mp hv)] at h

private theorem second_growth (s j : ℕ) :
    second s j * (s+2*j+1) < second (s+1) j * (s+1) := by
  unfold second
  rw [add_mul, add_mul]
  refine Nat.add_lt_add_of_lt_of_le ?_ (by
    rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (outer s j))
  have hpos : 0 < (s+j).choose j := Nat.choose_pos (by omega)
  calc
    _ < 2^(s+1) * 4^j * (s+j).choose j * (2*(s+j+1)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2^(s+1+1) * 4^j * ((s+j).choose j * (s+j+1)) := by rw [pow_succ 2 (s+1)]; ring
    _ = _ := by rw [← advance]; ring

private theorem second_step (s j : ℕ) :
    first (s+1) j * second s j < first s j * second (s+1) j := by
  have h : first (s+1) j * (s+1) = first s j * (s+2*j+1) := by
    unfold first
    rw [Nat.choose_symm_add, Nat.choose_symm_add, mul_assoc, mul_assoc 2,
      advance, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply Nat.lt_of_mul_lt_mul_right (a := s+1)
  calc
    _ = first (s+1) j * (s+1) * second s j := by ring
    _ = first s j * (second s j * (s+2*j+1)) := by rw [h]; ring
    _ < first s j * (second (s+1) j * (s+1)) :=
      Nat.mul_lt_mul_of_pos_left (second_growth s j) (first_pos s j)
    _ = _ := by ring

/-- The two ordinary prime residues separate any two distinct exponents. -/
theorem separation {s t : ℕ} (hst : s < t) (j : ℕ) :
    first t j * second s j < first s j * second t j := by
  induction t, hst using Nat.le_induction with
  | base => exact second_step s j
  | succ t _ ih =>
    apply Nat.lt_of_mul_lt_mul_right (a := first t j)
    calc
      _ = first (t+1) j * (first t j * second s j) := by ring
      _ < first (t+1) j * (first s j * second t j) :=
        Nat.mul_lt_mul_of_pos_left ih (first_pos _ _)
      _ = first s j * (first (t+1) j * second t j) := by ring
      _ < first s j * (first t j * second (t+1) j) :=
        Nat.mul_lt_mul_of_pos_left (second_step t j) (first_pos _ _)
      _ = _ := by ring

end

end BinomialPowerSums.PrimeJet.SharedPrime
