import BinomialPowerSums.HarmonicCoefficient

/-! # The fourth Taylor coefficient of the ordinary deformation -/

namespace BinomialPowerSums.Companions

open Finset PowerSeries
noncomputable section

/-- The partial sum of inverse `d`-th powers. -/
def harmonicPower (d n : ℕ) : ℚ := ∑ i ∈ range n, (reciprocalWeight i)^d

private def fourCoefficients (f : PowerSeries ℚ) (a b c d : ℚ) : Prop :=
  coeff 0 f = 1 ∧ coeff 1 f = a ∧ coeff 2 f = (a^2+b)/2 ∧
    coeff 3 f = (a^3+3*a*b+2*c)/6 ∧ coeff 4 f = (a^4+6*a^2*b+3*b^2+8*a*c+6*d)/24

private theorem fourCoefficients_mul {f g : PowerSeries ℚ} {a b c d e h i j : ℚ}
    (hf : fourCoefficients f a b c d) (hg : fourCoefficients g e h i j) :
    fourCoefficients (f*g) (a+e) (b+h) (c+i) (d+j) := by
  obtain ⟨hf0,hf1,hf2,hf3,hf4⟩ := hf
  obtain ⟨hg0,hg1,hg2,hg3,hg4⟩ := hg
  unfold fourCoefficients
  constructor
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [hf0,hg0]
  constructor
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hf0,hf1,hg0,hg1,add_comm]
  constructor
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hf0,hf1,hf2,hg0,hg1,hg2]
    ring
  constructor
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hf0,hf1,hf2,hf3,hg0,hg1,hg2,hg3]
    ring
  · rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,hf0,hf1,hf2,hf3,hf4,hg0,hg1,hg2,hg3,hg4]
    ring

private theorem fourCoefficients_pow {f : PowerSeries ℚ} {a b c d : ℚ}
    (hf : fourCoefficients f a b c d) (r : ℕ) : fourCoefficients (f^r) (r*a) (r*b) (r*c) (r*d) := by
  induction r with
  | zero => norm_num [fourCoefficients, PowerSeries.coeff_one]
  | succ r ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using fourCoefficients_mul ih hf

private theorem fourCoefficients_side (w : ℕ → ℚ) (k : ℕ) :
    fourCoefficients (side w k) (∑ i ∈ range k, w i) (∑ i ∈ range k, (w i)^2)
      (∑ i ∈ range k, (w i)^3) (∑ i ∈ range k, (w i)^4) := by
  induction k with
  | zero => norm_num [side,fourCoefficients,PowerSeries.coeff_one]
  | succ k ih =>
    have hg : fourCoefficients (geometric (w k)) (w k) ((w k)^2) ((w k)^3) ((w k)^4) := by
      norm_num [fourCoefficients]
      repeat' first | constructor | ring
    simpa only [side,prod_range_succ,sum_range_succ] using fourCoefficients_mul ih hg

/-- Fourth-order moment polynomial from the first four logarithmic derivatives. -/
def fourthHarmonicMoment (r k l : ℕ) : ℚ :=
  let a := harmonic k-harmonic l
  let b := harmonicSquare k+harmonicSquare l
  let c := harmonicPower 3 k-harmonicPower 3 l
  let d := harmonicPower 4 k+harmonicPower 4 l
  (r : ℚ)^4*a^4 + 6*r^3*a^2*b + 3*r^2*b^2 + 8*r^2*a*c + 6*r*d

theorem coeff_four_deformed_factors (r k l : ℕ) :
    24*coeff 4 ((side reciprocalWeight k * side (fun i => -reciprocalWeight i) l)^r) =
      fourthHarmonicMoment r k l := by
  have h := (fourCoefficients_pow (fourCoefficients_mul
    (fourCoefficients_side reciprocalWeight k) (fourCoefficients_side (fun i => -reciprocalWeight i) l)) r).2.2.2.2
  rw [h]
  simp only [fourthHarmonicMoment,harmonicPower,harmonicSquare,harmonic,reciprocalWeight,
    neg_sq, show ∀ a : ℚ, (-a)^3= -a^3 by intro; ring,
    show ∀ a : ℚ, (-a)^4=a^4 by intro; ring, sum_neg_distrib]
  push_cast
  ring

/-- The second positive even companion is a weighted fourth harmonic moment. -/
theorem ordinaryCompanion_two_harmonic (r n : ℕ) :
    24*ordinaryCompanion r 2 n = ∑ k ∈ range (n+1), (n.choose k : ℚ)^r * fourthHarmonicMoment r k (n-k) := by
  simp only [ordinaryCompanion,ordinarySeries,row,show 2*2=4 by decide,one_pow,one_mul,map_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  have he : ((((n.choose k : ℤ)^r : ℤ) : PowerSeries ℚ)) = PowerSeries.C ((n.choose k : ℚ)^r) := by simp
  rw [he,coeff_C_mul]
  linear_combination (n.choose k : ℚ)^r * coeff_four_deformed_factors r k (n-k)

end

end BinomialPowerSums.Companions
