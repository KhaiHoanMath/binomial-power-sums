import BinomialPowerSums.CoincidentOddAsymptotics
import BinomialPowerSums.CoincidentSignedRecovery
import Mathlib.Algebra.BigOperators.Intervals

/-! # Strict convexity of the prescribed alternating harmonic coefficients

The constant, linear, and quadratic coefficients distinguish every three
prescribed normalized odd harmonic quotients.  A positive determinant for
consecutive chord slopes propagates to arbitrary ordered exponents.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset PowerSeries Companions SignedHarmonicDigits OddHarmonicRank
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

/-- The negative linear coefficient, up to its constant offset. -/
def linearCoordinate (r : ℕ) : ℚ := 3^r-2*2^r

/-- Thirty times the negative quadratic coefficient, up to its constant offset. -/
def quadraticCoordinate (r : ℕ) : ℚ :=
  20*10^r-90*6^r-65*5^r+180*4^r+60*3^r-130*2^r

private theorem raw_zero (r : ℕ) : raw r 0 = -2 := by
  norm_num [raw,weight,harmonicSum,reciprocalWeight,sum_range_succ]

private theorem raw_one (r : ℕ) : raw r 1 = 11/3-3^r := by
  norm_num [raw,weight,harmonicSum,reciprocalWeight,sum_range_succ,Nat.choose]
  ring

private theorem raw_two (r : ℕ) :
    raw r 2 = -137/30+(13/6)*5^r-(2/3)*10^r := by
  norm_num [raw,weight,harmonicSum,reciprocalWeight,sum_range_succ,Nat.choose]
  ring

@[simp] theorem reduced_constant (s : ℕ) : coeff 0 (halfReduced s) = -2 := by
  rw [coeff_zero_eq_constantCoeff_apply,half_reduced_zero]

theorem reduced_one (s : ℕ) : coeff 1 (halfReduced s) =
    -linearCoordinate (s+1)-1/3 := by
  have h := congrArg (coeff 1) (seed_quotient s)
  rw [← halfReduced_eq] at h
  rw [coeff_one_mul,HalfBlocks.F_one,HalfBlocks.F_zero,half_reduced_zero,coeff_mk,
    raw_one] at h
  unfold linearCoordinate
  linarith

theorem reduced_two (s : ℕ) : coeff 2 (halfReduced s) =
    -(quadraticCoordinate (s+1)+37)/30 := by
  have h := congrArg (coeff 2) (seed_quotient s)
  rw [← halfReduced_eq] at h
  norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    HalfBlocks.F,alternating,sum_range_succ,Nat.choose,reduced_one,reduced_constant,
    raw_two] at h
  unfold linearCoordinate at h
  unfold quadraticCoordinate
  have h4 : (2:ℚ)^(s+1)*(2:ℚ)^(s+1) = 4^(s+1) := by rw [← mul_pow]; norm_num
  have h6 : (2:ℚ)^(s+1)*(3:ℚ)^(s+1) = 6^(s+1) := by rw [← mul_pow]; norm_num
  nlinarith [h4,h6]

private def deltaLinear (r : ℕ) : ℚ := 2*3^r-2*2^r
private def deltaQuadratic (r : ℕ) : ℚ :=
  180*10^r-450*6^r-260*5^r+540*4^r+120*3^r-130*2^r

private theorem linear_step (r : ℕ) :
    linearCoordinate (r+1)-linearCoordinate r = deltaLinear r := by
  simp only [linearCoordinate,deltaLinear,pow_succ]
  ring

private theorem quadratic_step (r : ℕ) :
    quadraticCoordinate (r+1)-quadraticCoordinate r = deltaQuadratic r := by
  simp only [quadraticCoordinate,deltaQuadratic,pow_succ]
  ring

private theorem deltaLinear_pos {r : ℕ} (hr : 0 < r) : 0 < deltaLinear r := by
  have h : (2:ℚ)^r < 3^r := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  unfold deltaLinear
  linarith

private theorem consecutive_determinant (r : ℕ) :
    deltaLinear r*deltaQuadratic (r+1)-deltaQuadratic r*deltaLinear (r+1) =
      2520*30^r-2880*20^r-2700*18^r-1040*15^r+4680*12^r+
        1560*10^r-2160*8^r+20*6^r := by
  simp only [deltaLinear,deltaQuadratic,pow_succ]
  ring_nf
  simp only [← mul_pow]
  norm_num
  ring

private theorem consecutive_determinant_pos {r : ℕ} (hr : 3 ≤ r) :
    0 < deltaLinear r*deltaQuadratic (r+1)-deltaQuadratic r*deltaLinear (r+1) := by
  obtain ⟨n,rfl⟩ : ∃ n,r=n+3 := ⟨r-3,by omega⟩
  rw [consecutive_determinant]
  have h20 : (20:ℚ)^n ≤ 30^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h18 : (18:ℚ)^n ≤ 30^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h15 : (15:ℚ)^n ≤ 30^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h8 : (8:ℚ)^n ≤ 30^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h12 : 0 ≤ (12:ℚ)^n := by positivity
  have h10 : 0 ≤ (10:ℚ)^n := by positivity
  have h6 : 0 ≤ (6:ℚ)^n := by positivity
  have h30 : 0 < (30:ℚ)^n := by positivity
  norm_num [pow_add]
  linarith

private theorem linear_strictMono : StrictMono (fun n : ℕ ↦ linearCoordinate (n+3)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := deltaLinear_pos (r:=n+3) (by omega)
  rw [← linear_step] at h
  have he : n+1+3=n+3+1 := by omega
  rw [he]
  exact sub_pos.mp h

private theorem slope_strictMono :
    StrictMono (fun n : ℕ ↦ deltaQuadratic (n+3)/deltaLinear (n+3)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have he : n+1+3=n+3+1 := by omega
  rw [he]
  apply (div_lt_div_iff₀ (deltaLinear_pos (by omega)) (deltaLinear_pos (by omega))).mpr
  have h := consecutive_determinant_pos (r:=n+3) (by omega)
  linarith

/-- Strictly increasing consecutive slopes make every three sampled
points strictly convex, with no bound on the distance between indices. -/
theorem discrete_chord_determinant {f g : ℕ → ℚ} (hf : StrictMono f)
    (hs : StrictMono (fun n ↦ (g (n+1)-g n)/(f (n+1)-f n)))
    {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    0 < (f b-f a)*(g c-g a)-(g b-g a)*(f c-f a) := by
  have hh : 0 < ∑ i ∈ Ico a b, ∑ j ∈ Ico b c,
      ((f (i+1)-f i)*(g (j+1)-g j)-(g (i+1)-g i)*(f (j+1)-f j)) := by
    apply sum_pos
    · intro i hi
      apply sum_pos
      · intro j hj
        have hij : i < j := (mem_Ico.mp hi).2.trans_le (mem_Ico.mp hj).1
        have h := hs hij
        have hfi : 0 < f (i+1)-f i := sub_pos.mpr (hf (by omega))
        have hfj : 0 < f (j+1)-f j := sub_pos.mpr (hf (by omega))
        have hm := (div_lt_div_iff₀ hfi hfj).mp h
        nlinarith
      · exact ⟨b,mem_Ico.mpr ⟨le_rfl,hbc⟩⟩
    · exact ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩⟩
  simp_rw [sum_sub_distrib,← mul_sum,← sum_mul] at hh
  rw [sum_Ico_sub _ hbc.le,sum_Ico_sub _ hbc.le,
    sum_Ico_sub _ hab.le,sum_Ico_sub _ hab.le] at hh
  nlinarith

theorem coordinate_determinant_pos {r s t : ℕ} (hr : 3 ≤ r) (hrs : r < s) (hst : s < t) :
    0 < (linearCoordinate s-linearCoordinate r)*(quadraticCoordinate t-quadraticCoordinate r)-
      (quadraticCoordinate s-quadraticCoordinate r)*(linearCoordinate t-linearCoordinate r) := by
  have hs : StrictMono (fun n : ℕ ↦
      (quadraticCoordinate (n+1+3)-quadraticCoordinate (n+3))/
        (linearCoordinate (n+1+3)-linearCoordinate (n+3))) := by
    have he : (fun n : ℕ ↦
        (quadraticCoordinate (n+1+3)-quadraticCoordinate (n+3))/
          (linearCoordinate (n+1+3)-linearCoordinate (n+3))) =
        (fun n ↦ deltaQuadratic (n+3)/deltaLinear (n+3)) := by
      funext n
      rw [show n+1+3=n+3+1 by omega,linear_step,quadratic_step]
    rw [he]
    exact slope_strictMono
  have h := discrete_chord_determinant
    (f:=fun n ↦ linearCoordinate (n+3)) (g:=fun n ↦ quadraticCoordinate (n+3))
    linear_strictMono hs
    (a:=r-3) (b:=s-3) (c:=t-3) (by omega) (by omega)
  simpa only [Nat.sub_add_cancel hr,Nat.sub_add_cancel (by omega : 3 ≤ s),
    Nat.sub_add_cancel (by omega : 3 ≤ t)] using h

/-- The first two nonconstant coefficients separate differences from an
arbitrary prescribed reference exponent. -/
theorem reduced_difference_determinant_pos {s t u : ℕ} (hs : 2 ≤ s) (hst : s < t) (htu : t < u) :
    0 < coeff 1 (halfReduced t-halfReduced s)*coeff 2 (halfReduced u-halfReduced s)-
      coeff 2 (halfReduced t-halfReduced s)*coeff 1 (halfReduced u-halfReduced s) := by
  simp only [map_sub,reduced_one,reduced_two]
  have h := coordinate_determinant_pos (r:=s+1) (s:=t+1) (t:=u+1)
    (by omega) (by omega) (by omega)
  nlinarith

/-- Any two differences from the smallest of three prescribed parameters
are rationally linearly independent. -/
theorem reduced_differences_independent {s t u : ℕ} (hs : 2 ≤ s) (hst : s < t) (htu : t < u) :
    LinearIndependent ℚ ![halfReduced t-halfReduced s,halfReduced u-halfReduced s] := by
  rw [linearIndependent_fin2]
  have hd := reduced_difference_determinant_pos hs hst htu
  refine ⟨?_,?_⟩
  · intro he
    have h1 := congrArg (coeff 1) he
    have h2 := congrArg (coeff 2) he
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_zero] at h1 h2
    rw [h1,h2] at hd
    norm_num at hd
  · intro a he
    have h1 := congrArg (coeff 1) he
    have h2 := congrArg (coeff 2) he
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_smul,smul_eq_mul] at h1 h2
    rw [← h1,← h2] at hd
    nlinarith

/-- Every three distinct prescribed normalized odd harmonic quotients
are linearly independent, including the smallest admissible parameter. -/
theorem reduced_triple_independent {s t u : ℕ} (hs : 2 ≤ s) (hst : s < t) (htu : t < u) :
    LinearIndependent ℚ ![halfReduced s,halfReduced t,halfReduced u] := by
  have hd := reduced_differences_independent hs hst htu
  rw [Fintype.linearIndependent_iff] at hd ⊢
  intro a ha i
  rw [Fin.sum_univ_three] at ha
  change a 0 • halfReduced s+a 1 • halfReduced t+a 2 • halfReduced u=0 at ha
  have h0 := congrArg (coeff 0) ha
  simp only [map_add,map_smul,smul_eq_mul,reduced_constant,map_zero] at h0
  have ha0 : a 0 = -a 1-a 2 := by linarith
  have hsum : ∑ j : Fin 2, (![a 1,a 2] j) •
      (![halfReduced t-halfReduced s,halfReduced u-halfReduced s] j) = 0 := by
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [ha0] at ha
    calc
      _ = (-a 1-a 2) • halfReduced s+a 1 • halfReduced t+a 2 • halfReduced u := by module
      _ = 0 := ha
  have h1 : a 1=0 := hd ![a 1,a 2] hsum 0
  have h2 : a 2=0 := hd ![a 1,a 2] hsum 1
  fin_cases i
  · change a 0=0
    rw [ha0,h1,h2]
    norm_num
  · exact h1
  · exact h2

end
end BinomialPowerSums.Coincident.SignedPrescribed
