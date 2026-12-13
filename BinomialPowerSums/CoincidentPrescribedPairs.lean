import BinomialPowerSums.CoincidentFamilyRecovery
import BinomialPowerSums.CoincidentHarmonicRank

/-! # Prescribed ordinary exponents beyond the cubic and quartic

The first two nonzero coefficients of the actual affine harmonic
corrections separate every prescribed pair of exponents at least five.
Consequently the cubic and quartic first companions may be joined by
the first companions of any two distinct larger exponents.
-/
namespace BinomialPowerSums.Coincident.Prescribed
open Finset PowerSeries Companions PrimeJet SharedPrime CompanionJets HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000

private def f (r : ℕ) : ℚ := (r:ℚ)*2^r-40*r+96
private def g (r : ℕ) : ℚ := (r:ℚ)*3^r-243*r+648

private theorem f_pos {r : ℕ} (hr : 5 ≤ r) : 0 < f r := by
  by_cases he : r=5
  · subst r; norm_num [f]
  have hr6 : 6 ≤ r := by omega
  have hp : (64:ℚ) ≤ 2^r := by
    calc
      (64:ℚ) = 2^6 := by norm_num
      _ ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr6
  have h := mul_le_mul_of_nonneg_left hp (show (0:ℚ) ≤ r by positivity)
  unfold f
  nlinarith [show (0:ℚ) ≤ r by positivity]

private theorem consecutive_det (r : ℕ) :
    f r*g (r+1)-g r*f (r+1) =
      (3:ℚ)^r*((r:ℚ)*(r+1)*2^r-80*r^2+112*r+288)+
        (2:ℚ)^r*(243*(r:ℚ)^2-405*r-1296)+2592 := by
  simp only [f,g,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

private theorem consecutive_det_pos {r : ℕ} (hr : 5 ≤ r) :
    0 < f r*g (r+1)-g r*f (r+1) := by
  by_cases h7 : 7 ≤ r
  · have hrq : (7:ℚ) ≤ r := by exact_mod_cast h7
    have hp : (128:ℚ) ≤ 2^r := by
      calc
        (128:ℚ) = 2^7 := by norm_num
        _ ≤ 2^r := pow_le_pow_right₀ (by norm_num) h7
    have hm := mul_le_mul_of_nonneg_left hp
      (show (0:ℚ) ≤ (r:ℚ)*(r+1) by positivity)
    have hfirst : 0 < (r:ℚ)*(r+1)*2^r-80*r^2+112*r+288 := by
      nlinarith [sq_nonneg (r:ℚ)]
    have hsecond : 0 ≤ 243*(r:ℚ)^2-405*r-1296 := by nlinarith
    rw [consecutive_det]
    positivity
  · have : r=5 ∨ r=6 := by omega
    rcases this with rfl|rfl <;> norm_num [f,g]

private theorem ratio_strictMono : StrictMono (fun n : ℕ ↦ g (n+5)/f (n+5)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := consecutive_det_pos (r := n+5) (by omega)
  apply (div_lt_div_iff₀ (f_pos (by omega)) (f_pos (by omega))).mpr
  have hn : n+1+5=n+5+1 := by omega
  rw [hn]
  linarith

private theorem det_pos {r s : ℕ} (hr : 5 ≤ r) (hrs : r < s) :
    0 < f r*g s-g r*f s := by
  have h := ratio_strictMono (show r-5<s-5 by omega)
  dsimp only at h
  rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel (show 5 ≤ s by omega)] at h
  have hm := (div_lt_div_iff₀ (f_pos hr) (f_pos (by omega))).mp h
  linarith

theorem affine_two (r : ℕ) : coeff 2 (affineHarmonic r) = f r/2 := by
  rw [affineHarmonic,map_add,map_sub,coeff_C_mul,coeff_C_mul,
    normalized_two,normalized_two,normalized_two]
  norm_num
  unfold f
  ring

theorem affine_three (r : ℕ) : coeff 3 (affineHarmonic r) = (7*g r-12*f r)/6 := by
  rw [affineHarmonic,map_add,map_sub,coeff_C_mul,coeff_C_mul,
    normalized_three,normalized_three,normalized_three]
  norm_num
  simp only [f,g,pow_succ]
  ring

/-- The determinant of the first two nonzero coefficient rows is positive
for every ordered pair of exponents at least five. -/
theorem coefficient_det_pos {r s : ℕ} (hr : 5 ≤ r) (hrs : r < s) :
    0 < coeff 2 (affineHarmonic r)*coeff 3 (affineHarmonic s)-
      coeff 3 (affineHarmonic r)*coeff 2 (affineHarmonic s) := by
  rw [affine_two,affine_two,affine_three,affine_three]
  have hd := det_pos hr hrs
  nlinarith

/-- Every prescribed pair of larger exponents has independent actual
affine harmonic invariants; no selection of the exponents is involved. -/
theorem affine_pair_independent {r s : ℕ} (hr : 5 ≤ r) (hrs : r < s) :
    LinearIndependent ℚ ![affineHarmonic r,affineHarmonic s] := by
  rw [linearIndependent_fin2]
  have hd := coefficient_det_pos hr hrs
  refine ⟨?_,?_⟩
  · intro he
    have h2 := congrArg (coeff 2) he
    have h3 := congrArg (coeff 3) he
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_zero] at h2 h3
    rw [h2,h3] at hd
    norm_num at hd
  · intro a he
    have h2 := congrArg (coeff 2) he
    have h3 := congrArg (coeff 3) he
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_smul,smul_eq_mul] at h2 h3
    rw [← h2,← h3] at hd
    nlinarith

/-- The four ordinary first companions at exponents `3,4,r,s` are
algebraically independent over all derivatives of all seeds. The family
is indexed by `Option (Option (Fin 2))`, in precisely this order. -/
theorem ordinary_three_four_pair {r s : ℕ} (hr : 5 ≤ r) (hrs : r < s) :
    AlgebraicIndependent (field seeds) (firstCompanionFamily ![r,s]) := by
  have hlin : LinearIndependent ℚ (fun i : Fin 2 ↦ affineHarmonic (![r,s] i)) := by
    have he : (fun i : Fin 2 ↦ affineHarmonic (![r,s] i)) =
        ![affineHarmonic r,affineHarmonic s] := by
      funext i; fin_cases i <;> rfl
    rw [he]
    exact affine_pair_independent hr hrs
  have hb (i : Fin 2) : 5 ≤ ![r,s] i := by
    fin_cases i
    · exact hr
    · exact hr.trans hrs.le
  exact finite_first_companions_of_linearIndependent ![r,s] hb hlin

end
end BinomialPowerSums.Coincident.Prescribed
