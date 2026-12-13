import BinomialPowerSums.DiscreteConsecutive
import BinomialPowerSums.SignedPrescribedUniform

/-! # Every four prescribed alternating exponents

A third coefficient and a positive consecutive four-point determinant
extend strict convexity to a four-function discrete Chebyshev system.
The certificate is an exact rational exponential-polynomial identity.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits OddHarmonicRank
open DiscreteChebyshev
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local instance quarticSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance quarticSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- The negative cubic coefficient, scaled by 210 and with constant offset removed. -/
def cubicCoordinate (r : ℕ) : ℚ :=
    105*35^r
    - 329*21^r
    - 560*20^r
    - 210*18^r
    + 840*15^r
    + 1470*12^r
    + 735*10^r
    - 2100*8^r
    + 609*7^r
    - 2590*6^r
    - 910*5^r
    + 3570*4^r
    + 420*3^r
    - 1239*2^r

private theorem power_square (a : ℚ) (r : ℕ) : (a^r)^2=(a*a)^r := by
  rw [mul_pow]
  ring

private theorem power_cube (a : ℚ) (r : ℕ) : (a^r)^3=(a*a*a)^r := by
  simp only [mul_pow]
  ring

private theorem raw_three (r : ℕ) :
    raw r 3 = 363/70-(29/10)*7^r+(47/30)*21^r-(1/2)*35^r := by
  norm_num [raw,weight,harmonicSum,reciprocalWeight,sum_range_succ,Nat.choose]
  ring

theorem reduced_three (s : ℕ) : coeff 3 (halfReduced s) =
    -(cubicCoordinate (s+1)+129)/210 := by
  have h := congrArg (coeff 3) (seed_quotient s)
  rw [← halfReduced_eq] at h
  norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    HalfBlocks.F,alternating,sum_range_succ,Nat.choose,reduced_one,reduced_two,
    reduced_constant,raw_three] at h
  unfold linearCoordinate quadraticCoordinate at h
  ring_nf at h
  simp only [power_square,power_cube,← mul_pow] at h
  norm_num at h
  unfold cubicCoordinate
  ring_nf at h ⊢
  linarith only [h]

private def deltaFirst (r : ℕ) : ℚ := 2*3^r-2*2^r
private def deltaSecond (r : ℕ) : ℚ :=
  180*10^r-450*6^r-260*5^r+540*4^r+120*3^r-130*2^r
private def deltaThird (r : ℕ) : ℚ :=
    3570*35^r
    - 6580*21^r
    - 10640*20^r
    - 3570*18^r
    + 11760*15^r
    + 16170*12^r
    + 6615*10^r
    - 14700*8^r
    + 3654*7^r
    - 12950*6^r
    - 3640*5^r
    + 10710*4^r
    + 840*3^r
    - 1239*2^r

private theorem first_step (r : ℕ) :
    linearCoordinate (r+1)-linearCoordinate r=deltaFirst r := by
  simp only [linearCoordinate,deltaFirst,pow_succ]
  ring

private theorem second_step (r : ℕ) :
    quadraticCoordinate (r+1)-quadraticCoordinate r=deltaSecond r := by
  simp only [quadraticCoordinate,deltaSecond,pow_succ]
  ring

private theorem third_step (r : ℕ) :
    cubicCoordinate (r+1)-cubicCoordinate r=deltaThird r := by
  simp only [cubicCoordinate,deltaThird,pow_succ]
  ring

private theorem first_pos {r : ℕ} (hr : 0 < r) : 0 < deltaFirst r := by
  have h : (2:ℚ)^r < 3^r := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  unfold deltaFirst
  linarith

private def consecutiveThird (r : ℕ) : ℚ :=
  Matrix.det ![![deltaFirst r,deltaSecond r,deltaThird r],
    ![deltaFirst (r+1),deltaSecond (r+1),deltaThird (r+1)],
    ![deltaFirst (r+2),deltaSecond (r+2),deltaThird (r+2)]]

private theorem consecutiveThird_identity (r : ℕ) : consecutiveThird r =
    7197120000*1050^r
    - 8482320000*700^r
    - 12228148800*630^r
    - 4558176000*600^r
    - 1079568000*540^r
    - 3564288000*525^r
    + 1778112000*450^r
    + 20084752800*420^r
    + 5515776000*400^r
    + 4796820000*378^r
    + 8886780000*360^r
    + 5513508000*350^r
    + 1735020000*324^r
    + 1970841600*315^r
    + 620256000*300^r
    - 7888557600*280^r
    - 2705220000*270^r
    - 8925638400*252^r
    - 13339166400*240^r
    - 1467648000*225^r
    - 5634846000*216^r
    - 3155597760*210^r
    - 4481568000*200^r
    + 4303479600*180^r
    + 4590734400*168^r
    + 6110899200*160^r
    + 2235870000*150^r
    + 6874308000*144^r
    + 157852800*140^r
    - 84470400*126^r
    - 1399028400*120^r
    - 17136000*108^r
    - 30401280*105^r
    + 255528000*100^r
    - 3746736000*96^r
    + 57439200*90^r
    + 113127840*84^r
    - 728481600*80^r
    + 3024000*72^r
    + 57002400*70^r
    + 762048000*64^r
    - 38855040*60^r
    - 118389600*56^r
    + 60732000*48^r
    + 1461600*42^r
    - 9828000*40^r
    + 1201200*36^r
    + 808080*30^r
    - 433440*24^r := by
  simp only [consecutiveThird,Matrix.det_fin_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,deltaFirst,deltaSecond,deltaThird,pow_add]
  ring_nf
  simp only [power_square,power_cube,← mul_pow]
  norm_num
  ring

private theorem consecutiveThird_pos {r : ℕ} (hr : 3 ≤ r) : 0 < consecutiveThird r := by
  by_cases he : r=3
  · subst r
    norm_num [consecutiveThird,deltaFirst,deltaSecond,deltaThird,Matrix.det_fin_three]
  · obtain ⟨n,rfl⟩ : ∃ n,r=n+4 := ⟨r-4,by omega⟩
    rw [consecutiveThird_identity]
    have h1050 : 0 < (1050:ℚ)^n := by positivity
    have h700 : (700:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h630 : (630:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h600 : (600:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h540 : (540:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h525 : (525:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h450 : 0 ≤ (450:ℚ)^n := by positivity
    have h420 : 0 ≤ (420:ℚ)^n := by positivity
    have h400 : 0 ≤ (400:ℚ)^n := by positivity
    have h378 : 0 ≤ (378:ℚ)^n := by positivity
    have h360 : 0 ≤ (360:ℚ)^n := by positivity
    have h350 : 0 ≤ (350:ℚ)^n := by positivity
    have h324 : 0 ≤ (324:ℚ)^n := by positivity
    have h315 : 0 ≤ (315:ℚ)^n := by positivity
    have h300 : 0 ≤ (300:ℚ)^n := by positivity
    have h280 : (280:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h270 : (270:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h252 : (252:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h240 : (240:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h225 : (225:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h216 : (216:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h210 : (210:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h200 : (200:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h180 : 0 ≤ (180:ℚ)^n := by positivity
    have h168 : 0 ≤ (168:ℚ)^n := by positivity
    have h160 : 0 ≤ (160:ℚ)^n := by positivity
    have h150 : 0 ≤ (150:ℚ)^n := by positivity
    have h144 : 0 ≤ (144:ℚ)^n := by positivity
    have h140 : 0 ≤ (140:ℚ)^n := by positivity
    have h126 : (126:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h120 : (120:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h108 : (108:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h105 : (105:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h100 : 0 ≤ (100:ℚ)^n := by positivity
    have h96 : (96:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h90 : 0 ≤ (90:ℚ)^n := by positivity
    have h84 : 0 ≤ (84:ℚ)^n := by positivity
    have h80 : (80:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h72 : 0 ≤ (72:ℚ)^n := by positivity
    have h70 : 0 ≤ (70:ℚ)^n := by positivity
    have h64 : 0 ≤ (64:ℚ)^n := by positivity
    have h60 : (60:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h56 : (56:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h48 : 0 ≤ (48:ℚ)^n := by positivity
    have h42 : 0 ≤ (42:ℚ)^n := by positivity
    have h40 : (40:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h36 : 0 ≤ (36:ℚ)^n := by positivity
    have h30 : 0 ≤ (30:ℚ)^n := by positivity
    have h24 : (24:ℚ)^n ≤ 1050^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    norm_num [pow_add]
    linarith

/-- The four coefficient coordinates, indexed from the first admissible exponent. -/
def quarticFunctions : Fin 4 → ℕ → ℝ :=
  ![fun _ ↦ 1,fun r ↦ (linearCoordinate (r+3) : ℝ),
    fun r ↦ (quadraticCoordinate (r+3) : ℝ),fun r ↦ (cubicCoordinate (r+3) : ℝ)]


private theorem quartic_difference (i : Fin 3) (r : ℕ) :
    difference quarticFunctions i r =
      ((![deltaFirst (r+3),deltaSecond (r+3),deltaThird (r+3)] i : ℚ) : ℝ) := by
  fin_cases i
  all_goals simp only [difference,quarticFunctions,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,div_one]
  · rw [show r+1+3=r+3+1 by omega,← Rat.cast_sub,first_step]
  · rw [show r+1+3=r+3+1 by omega,← Rat.cast_sub,second_step]
  · rw [show r+1+3=r+3+1 by omega,← Rat.cast_sub,third_step]

theorem quartic_consecutive_positive : InitialConsecutivePositive quarticFunctions 0 := by
  intro k hk r _
  interval_cases k
  · unfold evaluation
    rw [Matrix.det_fin_zero]
    norm_num
  · norm_num [evaluation,Matrix.det_fin_one,quarticFunctions]
  · have h := first_pos (r:=r+3) (by omega)
    rw [← first_step] at h
    have hr : 0 < (linearCoordinate (r+4) : ℝ)-linearCoordinate (r+3) := by
      exact_mod_cast h
    simpa [evaluation,Matrix.det_fin_two,quarticFunctions,Nat.add_assoc] using hr
  · have h := coordinate_determinant_pos (r:=r+3) (s:=r+4) (t:=r+5)
      (by omega) (by omega) (by omega)
    have hR : 0 <
        ((linearCoordinate (r+4)-linearCoordinate (r+3)) : ℝ)*
          (quadraticCoordinate (r+5)-quadraticCoordinate (r+3))-
        (quadraticCoordinate (r+4)-quadraticCoordinate (r+3))*
          (linearCoordinate (r+5)-linearCoordinate (r+3)) := by exact_mod_cast h
    simp only [evaluation,Matrix.det_fin_three,quarticFunctions]
    norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Fin.castLE_mk,Fin.val_zero,Fin.val_one,Fin.reduceFinMk,Nat.add_zero,
      Nat.add_assoc,zero_add,one_mul,mul_one] at *
    nlinarith only [hR]
  · have he := consecutive_identity quarticFunctions r
      (by intro i; simp [quarticFunctions])
    have hp : evaluation quarticFunctions (fun i ↦ r+i.val)=
        ((consecutiveThird (r+3) : ℚ) : ℝ) := by
      rw [he]
      simp only [quarticFunctions,Matrix.cons_val_zero,Finset.prod_const_one,one_mul]
      unfold evaluation consecutiveThird
      simp only [Matrix.det_fin_three,quartic_difference,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,Fin.val_zero,Fin.val_one,
        Fin.reduceFinMk,Nat.add_zero]
      push_cast
      simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    have h := consecutiveThird_pos (r:=r+3) (by omega)
    change 0 < evaluation quarticFunctions (fun i ↦ r+i.val)
    rw [hp]
    exact_mod_cast h

/-- Every four ordered prescribed parameters have independent normalized
odd harmonic quotients. The smallest admissible parameter is included. -/
theorem reduced_quadruple_independent {s t u v : ℕ} (hs : 2 ≤ s)
    (hst : s < t) (htu : t < u) (huv : u < v) :
    LinearIndependent ℚ ![halfReduced s,halfReduced t,halfReduced u,halfReduced v] := by
  let r : Fin 4 → ℕ := ![s-2,t-2,u-2,v-2]
  have hr : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [r,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.cons_val_three] at * <;> omega
  have hd := positive_of_initial_consecutive quarticFunctions 0
    quartic_consecutive_positive r hr (fun _ ↦ Nat.zero_le _)
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hd.ne'
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro a ha i
  rw [Fin.sum_univ_four] at ha
  have h0 := congrArg (coeff 0) ha
  have h1 := congrArg (coeff 1) ha
  have h2 := congrArg (coeff 2) ha
  have h3 := congrArg (coeff 3) ha
  simp only [map_add,map_smul,smul_eq_mul,map_zero,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,reduced_constant] at h0
  simp only [map_add,map_smul,smul_eq_mul,map_zero,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,reduced_one] at h1
  simp only [map_add,map_smul,smul_eq_mul,map_zero,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,reduced_two] at h2
  simp only [map_add,map_smul,smul_eq_mul,map_zero,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,reduced_three] at h3
  have he : ∑ k : Fin 4,(a k : ℝ) • (fun j ↦ quarticFunctions j (r k))=0 := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Fin.sum_univ_four]
    have hs' : s-2+3=s+1 := by omega
    have ht' : t-2+3=t+1 := by omega
    have hu' : u-2+3=u+1 := by omega
    have hv' : v-2+3=v+1 := by omega
    fin_cases j
    · simp only [quarticFunctions,Matrix.cons_val_zero,mul_one]
      have hq : a 0+a 1+a 2+a 3=0 := by linarith only [h0]
      exact_mod_cast hq
    · simp only [quarticFunctions,r,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.cons_val_three,hs',ht',hu',hv']
      have hq : a 0*linearCoordinate (s+1)+a 1*linearCoordinate (t+1)+
          a 2*linearCoordinate (u+1)+a 3*linearCoordinate (v+1)=0 := by nlinarith only [h0,h1]
      exact_mod_cast hq
    · simp only [quarticFunctions,r,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.cons_val_three,hs',ht',hu',hv']
      have hq : a 0*quadraticCoordinate (s+1)+a 1*quadraticCoordinate (t+1)+
          a 2*quadraticCoordinate (u+1)+a 3*quadraticCoordinate (v+1)=0 := by nlinarith only [h0,h2]
      exact_mod_cast hq
    · simp only [quarticFunctions,r,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.cons_val_three,hs',ht',hu',hv']
      have hq : a 0*cubicCoordinate (s+1)+a 1*cubicCoordinate (t+1)+
          a 2*cubicCoordinate (u+1)+a 3*cubicCoordinate (v+1)=0 := by nlinarith only [h0,h3]
      exact_mod_cast hq
  exact_mod_cast hli (fun k ↦ (a k : ℝ)) he i

/-- Three differences from any prescribed smallest reference are
independent, with no lower cutoff beyond admissibility. -/
theorem reduced_three_differences_independent {s t u v : ℕ} (hs : 2 ≤ s)
    (hst : s < t) (htu : t < u) (huv : u < v) :
    LinearIndependent ℚ (differences s ![t,u,v]) := by
  have h := reduced_quadruple_independent hs hst htu huv
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  have hb : ∑ z : Fin 4,(![-a 0-a 1-a 2,a 0,a 1,a 2] z) •
      (![halfReduced s,halfReduced t,halfReduced u,halfReduced v] z)=0 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three]
    rw [Fin.sum_univ_three] at ha
    simp only [differences,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two] at ha
    calc
      _ = a 0 • (halfReduced t-halfReduced s)+a 1 • (halfReduced u-halfReduced s)+
          a 2 • (halfReduced v-halfReduced s) := by module
      _ = 0 := ha
  have hh := h ![-a 0-a 1-a 2,a 0,a 1,a 2] hb i.succ
  fin_cases i <;> exact hh

/-- Every four prescribed alternating companions at any common positive
index in their recurrence range are independent over all seed derivatives. -/
theorem quadruple_companions {s t u v j : ℕ} (hs : 3 ≤ s)
    (hst : s < t) (htu : t < u) (huv : u < v)
    (hj : 0 < j) (hjs : j < (s+1)/2) :
    AlgebraicIndependent (field seeds)
      ![rationalLift (HalfBlocks.row s j),rationalLift (HalfBlocks.row t j),
        rationalLift (HalfBlocks.row u j),rationalLift (HalfBlocks.row v j)] := by
  have h := companions_from_differences s ![t,u,v] j hj (by omega)
    (by intro i; fin_cases i <;> dsimp <;> omega) hjs
    (by intro i; fin_cases i <;> dsimp <;> omega)
    (reduced_three_differences_independent (by omega) hst htu huv)
  convert h.comp (finSuccEquiv 3) (finSuccEquiv 3).injective using 1
  funext i
  fin_cases i <;> rfl

/-- The four-exponent theorem in actual companion notation. -/
theorem actual_quadruple_companions {r s t u j : ℕ} (hr : 4 ≤ r)
    (hrs : r < s) (hst : s < t) (htu : t < u)
    (hj : 0 < j) (hjr : j < r/2) :
    AlgebraicIndependent (field seeds)
      ![series (alternatingCompanion r j),series (alternatingCompanion s j),
        series (alternatingCompanion t j),series (alternatingCompanion u j)] := by
  have h := quadruple_companions (s:=r-1) (t:=s-1) (u:=t-1) (v:=u-1) (j:=j)
    (by omega) (by omega) (by omega) (by omega) hj
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hjr)
  simpa only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by omega : 1 ≤ r),Nat.sub_add_cancel (by omega : 1 ≤ s),
    Nat.sub_add_cancel (by omega : 1 ≤ t),Nat.sub_add_cancel (by omega : 1 ≤ u)] using h


/-- Retain every seed value jointly with the four prescribed companions
while descending to the original rational-function field. -/
theorem actual_quadruple_with_seeds {r s t u j : ℕ} (hr : 4 ≤ r)
    (hrs : r < s) (hst : s < t) (htu : t < u)
    (hj : 0 < j) (hjr : j < r/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim ![series (alternatingCompanion r j),series (alternatingCompanion s j),
        series (alternatingCompanion t j),series (alternatingCompanion u j)]
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_quadruple_companions hr hrs hst htu hj hjr)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
