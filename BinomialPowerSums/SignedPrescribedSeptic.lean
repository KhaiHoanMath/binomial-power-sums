import BinomialPowerSums.SignedPrescribedSextic
import BinomialPowerSums.SignedPrescribedSepticCertificate

/-! # Every seven prescribed alternating exponents

The first seven coefficients give a discrete Chebyshev system on the full
admissible exponent range.  The sixth coefficient identity is proved from
the actual binomial row and quotient recurrence.  Exact positivity of its
consecutive determinant propagates to arbitrary increasing exponents.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits OddHarmonicRank DiscreteChebyshev
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

local instance septicSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance septicSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- The sixth coefficient coordinate, with its constant offset removed. -/
def sexticCoordinate (r : ℕ) : ℚ :=
  ExponentialCertificate.eval SepticCertificate.coordinate6 r

private theorem raw_six (r : ℕ) : raw r 6 =
    -1145993/180180+(58301/13860)*13^r-(42131/13860)*78^r+
      (2761/1260)*286^r-(1879/1260)*715^r+(73/84)*1287^r-(2/7)*1716^r := by
  norm_num [raw,weight,harmonicSum,reciprocalWeight,sum_range_succ,Nat.choose]
  ring

/-- The exact sixth coefficient of the normalized odd harmonic quotient. -/
theorem reduced_six (s : ℕ) : coeff 6 (halfReduced s) =
    -(sexticCoordinate (s+1)+184721)/180180 := by
  have h := congrArg (coeff 6) (seed_quotient s)
  rw [← halfReduced_eq] at h
  norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    HalfBlocks.F,alternating,sum_range_succ,Nat.choose,reduced_one,reduced_two,
    reduced_three,reduced_four,reduced_five,reduced_constant,raw_six] at h
  unfold linearCoordinate quadraticCoordinate cubicCoordinate quarticCoordinate quinticCoordinate at h
  norm_num [ExponentialCertificate.eval,QuinticCertificate.coordinate4,SexticCertificate.coordinate5] at h
  ring_nf at h
  simp only [← mul_pow,pow_mul'] at h
  norm_num at h
  unfold sexticCoordinate ExponentialCertificate.eval SepticCertificate.coordinate6
  norm_num
  ring_nf at h ⊢
  linarith only [h]

/-- The seven coefficient coordinates, starting at the minimal exponent. -/
def septicFunctions : Fin 7 → ℕ → ℝ :=
  Fin.cases (fun _ ↦ 1) (fun i r ↦
    (ExponentialCertificate.eval (SepticCertificate.coordinates i) (r+3) : ℝ))

private theorem septic_prefix (i : Fin 6) (r : ℕ) :
    septicFunctions i.castSucc r = sexticFunctions i r := by
  fin_cases i <;> rfl

private theorem septic_difference (i : Fin 6) (r : ℕ) :
    difference septicFunctions i r =
      (ExponentialCertificate.eval
        (ExponentialCertificate.difference (SepticCertificate.coordinates i)) (r+3) : ℝ) := by
  rw [ExponentialCertificate.eval_difference]
  change (ExponentialCertificate.eval (SepticCertificate.coordinates i) (r+1+3) : ℝ)/1-
    (ExponentialCertificate.eval (SepticCertificate.coordinates i) (r+3) : ℝ)/1 = _
  rw [show r+1+3=r+3+1 by omega]
  simp only [div_one,Rat.cast_sub]

/-- Every initial consecutive minor is strictly positive on the complete
admissible range. -/
theorem septic_consecutive_positive : InitialConsecutivePositive septicFunctions 0 := by
  intro k hk r _
  by_cases hk6 : k ≤ 6
  · have h := sextic_consecutive_positive k hk6 r (Nat.zero_le r)
    have he : (fun i : Fin k ↦ septicFunctions (i.castLE hk)) =
        (fun i : Fin k ↦ sexticFunctions (i.castLE hk6)) := by
      funext i t
      exact septic_prefix (i.castLE hk6) t
    rw [he]
    exact h
  · have hk7 : k=7 := by omega
    subst k
    change 0 < evaluation septicFunctions (fun i ↦ r+i.val)
    rw [consecutive_identity septicFunctions r (by intro i; exact one_ne_zero)]
    have hp : (∏ i : Fin 7,septicFunctions 0 (r+i.val))=1 := by
      simp [septicFunctions]
    rw [hp,one_mul]
    have he : evaluation (difference septicFunctions) (fun i : Fin 6 ↦ r+i.val) =
        (ExponentialCertificate.eval SepticCertificate.certificate (r+3) : ℝ) := by
      rw [← SepticCertificate.determinant_certificate,
        ExponentialCertificate.eval_reverse,ExponentialCertificate.eval_clean,
        ExponentialCertificate.eval_determinant]
      unfold evaluation
      rw [Rat.cast_det]
      congr 1
      funext i j
      rw [septic_difference]
      change _ = (ExponentialCertificate.eval (SepticCertificate.deltaMatrix i j) (r+3) : ℝ)
      rw [SepticCertificate.deltaMatrix,ExponentialCertificate.eval_shift]
      congr 2
      change r+i.val+3=r+3+i.val
      omega
    rw [he]
    exact_mod_cast SepticCertificate.certificate_positive (r:=r+3) (by omega)

private def sixthCoordinateMap : ℚ⟦X⟧ →ₗ[ℚ] ℝ :=
  (Algebra.linearMap ℚ ℝ).comp
    ((-180180 : ℚ) • coeff 6 + (184721/2 : ℚ) • coeff 0)

/-- The linear coefficient map realizing all seven coordinates. -/
def septicMap : ℚ⟦X⟧ →ₗ[ℚ] (Fin 7 → ℝ) :=
  LinearMap.pi (Fin.lastCases sixthCoordinateMap
    (fun i : Fin 6 ↦ (LinearMap.proj i).comp sexticMap))

theorem septicMap_reduced (s : ℕ) (hs : 2 ≤ s) :
    septicMap (halfReduced s) = fun i ↦ septicFunctions i (s-2) := by
  funext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp only [septicMap,LinearMap.pi_apply,Fin.lastCases_last]
    change (((-180180)*coeff 6 (halfReduced s)+(184721/2)*coeff 0 (halfReduced s) : ℚ) : ℝ) =
      (ExponentialCertificate.eval SepticCertificate.coordinate6 (s-2+3) : ℝ)
    rw [reduced_six,reduced_constant,show s-2+3=s+1 by omega]
    change (((-180180)*(-(sexticCoordinate (s+1)+184721)/180180)+(184721/2)*(-2) : ℚ) : ℝ) =
      (sexticCoordinate (s+1) : ℝ)
    push_cast
    ring
  · simp only [septicMap,LinearMap.pi_apply,Fin.lastCases_castSucc]
    change sexticMap (halfReduced s) k = septicFunctions k.castSucc (s-2)
    rw [septic_prefix,sexticMap_reduced s hs]

/-- Every seven ordered prescribed parameters have independent normalized
odd harmonic quotients, including the smallest admissible parameter. -/
theorem reduced_septuple_independent (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 2 ≤ e 0) : LinearIndependent ℚ (fun i ↦ halfReduced (e i)) := by
  let r : Fin 7 → ℕ := fun i ↦ e i-2
  have hge (i : Fin 7) : 2 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hr : StrictMono r := by
    intro i j hij
    have h := he hij
    have hi := hge i
    have hj := hge j
    dsimp [r]
    omega
  have hd := positive_of_initial_consecutive septicFunctions 0
    septic_consecutive_positive r hr (fun _ ↦ Nat.zero_le _)
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero hd.ne').restrict_scalars' ℚ
  apply LinearIndependent.of_comp septicMap
  have hfamily : (fun i ↦ septicMap (halfReduced (e i))) =
      (fun i ↦ fun j ↦ septicFunctions j (r i)) := by
    funext i
    exact septicMap_reduced (e i) (hge i)
  change LinearIndependent ℚ (fun i ↦ septicMap (halfReduced (e i)))
  rw [hfamily]
  exact hli

/-- The same certificate covers every smaller ordered family. -/
theorem reduced_ordered_at_most_seven {n : ℕ} (hn : n ≤ 7)
    (e : Fin n → ℕ) (he : StrictMono e) (hmin : ∀ i,2 ≤ e i) :
    LinearIndependent ℚ (fun i ↦ halfReduced (e i)) := by
  let f : Fin n → ℕ → ℝ := fun i ↦ septicFunctions (i.castLE hn)
  let r : Fin n → ℕ := fun i ↦ e i-2
  have hr : StrictMono r := by
    intro i j hij
    have h := he hij
    have hi := hmin i
    have hj := hmin j
    dsimp [r]
    omega
  have hc : InitialConsecutivePositive f 0 := by
    intro k hk t ht
    exact septic_consecutive_positive k (hk.trans hn) t ht
  have hd := positive_of_initial_consecutive f 0 hc r hr (fun _ ↦ Nat.zero_le _)
  let P : ℚ⟦X⟧ →ₗ[ℚ] (Fin n → ℝ) :=
    LinearMap.pi fun i ↦ (LinearMap.proj (i.castLE hn)).comp septicMap
  apply LinearIndependent.of_comp P
  have hfamily : (fun i ↦ P (halfReduced (e i))) =
      (fun i ↦ fun j ↦ f j (r i)) := by
    funext i j
    exact congrFun (septicMap_reduced (e i) (hmin i)) (j.castLE hn)
  change LinearIndependent ℚ (fun i ↦ P (halfReduced (e i)))
  rw [hfamily]
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hd.ne').restrict_scalars' ℚ

/-- Seven is a bound on cardinality only: the exponents need not be given
in increasing order, and no restriction is imposed on their gaps. -/
theorem reduced_at_most_seven {n : ℕ} (hn : n ≤ 7)
    (e : Fin n → ℕ) (he : Function.Injective e) (hmin : ∀ i,2 ≤ e i) :
    LinearIndependent ℚ (fun i ↦ halfReduced (e i)) := by
  classical
  let S := Finset.univ.image e
  have hcard : S.card=n := by
    rw [Finset.card_image_of_injective _ he]
    exact Fintype.card_fin n
  let q : Fin n → ℕ := S.orderEmbOfFin hcard
  have hqmin (i : Fin n) : 2 ≤ q i := by
    have hmem := Finset.orderEmbOfFin_mem S hcard i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hmem
    change e j=q i at hj
    exact hj ▸ hmin j
  have hq := reduced_ordered_at_most_seven hn q (S.orderEmbOfFin hcard).strictMono hqmin
  let a : Fin n → Fin n := fun i ↦ (S.orderIsoOfFin hcard).symm
    ⟨e i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have ha (i : Fin n) : q (a i)=e i := by
    change ((S.orderIsoOfFin hcard) ((S.orderIsoOfFin hcard).symm
      ⟨e i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) : ℕ)=e i
    rw [OrderIso.apply_symm_apply]
  have hai : Function.Injective a := by
    intro i j hij
    apply he
    rw [← ha i,← ha j,hij]
  convert hq.comp a hai using 1
  funext i
  exact congrArg halfReduced (ha i).symm

/-- Every prescribed alternating family of cardinality at most seven is
independent at any common admissible positive index. -/
theorem actual_prescribed_at_most_seven {n : ℕ} (hn : n ≤ 7)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (j : ℕ) (hj : 0 < j) (hje : ∀ i,j < e i/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (alternatingCompanion (e i) j)) := by
  classical
  cases n with
  | zero => exact algebraicIndependent_empty_type
  | succ n =>
    have hmin (i : Fin (n+1)) : 4 ≤ e i := by have := hje i; omega
    have hi : Function.Injective (fun i ↦ e i-1) := by
      intro i k hik
      apply he
      have ha := hmin i
      have hb := hmin k
      change e i-1=e k-1 at hik
      omega
    have hl := reduced_at_most_seven hn (fun i ↦ e i-1) hi
      (fun i ↦ by have := hmin i; omega)
    have h := companions_of_reduced_independence (fun i ↦ e i-1)
      (fun i ↦ by have := hmin i; omega) j hj
      (fun i ↦ by
        simpa only [Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]
          using hje i) hl
    convert h using 1
    funext i
    simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]

/-- Every ordinary and alternating seed value remains jointly
independent with a prescribed family of at most seven signed companions. -/
theorem actual_prescribed_at_most_seven_with_seeds {n : ℕ} (hn : n ≤ 7)
    (e : Fin n → ℕ) (he : Function.Injective e)
    (j : ℕ) (hj : 0 < j) (hje : ∀ i,j < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) j))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_prescribed_at_most_seven hn e he j hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

/-- Any seven prescribed alternating companions at a common admissible
positive index are independent over the field of all seed derivatives. -/
theorem sextuple_companions (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 3 ≤ e 0) (j : ℕ) (hj : 0 < j) (hje : j < (e 0+1)/2) :
    AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (HalfBlocks.row (e i) j)) := by
  have hge (i : Fin 7) : e 0 ≤ e i := he.monotone (Fin.zero_le i)
  exact companions_of_reduced_independence e (fun i ↦ by have := hge i; omega) j hj
    (fun i ↦ by have := hge i; omega) (reduced_septuple_independent e he (by omega))

/-- The exact seven-exponent theorem for the actual alternating companions. -/
theorem actual_sextuple_companions (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 4 ≤ e 0) (j : ℕ) (hj : 0 < j) (hje : j < e 0/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (alternatingCompanion (e i) j)) := by
  have hge (i : Fin 7) : 4 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hmono : StrictMono (fun i ↦ e i-1) := by
    intro i k hik
    have h := he hik
    have hi := hge i
    have hk := hge k
    change e i-1 < e k-1
    omega
  have h := sextuple_companions (fun i ↦ e i-1) hmono (by omega) j hj
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ e 0)] using hje)
  convert h using 1
  funext i
  simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by have := hge i; omega : 1 ≤ e i)]

/-- All ordinary and alternating seed values coexist with every
prescribed sextuple of admissible alternating companions. -/
theorem actual_sextuple_with_seeds (e : Fin 7 → ℕ) (he : StrictMono e)
    (hmin : 4 ≤ e 0) (j : ℕ) (hj : 0 < j) (hje : j < e 0/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) j))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_sextuple_companions e he hmin j hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
