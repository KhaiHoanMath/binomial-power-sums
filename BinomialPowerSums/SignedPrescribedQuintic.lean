import BinomialPowerSums.SignedPrescribedQuartic
import BinomialPowerSums.SignedPrescribedQuinticCertificate

/-! # Every five prescribed alternating exponents

The fourth coefficient supplies a fifth coordinate. Its exact sparse
determinant certificate is positive from the smallest admissible exponent.
Initial-minor propagation then allows arbitrary gaps between exponents.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits OddHarmonicRank DiscreteChebyshev
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

local instance quinticSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance quinticSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- The scaled fourth coefficient, with its constant offset removed. -/
def quarticCoordinate (r : ℕ) : ℚ :=
  ExponentialCertificate.eval QuinticCertificate.coordinate4 r

private theorem raw_four (r : ℕ) : raw r 4 =
    -7129/1260+(481/140)*9^r-(153/70)*36^r+(37/30)*84^r-(2/5)*126^r := by
  norm_num [raw,weight,harmonicSum,reciprocalWeight,sum_range_succ,Nat.choose]
  ring

theorem reduced_four (s : ℕ) : coeff 4 (halfReduced s) =
    -(quarticCoordinate (s+1)+1369)/1260 := by
  have h := congrArg (coeff 4) (seed_quotient s)
  rw [← halfReduced_eq] at h
  norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    HalfBlocks.F,alternating,sum_range_succ,Nat.choose,reduced_one,reduced_two,
    reduced_three,reduced_constant,raw_four] at h
  unfold linearCoordinate quadraticCoordinate cubicCoordinate at h
  ring_nf at h
  simp only [← mul_pow,pow_mul'] at h
  norm_num at h
  unfold quarticCoordinate ExponentialCertificate.eval QuinticCertificate.coordinate4
  norm_num
  ring_nf at h ⊢
  linarith only [h]

private theorem table_one (r : ℕ) :
    ExponentialCertificate.eval QuinticCertificate.coordinate1 r = linearCoordinate r := by
  norm_num [ExponentialCertificate.eval,QuinticCertificate.coordinate1,linearCoordinate]
  ring

private theorem table_two (r : ℕ) :
    ExponentialCertificate.eval QuinticCertificate.coordinate2 r = quadraticCoordinate r := by
  norm_num [ExponentialCertificate.eval,QuinticCertificate.coordinate2,quadraticCoordinate]
  ring

private theorem table_three (r : ℕ) :
    ExponentialCertificate.eval QuinticCertificate.coordinate3 r = cubicCoordinate r := by
  norm_num [ExponentialCertificate.eval,QuinticCertificate.coordinate3,cubicCoordinate]
  ring

/-- The five coordinates used by the exact certificate. -/
def quinticFunctions : Fin 5 → ℕ → ℝ :=
  Fin.cases (fun _ ↦ 1) (fun i r ↦
    (ExponentialCertificate.eval (QuinticCertificate.coordinates i) (r+3) : ℝ))

private theorem quintic_prefix (i : Fin 4) (r : ℕ) :
    quinticFunctions i.castSucc r = quarticFunctions i r := by
  fin_cases i
  · rfl
  · change (ExponentialCertificate.eval QuinticCertificate.coordinate1 (r+3) : ℝ) =
      (linearCoordinate (r+3) : ℝ)
    exact_mod_cast table_one (r+3)
  · change (ExponentialCertificate.eval QuinticCertificate.coordinate2 (r+3) : ℝ) =
      (quadraticCoordinate (r+3) : ℝ)
    exact_mod_cast table_two (r+3)
  · change (ExponentialCertificate.eval QuinticCertificate.coordinate3 (r+3) : ℝ) =
      (cubicCoordinate (r+3) : ℝ)
    exact_mod_cast table_three (r+3)

private theorem quintic_difference (i : Fin 4) (r : ℕ) :
    difference quinticFunctions i r =
      (ExponentialCertificate.eval
        (ExponentialCertificate.difference (QuinticCertificate.coordinates i)) (r+3) : ℝ) := by
  rw [ExponentialCertificate.eval_difference]
  change (ExponentialCertificate.eval (QuinticCertificate.coordinates i) (r+1+3) : ℝ)/1-
    (ExponentialCertificate.eval (QuinticCertificate.coordinates i) (r+3) : ℝ)/1 = _
  rw [show r+1+3=r+3+1 by omega]
  simp only [div_one,Rat.cast_sub]

theorem quintic_consecutive_positive : InitialConsecutivePositive quinticFunctions 0 := by
  intro k hk r _
  by_cases hk4 : k ≤ 4
  · have h := quartic_consecutive_positive k hk4 r (Nat.zero_le r)
    have he : (fun i : Fin k ↦ quinticFunctions (i.castLE hk)) =
        (fun i : Fin k ↦ quarticFunctions (i.castLE hk4)) := by
      funext i t
      exact quintic_prefix (i.castLE hk4) t
    rw [he]
    exact h
  · have hk5 : k=5 := by omega
    subst k
    change 0 < evaluation quinticFunctions (fun i ↦ r+i.val)
    rw [consecutive_identity quinticFunctions r (by intro i; exact one_ne_zero)]
    have hp : (∏ i : Fin 5,quinticFunctions 0 (r+i.val))=1 := by
      simp [quinticFunctions]
    rw [hp,one_mul]
    have he : evaluation (difference quinticFunctions) (fun i : Fin 4 ↦ r+i.val) =
        (ExponentialCertificate.eval QuinticCertificate.certificate (r+3) : ℝ) := by
      rw [← QuinticCertificate.determinant_certificate,
        ExponentialCertificate.eval_reverse,ExponentialCertificate.eval_clean,
        ExponentialCertificate.eval_determinant]
      unfold evaluation
      rw [Rat.cast_det]
      congr 1
      funext i j
      rw [quintic_difference]
      change _ = (ExponentialCertificate.eval (QuinticCertificate.deltaMatrix i j) (r+3) : ℝ)
      rw [QuinticCertificate.deltaMatrix,ExponentialCertificate.eval_shift]
      congr 2
      change r+i.val+3=r+3+i.val
      omega
    rw [he]
    exact_mod_cast QuinticCertificate.certificate_positive (r:=r+3) (by omega)

private def quinticAlpha : Fin 5 → ℚ := ![0,-1,-30,-210,-1260]
private def quinticBeta : Fin 5 → ℚ := ![-1/2,1/6,37/2,129/2,1369/2]

/-- The linear coefficient map realizing the five coordinates. -/
def quinticMap : ℚ⟦X⟧ →ₗ[ℚ] (Fin 5 → ℝ) :=
  LinearMap.pi fun i ↦ (Algebra.linearMap ℚ ℝ).comp
    (quinticAlpha i • coeff i.val + quinticBeta i • coeff 0)

theorem quinticMap_reduced (s : ℕ) (hs : 2 ≤ s) :
    quinticMap (halfReduced s) = fun i ↦ quinticFunctions i (s-2) := by
  funext i
  have he : s-2+3=s+1 := by omega
  fin_cases i
  · norm_num [quinticMap,quinticAlpha,quinticBeta,quinticFunctions,reduced_constant]
  · change (((-1)*coeff 1 (halfReduced s)+(1/6)*coeff 0 (halfReduced s) : ℚ) : ℝ) =
      (ExponentialCertificate.eval QuinticCertificate.coordinate1 (s-2+3) : ℝ)
    rw [reduced_one,reduced_constant,he,table_one]
    push_cast
    ring
  · change (((-30)*coeff 2 (halfReduced s)+(37/2)*coeff 0 (halfReduced s) : ℚ) : ℝ) =
      (ExponentialCertificate.eval QuinticCertificate.coordinate2 (s-2+3) : ℝ)
    rw [reduced_two,reduced_constant,he,table_two]
    push_cast
    ring
  · change (((-210)*coeff 3 (halfReduced s)+(129/2)*coeff 0 (halfReduced s) : ℚ) : ℝ) =
      (ExponentialCertificate.eval QuinticCertificate.coordinate3 (s-2+3) : ℝ)
    rw [reduced_three,reduced_constant,he,table_three]
    push_cast
    ring
  · change (((-1260)*coeff 4 (halfReduced s)+(1369/2)*coeff 0 (halfReduced s) : ℚ) : ℝ) =
      (ExponentialCertificate.eval QuinticCertificate.coordinate4 (s-2+3) : ℝ)
    rw [reduced_four,reduced_constant,he]
    change (((-1260)*(-(quarticCoordinate (s+1)+1369)/1260)+(1369/2)*(-2) : ℚ) : ℝ) =
      (quarticCoordinate (s+1) : ℝ)
    push_cast
    ring

/-- Five ordered prescribed parameters give independent normalized odd
harmonic quotients, beginning at the smallest admissible parameter. -/
theorem reduced_quintuple_independent (e : Fin 5 → ℕ) (he : StrictMono e)
    (hmin : 2 ≤ e 0) : LinearIndependent ℚ (fun i ↦ halfReduced (e i)) := by
  let r : Fin 5 → ℕ := fun i ↦ e i-2
  have hge (i : Fin 5) : 2 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hr : StrictMono r := by
    intro i j hij
    have h := he hij
    have hi := hge i
    have hj := hge j
    dsimp [r]
    omega
  have hd := positive_of_initial_consecutive quinticFunctions 0
    quintic_consecutive_positive r hr (fun _ ↦ Nat.zero_le _)
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero hd.ne').restrict_scalars' ℚ
  apply LinearIndependent.of_comp quinticMap
  have hfamily : (fun i ↦ quinticMap (halfReduced (e i))) =
      (fun i ↦ fun j ↦ quinticFunctions j (r i)) := by
    funext i
    exact quinticMap_reduced (e i) (hge i)
  change LinearIndependent ℚ (fun i ↦ quinticMap (halfReduced (e i)))
  rw [hfamily]
  exact hli

/-- Subtracting one member of a finite independent family preserves
independence of the remaining differences. -/
theorem differences_of_reduced_independence {n : ℕ} (e : Fin (n+1) → ℕ)
    (h : LinearIndependent ℚ (fun i ↦ halfReduced (e i))) :
    LinearIndependent ℚ (differences (e 0) (fun i : Fin n ↦ e i.succ)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  let b : Fin (n+1) → ℚ := Fin.cases (-∑ k : Fin n,a k) a
  have hb : ∑ k : Fin (n+1),b k • halfReduced (e k)=0 := by
    rw [Fin.sum_univ_succ]
    change (-∑ k : Fin n,a k) • halfReduced (e 0)+
      ∑ k : Fin n,a k • halfReduced (e k.succ)=0
    have ha' : ∑ k : Fin n,a k • (halfReduced (e k.succ)-halfReduced (e 0))=0 := ha
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at ha'
    calc
      _ = (∑ k : Fin n,a k • halfReduced (e k.succ))-
          (∑ k : Fin n,a k) • halfReduced (e 0) := by rw [neg_smul]; abel
      _ = 0 := ha'
  exact h b hb i.succ

/-- Four differences from the smallest of five prescribed parameters. -/
theorem reduced_four_differences_independent (e : Fin 5 → ℕ) (he : StrictMono e)
    (hmin : 2 ≤ e 0) :
    LinearIndependent ℚ (differences (e 0) (fun i : Fin 4 ↦ e i.succ)) :=
  differences_of_reduced_independence e (reduced_quintuple_independent e he hmin)

/-- Finite coefficient certificates recover the actual companion rows
without introducing any additional exponent-selection premise. -/
theorem companions_of_reduced_independence {n : ℕ} (e : Fin (n+1) → ℕ)
    (hge : ∀ i,2 ≤ e i) (j : ℕ) (hj : 0 < j)
    (hje : ∀ i,j < (e i+1)/2)
    (hl : LinearIndependent ℚ (fun i ↦ halfReduced (e i))) :
    AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (HalfBlocks.row (e i) j)) := by
  have h := companions_from_differences (e 0) (fun i : Fin n ↦ e i.succ) j hj
    (hge 0) (fun i ↦ hge i.succ) (hje 0) (fun i ↦ hje i.succ)
    (differences_of_reduced_independence e hl)
  convert h.comp (finSuccEquiv n) (finSuccEquiv n).injective using 1
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl

/-- Every five prescribed alternating companions at a common admissible
positive index are independent over all seed derivatives. -/
theorem quintuple_companions (e : Fin 5 → ℕ) (he : StrictMono e)
    (hmin : 3 ≤ e 0) (j : ℕ) (hj : 0 < j) (hje : j < (e 0+1)/2) :
    AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (HalfBlocks.row (e i) j)) := by
  have hge (i : Fin 5) : e 0 ≤ e i := he.monotone (Fin.zero_le i)
  exact companions_of_reduced_independence e (fun i ↦ by have := hge i; omega) j hj
    (fun i ↦ by have := hge i; omega) (reduced_quintuple_independent e he (by omega))

/-- The exact five-exponent theorem in actual companion notation. -/
theorem actual_quintuple_companions (e : Fin 5 → ℕ) (he : StrictMono e)
    (hmin : 4 ≤ e 0) (j : ℕ) (hj : 0 < j) (hje : j < e 0/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (alternatingCompanion (e i) j)) := by
  have hge (i : Fin 5) : 4 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hmono : StrictMono (fun i ↦ e i-1) := by
    intro i k hik
    have h := he hik
    have hi := hge i
    have hk := hge k
    change e i-1 < e k-1
    omega
  have h := quintuple_companions (fun i ↦ e i-1) hmono (by omega) j hj
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ e 0)] using hje)
  convert h using 1
  funext i
  simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by have := hge i; omega : 1 ≤ e i)]

/-- Every ordinary and alternating seed value remains independent jointly
with the five prescribed alternating companions over `ℂ(X)`. -/
theorem actual_quintuple_with_seeds (e : Fin 5 → ℕ) (he : StrictMono e)
    (hmin : 4 ≤ e 0) (j : ℕ) (hj : 0 < j) (hje : j < e 0/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) j))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_quintuple_companions e he hmin j hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
