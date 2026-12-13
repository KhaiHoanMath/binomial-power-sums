import BinomialPowerSums.DiscreteChebyshev
import BinomialPowerSums.CoincidentOddAffine
import BinomialPowerSums.SignedPrescribedRecovery
import Mathlib.Data.Finset.Sort

/-! # Uniform prescribed alternating families of every finite cardinality

For each cardinality and each fixed reference exponent, one lower cutoff
works for every choice of distinct additional exponents. There are no
successive choices and no restrictions on the gaps. The cutoff may depend
on the cardinality and the reference.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset Filter PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits OddHarmonicRank HarmonicRank
open scoped Topology PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

local instance uniformSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance uniformSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- A nonsingular real coefficient matrix certifies rational independence
of the original formal series. -/
theorem independent_of_coefficient_determinant {n : ℕ} (w : Fin n → ℚ⟦X⟧)
    (c : Fin n → ℕ)
    (hd : Matrix.det (fun i j ↦ -((coeff (c j) (w i) : ℚ) : ℝ)) ≠ 0) :
    LinearIndependent ℚ w := by
  classical
  have h := Matrix.linearIndependent_rows_of_det_ne_zero hd
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  have he : ∑ k : Fin n, (a k : ℝ) •
      (fun j ↦ -((coeff (c j) (w k) : ℚ) : ℝ)) = 0 := by
    funext j
    have hq := congrArg (coeff (c j)) ha
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hq
    have hr : ∑ k : Fin n, (a k : ℝ)*((coeff (c j) (w k) : ℚ) : ℝ)=0 := by
      exact_mod_cast hq
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      mul_neg,Finset.sum_neg_distrib,neg_eq_zero] using hr
  exact_mod_cast h (fun k ↦ (a k : ℝ)) he i

private theorem difference_coefficient_limit (s n : ℕ) :
    Tendsto (fun r : ℕ ↦
      -((coeff (n+1) (halfReduced (r+4)-halfReduced s) : ℚ) : ℝ) /
        (peak (2*(n+1)+1) : ℝ)^r) atTop
      (𝓝 (-(OddHarmonicRank.leading (n+1)*(peak (2*(n+1)+1) : ℝ)^5))) := by
  have hp : (1:ℝ) < peak (2*(n+1)+1) := by
    exact_mod_cast one_lt_peak (by omega : 2 ≤ 2*(n+1)+1)
  have hc : Tendsto (fun r : ℕ ↦
      (((coeff (n+1) (halfReduced 3) : ℚ) : ℝ)-
        ((coeff (n+1) (halfReduced s) : ℚ) : ℝ)) /
        (peak (2*(n+1)+1) : ℝ)^r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp)
  have h := ((shifted_affine_limit n).add hc).neg
  simp only [add_zero] at h
  convert h using 1
  funext r
  simp only [halfAffine,map_sub,Rat.cast_sub]
  ring

private theorem sorted_differences_tail (n s : ℕ) :
    ∃ N : ℕ, ∀ r : Fin n → ℕ, StrictMono r → (∀ i,N ≤ r i) →
      LinearIndependent ℚ (fun i ↦ halfReduced (r i+4)-halfReduced s) := by
  let f : Fin n → ℕ → ℝ := fun i r ↦
    -((coeff (i.val+1) (halfReduced (r+4)-halfReduced s) : ℚ) : ℝ)
  let ρ : Fin n → ℝ := fun i ↦ (peak (2*(i.val+1)+1) : ℝ)
  let a : Fin n → ℝ := fun i ↦ -(OddHarmonicRank.leading (i.val+1)*(ρ i)^5)
  have hρ : StrictMono ρ := by
    intro i j hij
    have hij' : i.val < j.val := hij
    change (peak (2*(i.val+1)+1) : ℝ) < peak (2*(j.val+1)+1)
    exact_mod_cast peak_strictMonoOn (by change 1 ≤ 2*(i.val+1)+1; omega)
      (by change 1 ≤ 2*(j.val+1)+1; omega)
      (by omega : 2*(i.val+1)+1 < 2*(j.val+1)+1)
  have hp (i : Fin n) : 0 < ρ i := by
    change (0:ℝ) < peak (2*(i.val+1)+1)
    exact_mod_cast peak_pos (2*(i.val+1)+1)
  have ha (i : Fin n) : 0 < a i := by
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (OddHarmonicRank.leading_neg (i.val+1)) (pow_pos (hp i) 5))
  obtain ⟨N,hN⟩ := DiscreteChebyshev.eventually_positive f ρ a hρ hp ha
    (fun i ↦ difference_coefficient_limit s i.val)
  refine ⟨N,fun r hr hR ↦ ?_⟩
  exact independent_of_coefficient_determinant _ (fun i ↦ i.val+1) (hN r hr hR).ne'

/-- For each fixed reference and cardinality, every sufficiently large
tuple of distinct prescribed parameters has independent differences.
The lower cutoff is uniform over the entire tuple. -/
theorem uniform_differences (n s : ℕ) :
    ∃ N : ℕ, ∀ t : Fin n → ℕ, Function.Injective t → (∀ i,N ≤ t i) →
      LinearIndependent ℚ (differences s t) := by
  classical
  obtain ⟨N,hN⟩ := sorted_differences_tail n s
  refine ⟨N+4,fun t ht hT ↦ ?_⟩
  let e : Fin n → ℕ := fun i ↦ t i-4
  have he : Function.Injective e := by
    intro i j hij
    apply ht
    have hi := hT i
    have hj := hT j
    dsimp [e] at hij
    omega
  let S := Finset.univ.image e
  have hcard : S.card=n := by
    rw [Finset.card_image_of_injective _ he]
    exact Fintype.card_fin n
  let q : Fin n → ℕ := S.orderEmbOfFin hcard
  have hqN (i : Fin n) : N ≤ q i := by
    have hmem := Finset.orderEmbOfFin_mem S hcard i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hmem
    change e j=q i at hj
    have h := hT j
    dsimp [e] at hj
    omega
  have hq := hN q (S.orderEmbOfFin hcard).strictMono hqN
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
  change halfReduced (t i)-halfReduced s = halfReduced (q (a i)+4)-halfReduced s
  rw [ha]
  dsimp [e]
  rw [Nat.sub_add_cancel (by have := hT i; omega : 4 ≤ t i)]

/-- Generic finite recovery over the field of every ordinary and signed
seed derivative. The uniform theorem below supplies the displayed
linear-independence premise. -/
theorem companions_from_differences {ι : Type*} [Finite ι]
    (s : ℕ) (t : ι → ℕ) (j : ℕ) (hj : 0 < j)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (hjs : j < (s+1)/2) (hjt : ∀ i,j < (t i+1)/2)
    (hl : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) j)) := by
  let w : Empty → ℚ⟦X⟧ := fun e ↦ nomatch e
  have he : SeedInvariantScalars.extendedField w =
      (⊥ : IntermediateField (field seeds) (LaurentSeries ℂ)) := by
    simp [SeedInvariantScalars.extendedField]
    rintro _ ⟨e,_⟩
    cases e
  let : Algebra.IsAlgebraic (field seeds) (SeedInvariantScalars.extendedField w) := by
    constructor
    intro x
    have hx : (x : LaurentSeries ℂ) ∈ (⊥ : IntermediateField (field seeds) (LaurentSeries ℂ)) := by
      rw [← he]
      exact x.property
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hx
    have hxeq : algebraMap (field seeds) (SeedInvariantScalars.extendedField w) c=x :=
      Subtype.ext hc
    rw [← hxeq]
    exact isAlgebraic_algebraMap c
  have hb := OddDigitLaw.independent_of_linearIndependent _ (differences_law s t) hl
  have hbE : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s t i)) := hb.extendScalars _
  have h := relative_companions_from_differences w (fun e ↦ nomatch e) (fun e ↦ nomatch e)
    s t j hj hs ht hjs hjt hbE
  exact h.restrictScalars (algebraMap (field seeds) (SeedInvariantScalars.extendedField w)).injective

/-- Fix an admissible reference and a finite cardinality. Every
sufficiently large prescribed tuple is jointly independent with that
reference over all seed derivatives. -/
theorem uniform_companions_with_reference (n s j : ℕ) (hj : 0 < j)
    (hs : 2 ≤ s) (hjs : j < (s+1)/2) :
    ∃ N : ℕ, ∀ t : Fin n → ℕ, Function.Injective t → (∀ i,N ≤ t i) →
      AlgebraicIndependent (field seeds)
        (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) j)) := by
  obtain ⟨N,hN⟩ := uniform_differences n s
  refine ⟨max N (2*j+3),fun t ht hT ↦ ?_⟩
  apply companions_from_differences s t j hj hs
    (fun i ↦ by have := hT i; omega) hjs
    (fun i ↦ by have := hT i; omega)
  exact hN t ht (fun i ↦ le_trans (le_max_left _ _) (hT i))

/-- In actual exponent notation, each finite cardinality admits one
threshold beyond which every distinct prescribed alternating family is
independent at the fixed positive companion index. -/
theorem uniform_actual_companions (n j : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, ∀ r : Fin n → ℕ, Function.Injective r → (∀ i,N ≤ r i) →
      AlgebraicIndependent (field seeds) (fun i ↦ series (alternatingCompanion (r i) j)) := by
  obtain ⟨N,hN⟩ := uniform_companions_with_reference n (2*j+3) j hj (by omega) (by omega)
  refine ⟨N+1,fun r hr hR ↦ ?_⟩
  have hi : Function.Injective (fun i ↦ r i-1) := by
    intro i k hik
    apply hr
    have hri := hR i
    have hrk := hR k
    change r i-1=r k-1 at hik
    omega
  have h := (hN (fun i ↦ r i-1) hi (fun i ↦ by have := hR i; omega)).comp
    Option.some (Option.some_injective _)
  convert h using 1
  funext i
  change series (alternatingCompanion (r i) j) =
    (liftQ (mk (alternatingCompanion (r i-1+1) j)) : LaurentSeries ℂ)
  rw [Nat.sub_add_cancel (by have := hR i; omega : 1 ≤ r i)]
  exact (PrimeJet.lift_mk (alternatingCompanion (r i) j)).symm


/-- The uniform prescribed family and every ordinary and signed seed
value are jointly independent over the original field of rational functions. -/
theorem uniform_actual_with_seeds (n j : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, ∀ r : Fin n → ℕ, Function.Injective r → (∀ i,N ≤ r i) →
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim (fun i ↦ series (alternatingCompanion (r i) j))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨N,hN⟩ := uniform_actual_companions n j hj
  refine ⟨N,fun r hr hR ↦ ?_⟩
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _ (hN r hr hR)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
