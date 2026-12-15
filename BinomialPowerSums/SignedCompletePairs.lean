import BinomialPowerSums.SignedCompleteDescent
import BinomialPowerSums.SeedPositivity
import BinomialPowerSums.CompanionJetsRepresentatives

/-!
# Signed pairs at repeated companion indices

There is no bound on the number of exponents using the same two
indices. It suffices to show that the determinant of the two directions is
nonzero. The test applies separately at each exponent.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Companions Coincident SignedHarmonicDigits SignedFreedom.Digits
  AperyConstants PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
local notation "L" => LaurentSeries ℂ
local notation "E" => field seeds
set_option maxHeartbeats 600000

theorem inv_zero (s : ℕ) : constantCoeff (inverse s) = 1 := by
  have h := congrArg constantCoeff (inverse_seed s)
  rw [map_mul,←S_seed,←coeff_zero_eq_constantCoeff_apply (S _ _),S_at_zero,if_pos rfl,
    mul_one,map_one] at h
  exact h

theorem initial (s j : ℕ) (hj : 0 < j) :
    coeff 0 (value s (2*j)) = 0 ∧ coeff 1 (value s (2*j)) = 0 ∧
    coeff 2 (value s (2*j)) = -alternatingCompanion (s+1) j 1 := by
  have h₀ : coeff 0 (HalfBlocks.row s j) = 0 := by
    rw [HalfBlocks.row,coeff_mk,alternatingCompanion,alternatingSeries]
    simp [row,side,coeff_one,hj.ne']
  have hu : constantCoeff (halfInverse s) = 1 := by
    have h := inv_zero s
    rw [inv_expansion,←coeff_zero_eq_constantCoeff_apply,
      show 0=2*0 by rfl,coeff_evenExpansion,pow_zero,one_mul] at h
    exact (coeff_zero_eq_constantCoeff_apply _).symm.trans h
  rw [← expansion_folded]
  have h₁ := coeff_evenExpansion_odd (folded s j) 0
  have h₂ := coeff_evenExpansion (folded s j) 1
  have hzero := coeff_evenExpansion (folded s j) 0
  have hr : constantCoeff (HalfBlocks.row s j) = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,h₀]
  rw [folded,coeff_one_mul,hr,hu,pow_one,mul_zero,mul_one,add_zero,neg_one_mul] at h₂
  rw [folded,coeff_zero_eq_constantCoeff_apply (HalfBlocks.row s j * _),map_mul constantCoeff,hr,
    zero_mul,mul_zero,mul_zero] at hzero
  refine ⟨hzero,h₁,?_⟩
  simpa only [folded,HalfBlocks.row,coeff_mk,mul_one] using h₂

theorem marker_one (s j : ℕ) (hj : 0 < j) :
    coeff 1 (M (s+1) (2*j)) = (halfPrimeCoefficient s j:ℚ)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let d := 2*k+1
  have hd : 2*(k+1) = d+1 := by unfold d; omega
  have ho : Odd d := odd_two_mul_add_one k
  have he : Even (d+1) := by rw [← hd]; exact even_two_mul _
  rw [M_at_one,hd,map_add,coeff_succ_mul_X,map_sub,coeff_geometric_pow,
    coeff_geometric_pow,coeff_geometric_pow,ho.neg_pow,one_pow,one_pow,
    halfPrimeCoefficient,if_neg (Nat.succ_ne_zero _),hd,show s+(d+1)-1 = s+d by omega]
  push_cast
  ring

variable {ι : Type*}

theorem finite_det [Fintype ι] (e : ι → ℕ) (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (j : ι × Bool → ℕ)
    (h : ∀ i, det (e i) (2*j (i,false)) (2*j (i,true)) ≠ 0) :
    AlgebraicIndependent E
      (fun z : ι × Bool ↦ series (alternatingCompanion (e z.1+1) (j z))) := by
  classical
  let x (z : ι × Bool) := folded (e z.1) (j z)
  let d (z : ι × Bool) := 2*j z
  have heq : evenExpansion ∘ x = (fun z : ι × Bool ↦ value (e z.1) (d z)) :=
    funext fun z ↦ expansion_folded _ _
  have hf : AlgebraicIndependent E (fun z ↦ HarmonicDigits.rationalLift (x z)) := by
    apply transfer (x:=x) _ (Finsupp.weight d)
    · rw [heq]
      intro m
      exact (monomial_law (fun z : ι × Bool ↦ Law.value (e:=e) z.1
        (by have := hr z.1; omega) (d z)) m 1).leading
    · rw [heq]
      exact paired he hr d h
  apply independent_of_mem_adjoin hf
  intro z
  let A := Algebra.adjoin E (Set.range
    (fun z : ι × Bool ↦ series (alternatingCompanion (e z.1+1) (j z))))
  have hy : HarmonicDigits.rationalLift (HalfBlocks.row (e z.1) (j z)) ∈ A := by
    rw [HalfBlocks.row,HarmonicDigits.rationalLift_apply,lift_mk]
    exact Algebra.subset_adjoin (Set.mem_range_self z)
  have hi : HarmonicDigits.rationalLift (halfInverse (e z.1)) ∈ A :=
    A.algebraMap_mem (⟨_,half_inverse_field _ (by have := hr z.1; omega)⟩ : E)
  dsimp only [x,folded]
  rw [map_mul]
  exact A.mul_mem hy hi

theorem pairs_det (e : ι → ℕ) (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (j k : ι → ℕ)
    (h : ∀ i, det (e i) (2*j i) (2*k i) ≠ 0) :
    AlgebraicIndependent E
      (fun z : ι × Bool ↦ series (alternatingCompanion (e z.1+1)
        (if z.2 then k z.1 else j z.1))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T ht
  let U := Prod.fst '' T
  let _ : Fintype U := (ht.image _).fintype
  let q (z : T) : U × Bool := (⟨z.val.1, Set.mem_image_of_mem _ z.property⟩,z.val.2)
  have hq : Function.Injective q := by
    intro a b hab
    exact Subtype.ext (Prod.ext (congrArg (fun y ↦ y.1.val) hab) (congrArg (fun y : U × Bool ↦ y.2) hab))
  have hf := finite_det (fun i : U ↦ e i.val) (he.comp Subtype.val_injective)
    (fun i ↦ hr i.val) (fun z ↦ if z.2 then k z.1.val else j z.1.val)
    (fun i ↦ h i.val)
  exact hf.comp q hq

end
end BinomialPowerSums.SignedComplete
