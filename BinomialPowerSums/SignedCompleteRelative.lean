import BinomialPowerSums.SignedCompleteDeterminant
import Mathlib.Algebra.Algebra.Rat

/-!
# Adjoining arbitrary signed pairs to an independent family

Pairs can be removed one exponent at a time from a putative relation.
Every partial derivative in a variable belonging to such a pair vanishes
in a relation of minimum degree. The remaining polynomial is supported
on the known independent family.
-/

namespace BinomialPowerSums.SignedComplete

open Finset MvPolynomial Coincident DigitTangent SignedFreedom.Digits
  Companions AperyConstants PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local notation "E" => field seeds

variable {σ ι : Type*}

private def asRat {R : Type*} [Ring R] [Algebra ℚ R] (f : ℚ⟦X⟧ →+* R) : ℚ⟦X⟧ →ₐ[ℚ] R :=
  { f with commutes' := f.map_rat_algebraMap }

private theorem remove (P : MvPolynomial σ ℚ) (B : Set σ) (x : σ → ℚ⟦X⟧)
    (hx : AlgebraicIndependent ℚ (fun i : B ↦ x i.val))
    (hp : aeval x P = 0) (hd : ∀ i ∉ B, pderiv i P = 0) : P = 0 := by
  classical
  have hvars : ↑P.vars ⊆ Set.range (fun i : B ↦ i.val) := by
    intro i hi
    suffices i ∈ B from ⟨⟨i,this⟩,rfl⟩
    by_contra he
    obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support i).mp hi
    have hh := congrArg (coeff (m-Finsupp.single i 1)) (hd i he)
    rw [coeff_pderiv,coeff_zero,Finsupp.sub_add_single_one_cancel
      (Finsupp.mem_support_iff.mp hmi)] at hh
    exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hh).resolve_right (by positivity))
  obtain ⟨Q,rfl⟩ := exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective hvars
  rw [aeval_rename] at hp
  rw [algebraicIndependent_iff.mp hx Q hp,map_zero]

private theorem det_ne_of_ne {s j k : ℕ} (hs : 3 ≤ s) (hj : 0 < j) (hk : 0 < k)
    (hjs : j < (s+1)/2) (hks : k < (s+1)/2) (hne : j ≠ k) :
    det s (2*j) (2*k) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact det_ne hs hj h hks
  · intro hz
    exact det_ne hs hk h hjs (sub_eq_zero.mpr (sub_eq_zero.mp hz).symm)

private theorem extract [Fintype σ] [DecidableEq ι] (e : ι → ℕ) (l : σ → ι)
    (j : σ → ℕ) (g : σ → ℚ⟦X⟧)
    (hj : ∀ i, 0 < j i) (hw : ∀ i, j i < (e (l i)+1)/2)
    (hi : ∀ i k, l i=l k → j i=j k → i=k)
    (h : ∀ a, ∑ i, g i * vector e (l i) (2*j i) a = 0)
    (i : σ) (hpair : ∀ u v, l u = l i → l v = l i → u ≠ i → v ≠ i → u=v) :
    g i = 0 := by
  classical
  by_cases hk : ∃ k, l k = l i ∧ k ≠ i
  · obtain ⟨k,hk,hne⟩ := hk
    have hh (b : Bool) :
        g k * (if b then marked (e (l i)) (2*j k) else euler (value (e (l i)) (2*j k))) +
        g i * (if b then marked (e (l i)) (2*j i) else euler (value (e (l i)) (2*j i))) = 0 := by
      have hv := h (l i,b)
      rw [←sum_erase_add _ _ (mem_univ i),sum_eq_single_of_mem k
        (mem_erase.mpr ⟨hne,mem_univ _⟩)] at hv
      · simpa only [vector,hk,if_true] using hv
      · intro a ha hne'
        have hla : l i ≠ l a := fun he ↦ hne' (hpair a k he.symm hk (mem_erase.mp ha).1 hne)
        simp [vector,hla]
    have hs : 3 ≤ e (l i) := by have := hj i; have := hw i; omega
    have hdet := det_ne_of_ne hs (hj i) (hj k) (hw i) (by rw [←hk]; exact hw k)
      (fun he ↦ hne (hi k i hk he.symm))
    exact (solve (x:=g i) (y:=g k) hdet (hh false) (hh true)).1
  · have hv := h (l i,true)
    rw [sum_eq_single_of_mem i (mem_univ _)] at hv
    · simp only [vector,if_true] at hv
      apply (mul_eq_zero.mp hv).resolve_right
      intro hz
      have h₁ := (marked_initial (e (l i)) (j i) (hj i)).2
      rw [hz,map_zero] at h₁
      exact (HalfBlocks.amp_pos (hw i)).ne h₁
    · intro a _ hne
      have hla : l i ≠ l a := fun he ↦ hk ⟨a,he.symm,hne⟩
      simp [vector,hla]

theorem relative [Fintype ι] [Fintype σ]
    (e : ι → ℕ) (l : σ → ι) (j : σ → ℕ) (he : Function.Injective e)
    (hr : ∀ i, 3 ≤ e i) (hj : ∀ i, 0 < j i) (hw : ∀ i, j i < (e (l i)+1)/2)
    (hi : ∀ i k, l i=l k → j i=j k → i=k) (B : Set σ)
    (hb : AlgebraicIndependent E
      (fun i : B ↦ series (alternatingCompanion (e (l i.val)+1) (j i.val))))
    (hpair : ∀ i ∉ B, ∀ u v, l u = l i → l v = l i → u ≠ i → v ≠ i → u=v) :
    AlgebraicIndependent E
      (fun i ↦ series (alternatingCompanion (e (l i)+1) (j i))) := by
  classical
  let x (i : σ) := folded (e (l i)) (j i)
  let y (i : σ) := value (e (l i)) (2*j i)
  have heq : evenExpansion ∘ x = y := funext fun i ↦ expansion_folded _ _
  have hy : AlgebraicIndependent ℚ (fun i : B ↦ y i.val) := by
    have hfold : AlgebraicIndependent E (fun i : B ↦ HarmonicDigits.rationalLift (x i.val)) := by
      apply independent_of_mem_adjoin hb
      intro i
      let A := Algebra.adjoin E (Set.range (fun z : B ↦ HarmonicDigits.rationalLift (x z.val)))
      have hc : HarmonicDigits.rationalLift (HalfBlocks.F (e (l i.val))) ∈ A :=
        A.algebraMap_mem (⟨_,SignedHarmonicDigits.half_seed_field _
          (by have := hr (l i.val); omega)⟩ : E)
      have hu := A.mul_mem (show HarmonicDigits.rationalLift (x i.val) ∈ A from
        Algebra.subset_adjoin (Set.mem_range_self i)) hc
      rw [← map_mul,show x i.val = folded _ _ from rfl,folded,mul_assoc,
        SignedHarmonicDigits.half_inverse_seed,mul_one,
        HalfBlocks.row,HarmonicDigits.rationalLift_apply,lift_mk] at hu
      exact hu
    let signedCompleteRatTower := IsScalarTower.of_algebraMap_eq (R:=ℚ) (S:=E) (A:=L)
      fun q ↦ ((algebraMap E L).map_rat_algebraMap q).symm
    have hx : AlgebraicIndependent ℚ (fun i : B ↦ x i.val) :=
      AlgebraicIndependent.of_comp (asRat HarmonicDigits.rationalLift)
        (hfold.restrictScalars (algebraMap ℚ E).injective)
    rw [←heq]
    exact hx.map' (f:=asRat evenExpansion) expansion_injective
  have hval (i : σ) := Law.value (e:=e) (l i) (by have := hr (l i); omega) (2*j i)
  have hf : AlgebraicIndependent E (fun z ↦ HarmonicDigits.rationalLift (x z)) := by
    apply transfer (x:=x) _ (Finsupp.weight (fun i ↦ 2*j i))
    · rw [heq]
      intro m
      exact (monomial_law hval m 1).leading
    · rw [heq]
      apply independent_of_partials he hr hval
      intro P hp hd ih
      apply remove P B y hy hp
      intro i hiB
      apply ih
      exact extract e l j (fun a ↦ aeval y (pderiv a P)) hj hw hi (congrFun hd) i (hpair i hiB)
  apply independent_of_mem_adjoin hf
  intro z
  let A := Algebra.adjoin E (Set.range
    (fun i ↦ series (alternatingCompanion (e (l i)+1) (j i))))
  have hm : HarmonicDigits.rationalLift (HalfBlocks.row (e (l z)) (j z)) ∈ A := by
    rw [HalfBlocks.row,HarmonicDigits.rationalLift_apply,lift_mk]
    exact Algebra.subset_adjoin (Set.mem_range_self z)
  have hv : HarmonicDigits.rationalLift (SignedHarmonicDigits.halfInverse (e (l z))) ∈ A :=
    A.algebraMap_mem (⟨_,SignedHarmonicDigits.half_inverse_field _
      (by have := hr (l z); omega)⟩ : E)
  dsimp only [x,folded]
  rw [map_mul]
  exact A.mul_mem hm hv

end
end BinomialPowerSums.SignedComplete
