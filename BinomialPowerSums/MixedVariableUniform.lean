import BinomialPowerSums.MixedVariableCompanions

/-! # Uniform mixed variable-index families of every finite signed size

For a prescribed signed cardinality, one exponent cutoff works for all
signed exponent choices and all companion-index assignments in both signs.
The ordinary exponents need only be distinct and at least five, and their
family may be infinite.
-/


namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
universe u

/-- Rational independence of signed differences implies independence
of the reduced quotients, because their common constant coefficient is
nonzero. -/
theorem reduced_linear_of_differences {n : ℕ} (s : ℕ) (t : Fin n → ℕ)
    (hl : LinearIndependent ℚ (differences s t)) :
    LinearIndependent ℚ (fun i ↦ halfReduced (t i)) := by
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro c hc i
  have hc₀ := congrArg (coeff 0) hc
  simp only [map_sum,map_smul,smul_eq_mul,reduced_constant,map_zero] at hc₀
  have hsum : ∑ k : Fin n,c k=0 := by
    have hmul : (∑ k : Fin n,c k)*(-2)=0 := by
      simpa only [Finset.sum_mul] using hc₀
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
  apply hl c ?_ i
  simp only [differences,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
    hsum,zero_smul,sub_zero]
  exact hc

/-- The ordinary family may be infinite in the mixed recovery theorem
from the actual signed quotient-independence certificate. -/
theorem joint_of_reduced {ι : Type*} {n : ℕ}
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (s k : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hk : ∀ i,0 < k i) (hks : ∀ i,k i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (k i)))
        (fun i ↦ rationalLift (U (r i-1) (j i)))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro a ha
  let t : Set ι := Sum.inr ⁻¹' a
  have ht : t.Finite := Set.Finite.preimage Sum.inr_injective.injOn ha
  let := ht.fintype
  let q : a → Fin n ⊕ t
    | ⟨Sum.inl i,_⟩ => Sum.inl i
    | ⟨Sum.inr i,hi⟩ => Sum.inr ⟨i,hi⟩
  have hqval (z : a) : Sum.map id Subtype.val (q z)=z.val := by
    rcases z with ⟨(i|i),hz⟩ <;> rfl
  have hq : Function.Injective q := by
    intro z w h
    apply Subtype.ext
    rw [← hqval z,← hqval w,h]
  have h := finite_joint_of_reduced (fun i : t ↦ r i.val) (fun i ↦ j i.val)
    (fun i ↦ hr i.val) (hinj.comp Subtype.val_injective) (fun i ↦ hj i.val)
    s k hs hk hks hlin
  convert h.comp q hq using 1
  funext z
  rcases z with ⟨(i|i),hz⟩ <;> rfl

/-- One signed-exponent cutoff depends only on the finite signed
cardinality, uniformly over every ordinary family and every positive
companion-index assignment on both sides. -/
theorem uniform (n : ℕ) :
    ∃ N : ℕ,∀ {ι : Type u} (r j : ι → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r → (∀ i,0 < j i) →
      ∀ e k : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
        (∀ i,0 < k i) → (∀ i,k i < e i/2) →
          AlgebraicIndependent (field seeds)
            (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
              (fun i ↦ series (ordinaryCompanion (r i) (j i)))) := by
  obtain ⟨N,hN⟩ := uniform_differences n 3
  refine ⟨max (N+1) 4,?_⟩
  intro ι r j hr hinj hj e k he hE hk hke
  have hmin (i : Fin n) : 4 ≤ e i := (le_max_right _ _).trans (hE i)
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i l hil
    apply he
    have hi := hmin i
    have hl := hmin l
    change e i-1=e l-1 at hil
    omega
  have hlin := reduced_linear_of_differences 3 (fun i ↦ e i-1)
    (hN (fun i ↦ e i-1) hei (fun i ↦ by have := hE i; omega))
  have h := joint_of_reduced r j hr hinj hj (fun i ↦ e i-1) k
    (fun i ↦ by have := hmin i; omega) hk
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)] using hke i)
    hlin
  convert h using 1
  funext z
  cases z with
  | inl i =>
    simp only [Sum.elim_inl,HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]
  | inr i =>
    simp only [Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]

end
end BinomialPowerSums.Coincident.MixedVariable
