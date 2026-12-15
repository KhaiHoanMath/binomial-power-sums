import BinomialPowerSums.CompleteMixedCoordinates
import BinomialPowerSums.CompleteMixedJacobian

/-!
# Removing single ordinary positions and pairs of alternating positions

A polynomial of least degree in the mixed family cannot involve a
variable from a singleton ordinary exponent. Nor can it involve a
signed variable at an exponent with at most two positions. The
determinant for the signed directions holds for any two distinct
admissible indices. Both eliminations take place in the same relation.
-/

namespace BinomialPowerSums.CompleteMixed

open Finset MvPolynomial Coincident DigitTangent SignedFreedom.Digits
  Companions AperyConstants PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds
variable {ι σ τ : Type*}

def velocities [DecidableEq ι] (e : ι → Exponent) (a : σ → ι) (j : σ → ℕ)
    (b : τ → ι) (k : τ → ℕ) : σ ⊕ τ → Slots ι → ℚ⟦X⟧ :=
  Sum.elim (fun i ↦ ordinaryVector e (a i) (j i))
    (fun i ↦ signedVector e (b i) (k i))

variable [Fintype σ] [Fintype τ]

theorem extract_ordinary [DecidableEq ι] (e : ι → Exponent)
    (a : σ → ι) (j : σ → ℕ) (b : τ → ι) (k : τ → ℕ)
    (g : σ ⊕ τ → ℚ⟦X⟧) (h : ∀ z, ∑ i, g i * velocities e a j b k i z = 0)
    (i : σ) (hj : 0 < j i) (hu : ∀ t, a t = a i → t = i) : g (.inl i) = 0 := by
  have hh := h (.inl (a i))
  simp only [Fintype.sum_sum_type,velocities,Sum.elim_inl,Sum.elim_inr,
    ordinaryVector,signedVector,Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _),if_pos rfl] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (ordinary_euler _ _ hj)
  · intro t _ ht
    rw [if_neg (fun he ↦ ht (hu t he.symm)),mul_zero]

theorem extract_signed [DecidableEq ι] (e : ι → Exponent)
    (a : σ → ι) (j : σ → ℕ) (b : τ → ι) (k : τ → ℕ)
    (g : σ ⊕ τ → ℚ⟦X⟧) (h : ∀ z, ∑ i, g i * velocities e a j b k i z = 0)
    (hk : ∀ i, 0 < k i) (hw : ∀ i, k i < ((e (b i)).val+1)/2)
    (hi : ∀ i t, b i = b t → k i = k t → i = t)
    (i : τ) (hu : ∀ t v, b t = b i → b v = b i → t ≠ i → v ≠ i → t = v) :
    g (.inr i) = 0 := by
  apply SignedComplete.extract (fun x ↦ (e x).val) b k (fun z ↦ g (.inr z)) hk hw hi _ i hu
  intro z
  simpa only [Fintype.sum_sum_type,velocities,Sum.elim_inl,Sum.elim_inr,
    ordinaryVector,signedVector,Pi.zero_apply,mul_zero,sum_const_zero,zero_add] using h (.inr z)

theorem finite (r j : σ → ℕ) (s k : τ → ℕ)
    (hr : ∀ i,3 ≤ r i) (hj : ∀ i,0 < j i)
    (hk : ∀ i,0 < k i) (hw : ∀ i,k i < s i/2)
    (hi : ∀ i t,s i = s t → k i = k t → i=t)
    (B : Set (σ ⊕ τ))
    (hb : AlgebraicIndependent E (fun z : B ↦ entries r j s k z.val))
    (ho : ∀ i, Sum.inl i ∉ B → ∀ t, r t = r i → t = i)
    (ha : ∀ i, Sum.inr i ∉ B → ∀ t v, s t = s i → s v = s i → t ≠ i → v ≠ i → t = v) :
    AlgebraicIndependent E (entries r j s k) := by
  classical
  have hs (i : τ) : 4 ≤ s i := by have := hk i; have := hw i; omega
  let S := Set.range (Sum.elim r (fun i ↦ s i - 1))
  let _ := (Set.finite_range (Sum.elim r (fun i ↦ s i - 1))).fintype
  have hl (x : S) : 3 ≤ x.val := by
    obtain ⟨i|i,hi'⟩ := x.property
    · rw [←hi']; exact hr _
    · rw [←hi',Sum.elim_inr]; have := hs i; omega
  let e : S → Exponent := fun x ↦ ⟨x.val,hl x⟩
  let a (i : σ) : S := ⟨r i,⟨.inl i,rfl⟩⟩
  let b (i : τ) : S := ⟨s i-1,⟨.inr i,rfl⟩⟩
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg (fun x : Exponent ↦ x.val) h)
  have heq (i) : (e (b i)).val + 1 = s i := Nat.sub_add_cancel (by have := hs i; omega)
  have hbe (i t) (h : b i = b t) : s i = s t := by rw [← heq i,← heq t,h]
  let w := Sum.elim (fun i ↦ 2*j i) (fun i ↦ 2*k i)
  let x := evenExpansion ∘ ratios r j s k
  let v := velocities e a j b k
  have law (z) : Law e (w z) (x z) (v z) := by
    rcases z with i|i
    · exact Law.ordinary (a i) _
    · change Law e (2*k i) (evenExpansion (SignedComplete.folded (s i-1) (k i))) _
      rw [SignedComplete.expansion_folded]
      exact Law.signed (b i) _
  apply (normalized_iff r j s k hr hs id).mpr
  apply SignedComplete.transfer (x:=ratios r j s k) _ (Finsupp.weight w)
  · exact fun m ↦ (monomial_law law m 1).leading
  apply independent_of_partials he law
  intro P hp hd ih
  have hy : AlgebraicIndependent ℚ (fun z : B ↦ x z.val) :=
    restrict ((normalized_iff r j s k hr hs (fun z : B ↦ z.val)).mp hb)
  apply SignedComplete.remove P B x hy hp
  rintro (i|i) hn
  · exact ih _ (extract_ordinary e a j b k _ (congrFun hd) i (hj i)
      (fun t h ↦ ho i hn t (congrArg Subtype.val h)))
  · exact ih _ (extract_signed e a j b k _ (congrFun hd) hk
      (fun i ↦ by rw [heq]; exact hw i) (fun i t h ↦ hi i t (hbe i t h)) i
      (fun t v h1 h2 ↦ ha i hn t v (hbe t i h1) (hbe v i h2)))

end
end BinomialPowerSums.CompleteMixed
