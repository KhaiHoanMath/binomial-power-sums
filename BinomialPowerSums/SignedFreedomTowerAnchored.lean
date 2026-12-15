import BinomialPowerSums.SignedFreedomTowerCompatible
import BinomialPowerSums.SignedFreedomRecurring

/-!
# A first signed row and all the higher rotating pairs

Choose one exponent for a signed companion at index one, besides its
assigned terminal index. Use the full-prime correction while adjoining
ordinary rows. The first half-prime step then recovers the actual
companion while retaining its velocity.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

/-- Transfer an independent family containing a single corrected row
to the first stage, retaining its velocity for the later stages. -/
theorem first_anchored (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hsi : Function.Injective s)
    (hj : ∀ i,0 < j i) (q : ι) (hq : 1 < j q)
    (v : ν → ℚ⟦X⟧) (hv : ∀ i,First 1 (v i) 0)
    (hmem : ∀ i,Supported HalfBlocks.m 0 (rationalLift (v i)))
    (hjoint : ∀ (n : ℕ) (u : Fin n → ℚ⟦X⟧), (∀ i,OddDigitLaw.EventualLaw (u i)) →
      (∀ i,coeff 0 (u i) = 0) → LinearIndependent ℚ u →
      AlgebraicIndependent E (Sum.elim (fun i => rationalLift (v i))
        (fun o : Option (Fin n) => rationalLift (o.elim (Digits.corrected (s q)) u)))) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun o : Option ν => rationalLift (o.elim (HalfBlocks.row (s q) 1) v))) := by
  let w := fun o : Option ν => o.elim (Digits.corrected (s q)) v
  have hw (o : Option ν) : First 1 (w o) 0 := by
    cases o with
    | none => exact Digits.corrected_fixed (hs q)
    | some i => exact hv i
  have hw' (o : Option ν) : Supported HalfBlocks.m 0 (rationalLift (w o)) := by
    cases o with
    | none => exact Digits.corrected_supported (hs q)
    | some i => exact hmem i
  have h := start s j hs hj w hw (reduced_of_joint w hw' (by
    intro n u hu hz hl
    let e : (Option ν) ⊕ Fin n → ν ⊕ Option (Fin n)
      | .inl none => .inr none
      | .inl (some i) => .inl i
      | .inr i => .inr (some i)
    have he : Function.Injective e := by
      rintro ((_|i)|i) ((_|l)|l) h <;> simp [e] at h ⊢ <;> assumption
    convert (hjoint n u hu hz hl).comp e he using 1
    funext z
    rcases z with (_|i)|i <;> rfl) s hs hsi)
  let f := fun i => rationalLift (stage s j 1 i)
  let g := fun i => rationalLift (v i)
  have h' : AlgebraicIndependent E (fun o : Option (ι ⊕ ν) =>
      o.elim (rationalLift (Digits.corrected (s q))) (Sum.elim f g)) := by
    apply (swap_option f g _).mp
    have he : (fun o : Option ν => o.elim (rationalLift (Digits.corrected (s q))) g) =
        (fun o => rationalLift (w o)) := by
      funext o
      cases o <;> rfl
    rw [he]
    exact h
  have hx := replace_one _ _ (rationalLift (HalfBlocks.row (s q) 1)) h' (by
    intro A hx hA
    apply correct_mem _ (hs q) A hx
    have hu : rationalLift (stage s j 1 q) ∈ A := hA (Sum.inl q)
    rwa [stage,if_neg hq.not_ge] at hu)
  have he : (fun o : Option ν => rationalLift (o.elim (HalfBlocks.row (s q) 1) v)) =
      (fun o : Option ν => o.elim (rationalLift (HalfBlocks.row (s q) 1)) g) := by
    funext o
    cases o <;> rfl
  rw [he]
  exact (swap_option f g _).mpr hx

namespace Later

variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : ν → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,2 ≤ d i)
    (hc : Compatible P Q r d)

include hP hPQ hr hinj hne hd hc

/-- The first signed recurrence and arbitrary pairs at all selected
higher signed indices coexist with ordinary rotating pairs and
compatible extra rows from index two onwards. -/
theorem repeated (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (q : ι) (hq : 1 < j q)
    (a b : κ → ι) (k : κ → ℕ) (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i))
    (hki : Function.Injective k) :
    AlgebraicIndependent E
      (Sum.elim (fun i => series (Companions.alternatingCompanion (e i) (j i)))
        (Sum.elim (fun z : κ × Bool => series (Companions.alternatingCompanion
          (e (choose a b z)) (index k z)))
          (fun o => Option.elim o (series (Companions.alternatingCompanion (e q) 1))
            (ordinaryFamily P Q r d)))) := by
  let s := fun i => e i - 1
  have hs (i) : 3 ≤ s i := by dsimp [s]; have := hj i; have := hw i; omega
  have heq (i) : s i + 1 = e i := by dsimp [s]; have := hj i; have := hw i; omega
  have hsi : Function.Injective s := by
    intro i l hil
    apply he
    rw [← heq i,← heq l,hil]
  have hab' (i) : s (a i) < s (b i) := by
    have h := hab i
    rw [← heq,← heq] at h
    exact Nat.lt_of_succ_lt_succ h
  let v := rational P Q r d
  have hv (i) : First 1 (v i) 0 := by
    rcases i with ⟨n,u⟩|i
    · cases u <;> exact CrossConstants.ordinary_weighted_half_constant _ _ 1 (by decide)
    · exact CrossConstants.ordinary_weighted_half_constant _ _ 1 (by decide)
  have hmem (i) : Supported HalfBlocks.m 0 (rationalLift (v i)) := by
    rcases i with ⟨n,u⟩|i
    · cases u <;> exact CrossConstants.ordinary_supported_half _ _
    · exact CrossConstants.ordinary_supported_half _ _
  have h₁ := first_anchored s j hs hsi hj q hq v hv hmem
    (fun _ u hu hz hl => joint_later (hs q) P Q hP hPQ r d hr hinj hne hd hc u hu hz hl)
  let w := fun o => Option.elim o (HalfBlocks.row (s q) 1) v
  have hw' (m : ℕ) (hm : 0 < m) (o) : ∃ u,First (2*m-1) (w o) u := by
    cases o with
    | none => exact first_claim _ (hs q) m hm
    | some i =>
      refine ⟨0,?_⟩
      by_cases h : m=1
      · subst m
        exact hv i
      · exact (hv i).raise (by omega)
  have h := pairs_of_start s j hs hj (fun i => by rw [heq]; exact hw i)
    a b k hab' hk ha hb hki w hw' h₁
  have hrow (i m) : rationalLift (HalfBlocks.row (s i) m) =
      series (Companions.alternatingCompanion (e i) m) := by
    rw [HalfBlocks.row,heq,rationalLift_apply,lift_mk]
  have hw'' : (fun o => rationalLift (w o)) = (fun o =>
      Option.elim o (series (Companions.alternatingCompanion (e q) 1))
        (ordinaryFamily P Q r d)) := by
    rw [ordinaryFamily_eq P Q hP hPQ r d hr]
    funext o
    cases o
    · exact hrow _ _
    · rfl
  simpa only [rows,hrow,hw''] using h

local instance laterSeedBaseAlgebra : Algebra (RatFunc ℂ) E :=
  (field seeds).toSubalgebra.algebra
local instance laterSeedBaseTower : IsScalarTower (RatFunc ℂ) E L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=E) (A:=L) fun _ => rfl

/-- The same families together with all seed values. -/
theorem repeated_with_seeds (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (q : ι) (hq : 1 < j q)
    (a b : κ → ι) (k : κ → ℕ) (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i))
    (hki : Function.Injective k) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim
        (Sum.elim (fun i => series (Companions.alternatingCompanion (e i) (j i)))
        (Sum.elim (fun z : κ × Bool => series (Companions.alternatingCompanion
          (e (choose a b z)) (index k z)))
          (fun o => Option.elim o (series (Companions.alternatingCompanion (e q) 1))
            (ordinaryFamily P Q r d))))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=E) _
    (repeated P Q hP hPQ r d hr hinj hne hd hc e j he hj hw q hq a b k hab hk ha hb hki)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end Later
end
end BinomialPowerSums.SignedFreedom.Tower
