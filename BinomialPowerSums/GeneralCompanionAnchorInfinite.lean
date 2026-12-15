import BinomialPowerSums.GeneralCompanionAnchorAllIndices

/-!
# Every positive companion of one anchor, with an arbitrary distinct-exponent family

Finite character upgrades the proved finite prefixes to the entire
positive companion family at the anchor exponent. The other exponents
may be indexed by any type and each has its own positive companion
index. Independence holds over the field of all derivatives of the
labeled seeds (ordinary and alternating exponents at least three), and
jointly with all of their values over `C(z)`.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor.Positive

open PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Finite prefixes on the natural-number side and finite restrictions
on the other side suffice for the full sum-indexed family. -/
private theorem independent_sum_nat_of_finite_prefix
    {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (u : ℕ → E) (v : ι → E)
    (h : ∀ (N : ℕ) (t : Set ι), t.Finite →
      AlgebraicIndependent K
        (Sum.elim (fun q : Fin N => u q.val) (fun i : t => v i.val))) :
    AlgebraicIndependent K (Sum.elim u v) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inr_injective.injOn
  let bound : ℕ ⊕ ι → ℕ := Sum.elim Nat.succ (fun _ => 0)
  let N := hs.toFinset.sup bound
  have hN (n : ℕ) (hn : Sum.inl n ∈ s) : n < N := by
    have hb : n+1 ≤ N := Finset.le_sup (f := bound) (hs.mem_toFinset.mpr hn)
    exact lt_of_lt_of_le (Nat.lt_succ_self n) hb
  let e : s → Fin N ⊕ t := fun z => match z with
    | ⟨Sum.inl n,hn⟩ => Sum.inl ⟨n,hN n hn⟩
    | ⟨Sum.inr i,hi⟩ => Sum.inr ⟨i,hi⟩
  have heval (z : s) :
      Sum.map (fun q : Fin N => q.val) (fun i : t => i.val) (e z) = z.val := by
    rcases z with ⟨n | i,hz⟩ <;> rfl
  have he : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    rw [← heval x,← heval y,hxy]
  convert (h N t ht).comp e he using 1
  funext z
  rcases z with ⟨n | i,hz⟩ <;> rfl

/-- All positive companions at the anchor and one individually chosen
positive companion at each of any family of other distinct exponents. -/
theorem all_indices_and_variable_indices {ι : Type*}
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun n : ℕ => series (ordinaryCompanion anchor (n+1)))
        (fun i => series (ordinaryCompanion (r i) (j i)))) := by
  apply independent_sum_nat_of_finite_prefix
  intro N t ht
  let := ht.fintype
  exact finite_actual_block anchor hanchor N
    (fun i : t => r i.val) (fun i : t => j i.val)
    (fun i => hr i.val) (hinj.comp Subtype.val_injective)
    (fun i => hne i.val) (fun i => hj i.val)

local instance infiniteSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance infiniteSeedBaseTower :
    IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := LaurentSeries ℂ) fun _ => rfl

/-- The entire anchor family and arbitrary background family coexist
with all labeled ordinary and alternating seed values over the original
base. The labels have exponents at least three. -/
theorem all_indices_and_variable_indices_and_all_seeds {ι : Type*}
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim
        (fun n : ℕ => series (ordinaryCompanion anchor (n+1)))
        (fun i => series (ordinaryCompanion (r i) (j i))))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (all_indices_and_variable_indices anchor hanchor r j hr hinj hne hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor.Positive
