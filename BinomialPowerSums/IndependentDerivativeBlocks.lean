import BinomialPowerSums.QuarticRepresentativeDerivativeFields

/-!
# Exact increments from independent rationally generating derivative blocks

If the chosen finite initial blocks are jointly algebraically independent
and each block rationally recovers its whole row, every ordering has the
specified relative transcendence degrees. The surrounding row family may
be infinite. This criterion uses generation, not an assumed degree formula.
-/

namespace BinomialPowerSums.CompanionJets

open Set
noncomputable section

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]

/-- Independent finite blocks which separately recover their rows give
the exact successive degrees in every order. -/
theorem increments_of_independent_initials
    (y : ι → ℕ → L) (s : ι → ℕ)
    (hi : AlgebraicIndependent K (fun z : Σ i, Fin (s i) => y z.1 z.2.val))
    (hgen : ∀ i n, y i n ∈ IntermediateField.adjoin K
      (range (fun a : Fin (s i) => y i a.val)))
    (ord : ι → ℕ) : Increments K y ord s := by
  classical
  intro i
  let P := {z : Σ j, Fin (s j) // ord z.1 < ord i}
  let p : P → L := fun z => y z.val.1 z.val.2.val
  let v : Fin (s i) → L := fun a => y i a.val
  let e : Fin (s i) ⊕ P → Σ j, Fin (s j) :=
    Sum.elim (fun a : Fin (s i) => (⟨i,a⟩ : Σ j, Fin (s j))) Subtype.val
  have he : Function.Injective e := by
    rintro (a|a) (b|b) h
    · have hab : a = b := by simpa only [e,Sum.elim_inl,Sigma.mk.inj_iff,heq_eq_eq,
        true_and] using h
      exact congrArg Sum.inl hab
    · have hk : i = b.val.1 := congrArg Sigma.fst h
      have hb := b.property
      rw [← hk] at hb
      exact (lt_irrefl _ hb).elim
    · have hk : a.val.1 = i := congrArg Sigma.fst h
      have ha := a.property
      rw [hk] at ha
      exact (lt_irrefl _ ha).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hsum : AlgebraicIndependent K (Sum.elim v p) := by
    convert hi.comp e he using 1
    funext z
    cases z <;> rfl
  have hprev : IntermediateField.adjoin K (range p) = previous K y ord i := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨z,rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨z.val.1,z.property,z.val.2.val,rfl⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨j,hj,n,rfl⟩
      apply IntermediateField.adjoin.mono K _ _ (show
        range (fun a : Fin (s j) => y j a.val) ⊆ range p from ?_) (hgen j n)
      rintro _ ⟨a,rfl⟩
      exact ⟨⟨⟨j,a⟩,hj⟩,rfl⟩
  have hrel := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [hprev] at hrel
  let E := previous K y ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfield : IntermediateField.adjoin E (range (y i)) =
      IntermediateField.adjoin E (range v) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨n,rfl⟩
      have hm : IntermediateField.adjoin K (range v) ≤
          (IntermediateField.adjoin E (range v)).restrictScalars K :=
        IntermediateField.adjoin_le_iff.mpr fun _ h => IntermediateField.subset_adjoin E _ h
      exact hm (hgen i n)
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨a,rfl⟩
      exact IntermediateField.subset_adjoin E _ ⟨a.val,rfl⟩
  change Algebra.trdeg E (IntermediateField.adjoin E (range (y i))) = s i
  rw [hfield]
  simpa only [Fintype.card_fin] using
    QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg v hrel

end
end BinomialPowerSums.CompanionJets
