import BinomialPowerSums.JetOrbitTotals

/-!
# Algebraicity over the prescribed tuple

This argument uses an inclusion of bases, so there is no finiteness
assumption on the label set.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

local notation "K" => RatFunc ℂ
attribute [local instance 2300] prescribedAlgebra

/-- The all-label enumeration cuts out a basis inside the prescribed
tuple. This also applies to an infinite collection. -/
theorem basis_inside_prescribed (t : Set Label) :
    ∃ e : (Σ i : CompanionIndex t, Fin (relativeDepth enumeration i)) → JetIndex t,
      Function.Injective e ∧ IsTranscendenceBasis K (jetTuple t ∘ e) := by
  let e : (Σ i : CompanionIndex t, Fin (relativeDepth enumeration i)) → JetIndex t :=
    fun z => ⟨z.1,Fin.castLE (relativeDepth_le_prescribed _ (ordered_enumeration t) z.1) z.2⟩
  refine ⟨e,?_,enumerated_basis t⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  obtain rfl : i = j := congrArg Sigma.fst he
  have he' : k.val = l.val := congrArg (fun z : JetIndex t => z.2.val) he
  rw [Fin.ext he']

theorem jetTuple_algebraic (t : Set Label) :
    Algebra.IsAlgebraic (Algebra.adjoin K (range (jetTuple t))) (jetField t) := by
  obtain ⟨e,_,hb⟩ := basis_inside_prescribed t
  have hm := Algebra.adjoin_mono (R := K) (Set.range_comp_subset_range e (jetTuple t))
  exact ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le hm (hb.isAlgebraic.1 x)⟩

/-- Every derivative is algebraic over the specified jets. -/
theorem jetField_algebraic (t : Set Label) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K (range (jetTuple t))) (jetField t) := by
  have ht := jetTuple_algebraic t
  exact ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le
    (IntermediateField.algebra_adjoin_le_adjoin K (range (jetTuple t))) (ht.1 x)⟩

theorem jetTuple_basis_iff (t : Set Label) :
    IsTranscendenceBasis K (jetTuple t) ↔ AlgebraicIndependent K (jetTuple t) :=
  ⟨fun h => h.1,fun h => h.isTranscendenceBasis_iff_isAlgebraic.mpr (jetTuple_algebraic t)⟩

end
end BinomialPowerSums.CompanionJets
