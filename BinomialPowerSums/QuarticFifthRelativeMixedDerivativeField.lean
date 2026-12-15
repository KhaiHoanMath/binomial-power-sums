import BinomialPowerSums.QuarticFifthRelativeSeventeenJets
import BinomialPowerSums.QuarticJetGeneration

/-!
# The complete ordinary quartic/fifth derivative field has degree seventeen

The prescribed two quartic seed jets, three quartic companion jets and
three fifth-power quartets rationally generate every derivative in both
canonical families. Their simultaneous independence gives the exact
complete mixed derivative field and its rational presentation.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

/-- The prescribed five quartic coordinates generate all quartic derivatives. -/
theorem quarticLaurentTuple_generates :
    IntermediateField.adjoin K (Set.range quarticLaurentTuple) =
      jetField QuarticJet.labels := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    cases p with
    | inl i =>
      exact IntermediateField.subset_adjoin K _
        ⟨⟨⟨Label.ordinary 1,rfl⟩,⟨0,by decide⟩⟩,Set.mem_univ _,i.val,rfl⟩
    | inr i =>
      exact IntermediateField.subset_adjoin K _
        ⟨⟨⟨Label.ordinary 1,rfl⟩,⟨1,by decide⟩⟩,Set.mem_univ _,i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨l,hl⟩,j⟩,_,n,rfl⟩
    have he : l = Label.ordinary 1 := hl
    subst l
    have hm := QuarticJet.initial_mem (Label.ordinary 1)
      (by simp [QuarticJet.triple]) j n
    apply IntermediateField.adjoin.mono K _ _ (show
      Set.range (fun i : Fin ((Label.ordinary 1).depth j) =>
        jet ((Label.ordinary 1).companion j) i.val) ⊆ Set.range quarticLaurentTuple from ?_) hm
    rintro _ ⟨i,rfl⟩
    change Fin 2 at j
    fin_cases j
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

/-- The actual Laurent-series field containing every derivative of every
canonical companion of the ordinary fourth and fifth powers. -/
def mixedDerivativeField : IntermediateField K L :=
  FifthCompanionJets.Field ⊔ jetField QuarticJet.labels

local instance mixedDerivativeFieldBaseAlgebra : Algebra K mixedDerivativeField :=
  mixedDerivativeField.toSubalgebra.algebra

/-- The seventeen prescribed original derivatives generate the full mixed
canonical derivative field rationally. -/
theorem mixedLaurentTuple_generates :
    IntermediateField.adjoin K (Set.range mixedLaurentTuple) = mixedDerivativeField := by
  rw [mixedLaurentTuple,Set.Sum.elim_range,IntermediateField.adjoin_union,
    FifthCompanionJets.twelve_laurent_jets_generate,quarticLaurentTuple_generates]
  rfl

local instance mixedDerivativeFieldInitialAlgebra : Algebra K
    (IntermediateField.adjoin K (Set.range mixedLaurentTuple)) :=
  (IntermediateField.adjoin K (Set.range mixedLaurentTuple)).toSubalgebra.algebra

/-- Exact transcendence degree for the complete ordinary quartic/fifth collection. -/
theorem mixedDerivativeField_trdeg : Algebra.trdeg K mixedDerivativeField = 17 := by
  calc
    Algebra.trdeg K mixedDerivativeField =
        Algebra.trdeg K (IntermediateField.adjoin K (Set.range mixedLaurentTuple)) :=
      (IntermediateField.equivOfEq mixedLaurentTuple_generates).trdeg_eq.symm
    _ = 17 := by
      simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
        Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] using
          QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
            mixedLaurentTuple seventeen_laurent_jets_independent

local instance mixedDerivativeFieldPolynomialAlgebra : Algebra K (MvPolynomial MixedJetIndex K) :=
  AddMonoidAlgebra.algebra

local instance mixedDerivativeFieldRationalFunctionAlgebra :
    Algebra K (FractionRing (MvPolynomial MixedJetIndex K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial MixedJetIndex K)

/-- The complete mixed derivative field is rational in exactly the
seventeen specified original initial derivatives. -/
def mixedDerivativeRationalEquiv :
    FractionRing (MvPolynomial MixedJetIndex K) ≃ₐ[K] mixedDerivativeField :=
  seventeen_laurent_jets_independent.aevalEquivField.trans
    (IntermediateField.equivOfEq mixedLaurentTuple_generates)

end
end BinomialPowerSums.QuarticFifthAugmentedRelative
