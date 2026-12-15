import BinomialPowerSums.JetAffineSingletonTails
import BinomialPowerSums.JetAffineSingletonHigh
import BinomialPowerSums.JetAffineSingletonLow
import BinomialPowerSums.QuarticRepresentativeSpanClassification

/-!
# Transcendence degree of an adapted pair of families

The lower family spans a subspace of homogeneous germs. The upper
family is independent modulo the full homogeneous germ space.
All d derivatives of each upper row are independent over the lower
field and generate the full extension.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm


attribute [local instance] tailsBase tailsModule tailsTower

private theorem tower {R A : Type} [Field R] [Field A] [Algebra R A]
    (E : IntermediateField R A) (T : IntermediateField E A) {m n : ℕ}
    (hE : Algebra.trdeg R E = m) (hT : Algebra.trdeg E T = n) :
    Algebra.trdeg R (T.restrictScalars R) = ↑(m+n) := by
  let : Algebra E T := T.toSubalgebra.algebra
  let : Algebra R T := (T.restrictScalars R).toSubalgebra.algebra
  let : IsScalarTower R E T :=
    .of_algebraMap_eq (R := R) (S := E) (A := T) (fun _ => rfl)
  let : FaithfulSMul R E :=
    (faithfulSMul_iff_algebraMap_injective R E).mpr (algebraMap R E).injective
  let : FaithfulSMul E T :=
    (faithfulSMul_iff_algebraMap_injective E T).mpr (algebraMap E T).injective
  have ht := trdeg_add_eq R E (A := T)
  rw [hE,hT] at ht
  exact ht.symm.trans (Nat.cast_add m n).symm

variable {I J : Type} (f : Label) (u : I → ℕ → ℚ) (v : J → ℕ → ℚ)
  (hv : germSpan v ≤ f.solutions)

include hv in
theorem adjoin_full :
    (IntermediateField.adjoin (field u)
      (range fun p : J × Fin f.order => jet (v p.1) p.2.val)).restrictScalars K =
      field (Sum.elim u v) := by
  rw [field,IntermediateField.adjoin_adjoin_left]
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ (⟨⟨i,k⟩,rfl⟩|⟨⟨j,k⟩,rfl⟩)
    · exact ⟨(.inl i,k),rfl⟩
    · exact ⟨(.inr j,k.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i|j,k⟩,rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (mem_range_self (i,k)))
    · exact mem_of_consecutive f (v j) (hv (Submodule.subset_span (mem_range_self j))) _ 0
        (fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨(j,i),by simp⟩)) k

variable [Fintype J] (hg : f.classicalImage)
    (hu : germSpan u ≤ low f)
    (hr : finrank ℚ ↥(low f ⊔ germSpan v) = f.homogeneous + Fintype.card J)
include hv hg hu hr

theorem relative_high :
    AlgebraicIndependent (field u) (fun p : J × Fin f.order => jet (v p.1) p.2.val) := by
  have he : field u ≤ lowField f := by
    rw [← low_field]
    exact field_le_of_germSpan_le u (taylorSequence f) hu
  let S := IntermediateField.extendScalars he
  have hi : AlgebraicIndependent S (fun p : J × Fin f.order => jet (v p.1) p.2.val) :=
    high_partial f hg v hv hr
  exact hi.restrictScalars (algebraMap (field u) S).injective

theorem adapted_trdeg {m : ℕ} (htr : Algebra.trdeg K (field u) = m) :
    Algebra.trdeg K (field (Sum.elim u v)) = ↑(m + Fintype.card J * f.order) := by
  rw [← adjoin_full f u v hv]
  refine tower _ _ htr ?_
  rw [QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg _
    (relative_high f u v hv hg hu hr),Fintype.card_prod,Fintype.card_fin]

end GermJets

end
end BinomialPowerSums.CompanionJets
