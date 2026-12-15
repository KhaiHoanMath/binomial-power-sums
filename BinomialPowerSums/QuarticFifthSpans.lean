import BinomialPowerSums.QuarticFifthRelativeMixedDerivativeField
import BinomialPowerSums.FifthCompanionSpanFields
import BinomialPowerSums.CubicQuarticDixonDerivativeBase

/-!
# Fifth-power germ families over the full quartic derivative field

Change the fifth basis, restrict to a subfamily and independently shift its
derivative blocks, all over the actual quartic field inside Laurent series.
This works for arbitrary representatives of the rational germs.
-/

namespace BinomialPowerSums.QuarticFifthSpans

open CompanionJets Companions Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields QuarticFifthAugmentedRelative
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "F5" => Label.solutions (Label.ordinary 2)
local notation "Q" => jetField QuarticJet.labels

local instance spansAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

theorem canonical_over_quartic :
    AlgebraicIndependent Q (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) p.2.val) := by
  have h := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp seventeen_laurent_jets_independent).2
  rw [quarticLaurentTuple_generates] at h
  exact h

theorem initial_over_quartic {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ F5)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) :
    AlgebraicIndependent Q (fun p : ι × Fin 4 => jet (U p.1) p.2.val) := by
  let x (i : ι) : F5 := ⟨(U i : SequenceGerm),hU i⟩
  have hx : LinearIndependent ℚ x := LinearIndependent.of_comp (F5).subtype hi
  obtain ⟨B,e,he,hB⟩ := FifthPartialRepresentatives.extend_to_basis x hx
  have rep (i : Fin 3) : ∃ u : ℕ → ℚ, (u : SequenceGerm) = (B i).val := by
    induction (B i).val using Germ.inductionOn with
    | _ u => exact ⟨u,rfl⟩
  choose W hW using rep
  have hspan : germSpan W = F5 := by
    change Submodule.span ℚ (range fun i => (W i : SequenceGerm)) = F5
    simp only [hW]
    change Submodule.span ℚ (range ((F5).subtype ∘ B)) = F5
    rw [range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top,
      Submodule.range_subtype]
  have hfull := CubicRepresentativeDerivativeFields.jets_independent_over_of_germ_span Q
    (fun j : Fin 3 => ordinaryCompanion 5 j.val) W 4 canonical_over_quartic
    (fun i => by rw [hspan]; exact (Label.ordinary 2).companion_mem i)
  have heprod : Function.Injective (fun p : ι × Fin 4 => (e p.1,p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    exact Prod.ext (he (congrArg (fun q : Fin 3 × Fin 4 => q.1) h))
      (congrArg (fun q : Fin 3 × Fin 4 => q.2) h)
  have hv := hfull.comp (fun p : ι × Fin 4 => (e p.1,p.2)) heprod
  apply CubicRepresentativeDerivativeFields.jets_independent_over_of_germ_span Q
    (fun i => W (e i)) U 4 hv
  intro i
  have hg : (W (e i) : SequenceGerm) = (U i : SequenceGerm) :=
    (hW (e i)).trans (congrArg Subtype.val (hB i))
  rw [hg]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Independent shifts are allowed even after the complete quartic extension. -/
theorem shifted_over_quartic {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ F5)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) (k : ι → ℕ) :
    AlgebraicIndependent Q (fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) := by
  let E := jetField QuarticJet.labels
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  apply independent_of_mem_adjoin (initial_over_quartic U hU hi)
  rintro ⟨i,n⟩
  let T := Algebra.adjoin E (range fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val))
  have hle : Algebra.adjoin K (range fun j : Fin 4 => jet (U i) (k i+j.val)) ≤
      T.restrictScalars K := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin (R := E) (A := L)
      (s := range fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) ⟨(i,j),rfl⟩
  exact hle (FifthCompanionShifted.jet_mem_shifted_algebra (U i) (hU i)
    (fun hz => hi.ne_zero i (Germ.coe_eq.mpr hz)) (k i) n.val)

end
end BinomialPowerSums.QuarticFifthSpans
