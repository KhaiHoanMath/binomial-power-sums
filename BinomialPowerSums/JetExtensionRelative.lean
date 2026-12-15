import BinomialPowerSums.JetExtensionPrescribed
import BinomialPowerSums.QuarticFifthMixtures
import BinomialPowerSums.SeedMixtureThree

/-!
# Arbitrary fifth-power representatives over both cubics and the quartic

A rational change of basis of the recurrence germs changes the derivative
coordinates by an invertible affine transformation over the parameter
field. We extend the argument of `QuarticFifthSpans` to the simultaneous
derivative field of all three earlier labels. Each selected fifth-power
row can start at an independently chosen derivative order.
-/

namespace BinomialPowerSums.JetExtension

open CompanionJets Companions Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "F5" => Label.solutions (Label.ordinary 2)
local notation "Q" => jetField QuarticJet.triple

local instance relativeGermsAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

theorem earlier_generates : IntermediateField.adjoin K (range earlierJets) = Q := by
  have h := congrArg IntermediateField.lift QuarticJet.Triple.eleven_jet_basis.2.1
  rw [IntermediateField.lift_adjoin,← range_comp,IntermediateField.lift_top] at h
  exact h

theorem fifth_over_earlier : AlgebraicIndependent Q fifth := by
  have h := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp twenty_three_independent).2
  rw [earlier_generates] at h
  exact h

theorem initial_over_earlier {ι : Type*} [Fintype ι]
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
    (fun j : Fin 3 => ordinaryCompanion 5 j.val) W 4 fifth_over_earlier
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

/-- Independent shifts are allowed even after the full three-label extension. -/
theorem shifted_over_earlier {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ F5)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) (k : ι → ℕ) :
    AlgebraicIndependent Q (fun p : ι × Fin 4 => jet (U p.1) (k p.1+p.2.val)) := by
  let E := jetField QuarticJet.triple
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  apply independent_of_mem_adjoin (initial_over_earlier U hU hi)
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

/-- Rational fifth-power coordinates that are independent over the full
three-label field. The four consecutive derivatives may start at any level. -/
theorem fifth_coordinates_over {ι : Type*} [Fintype ι]
    (W : ι → ℕ → ℚ) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) (k : Fin (germRank W) → ℕ) :
    ∃ x : Fin (4*germRank W) → L, AlgebraicIndependent Q x ∧
      IntermediateField.adjoin K (range x) = field W := by
  obtain ⟨Y,hY,hi,hs⟩ := FifthPartialRepresentatives.exists_independent_spanning_family W hW
  let e : Fin (4*germRank W) ≃ Fin (germRank W) × Fin 4 :=
    (finCongr (Nat.mul_comm 4 (germRank W))).trans finProdFinEquiv.symm
  let y := fun p : Fin (germRank W) × Fin 4 => jet (Y p.1) (k p.1+p.2.val)
  have hx : AlgebraicIndependent Q (y ∘ e) :=
    (shifted_over_earlier Y hY hi k).comp e e.injective
  refine ⟨y ∘ e,hx,?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ]
  exact (FifthPartialRepresentatives.shifted_jets_generate Y hY hi k).trans
    (field_eq_of_germSpan_eq Y W hs)


end
end BinomialPowerSums.JetExtension
