import BinomialPowerSums.JetAffineIndices
import BinomialPowerSums.SeedMixtureGerms

/-!
# The homogeneous part of a span of recurrence germs

For a subspace S of the full solution space D, write H for the low
(Taylor) germs. A basis of S consists of a basis of S ∩ H and a list
independent modulo H. The second list extends to a basis modulo H in D.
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


def low (f : Label) := germSpan (taylorSequence f)

theorem low_le (f : Label) : low f ≤ f.solutions := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact f.companion_mem (taylorIndex f i)

theorem finite_solutions (f : Label) : Module.Finite ℚ f.solutions := by
  rw [solutions_eq_span]
  exact Module.Finite.span_of_finite _ (finite_range _)

theorem solution_rank (f : Label) : finrank ℚ f.solutions = f.width := by
  rw [solutions_eq_span,germSpan,finrank_span_eq_card
    (MixedCompanionGermFields.germ_independent_of_series_independent f.companion
      (LucasRelations.companions_independent f)),Fintype.card_fin]

theorem low_rank (f : Label) : finrank ℚ (low f) = f.homogeneous := by
  have hi : Function.Injective (taylorIndex f) := fun _ _ h => Fin.ext (congrArg (fun j : Fin f.width => j.val) h)
  have ht := (MixedCompanionGermFields.germ_independent_of_series_independent f.companion
    (LucasRelations.companions_independent f)).comp (taylorIndex f) hi
  exact (finrank_span_eq_card ht).trans ((Fintype.card_fin _).trans (taylor_count f))

theorem high_count (f : Label) : Fintype.card (highRows f) = f.width - f.homogeneous := by
  let e : highRows f ≃ Fin (f.width - f.homogeneous) :=
    { toFun := fun j => ⟨j.val.val - f.homogeneous,by have := j.prop; omega⟩
      invFun := fun i => ⟨⟨f.homogeneous + i.val,by omega⟩,by simp⟩
      left_inv := by
        intro j
        exact Subtype.ext (Fin.ext (Nat.add_sub_of_le j.prop))
      right_inv := by
        intro i
        exact Fin.ext (Nat.add_sub_cancel_left _ _) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem finite_subspace {P Q : G} (hp : P ≤ Q) [Module.Finite ℚ Q] :
    Module.Finite ℚ P :=
  Module.Finite.of_injective (Submodule.inclusion hp) (Submodule.inclusion_injective hp)

theorem complement {P Q : G} (hp : P ≤ Q) [Module.Finite ℚ Q] :
    ∃ R : G, R ≤ Q ∧ P ⊔ R = Q ∧ finrank ℚ P + finrank ℚ R = finrank ℚ Q := by
  obtain ⟨T,hT⟩ := P.exists_isCompl
  let R := T ⊓ Q
  have he : P ⊔ R = Q := by
    rw [show R = T ⊓ Q from rfl,← sup_inf_assoc_of_le T hp,hT.sup_eq_top,top_inf_eq]
  have hz : P ⊓ R = ⊥ := by rw [show R = _ from rfl,← inf_assoc,hT.inf_eq_bot,bot_inf_eq]
  have : Module.Finite ℚ P := finite_subspace hp
  have : Module.Finite ℚ R := finite_subspace (show R ≤ Q from inf_le_right)
  refine ⟨R,inf_le_right,he,?_⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,he,hz,finrank_bot,add_zero]

theorem representatives (S : G) [Module.Finite ℚ S] :
    ∃ u : Fin (finrank ℚ S) → ℕ → ℚ,
      LinearIndependent ℚ (fun i => (u i : SequenceGerm)) ∧ germSpan u = S := by
  let b := finBasis ℚ S
  have rep (i : Fin (finrank ℚ S)) : ∃ v : ℕ → ℚ, (v : SequenceGerm) = (b i).val := by
    induction (b i).val using Germ.inductionOn with
    | _ v => exact ⟨v,rfl⟩
  choose u hu using rep
  have he : (fun i => (u i : SequenceGerm)) = S.subtype ∘ b := funext hu
  refine ⟨u,?_,?_⟩
  · rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  · rw [germSpan,he,range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,
      Submodule.range_subtype]

theorem span_sum {ι κ : Type*} (u : ι → ℕ → ℚ) (v : κ → ℕ → ℚ) :
    germSpan (Sum.elim u v) = germSpan u ⊔ germSpan v := by
  unfold germSpan
  rw [← Submodule.span_union]
  congr 1
  ext x
  exact ⟨by rintro ⟨i|j,rfl⟩; exact Or.inl (mem_range_self i); exact Or.inr (mem_range_self j),
    by rintro (⟨i,rfl⟩|⟨j,rfl⟩); exact ⟨.inl i,rfl⟩; exact ⟨.inr j,rfl⟩⟩

end GermJets

end
end BinomialPowerSums.CompanionJets
