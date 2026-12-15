import BinomialPowerSums.JetExtensionSupport
import BinomialPowerSums.QuarticFifthRelativeSeventeenJets

/-!
# Quartic and augmented fifth systems in the common logarithm field

The previously constructed relative action supplies the first support
subgroup. We use all quartic solutions, including the companion, so that
fixing this field is a normal condition on the differential Galois group.
-/

namespace BinomialPowerSums.JetExtension

open DifferentialMatrix SeedGalois FifthComplex QuarticFifthAugmentedJoint
open QuarticFifthAugmentedRelative
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter logarithmAlgebra logarithmDifferentialAlgebra
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.differential
attribute [local instance] QuarticFifthAugmentedJoint.baseAlgebra
  QuarticFifthAugmentedJoint.differential QuarticFifthAugmentedJoint.differentialAlgebra
  QuarticFifthAugmentedJoint.constantAlgebra QuarticFifthAugmentedJoint.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 30000

local instance quarticSupportDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance quarticSupportDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

section
variable {S n : Type} [Field S] [Algebra K S] [Differential S] [DifferentialAlgebra K S]
    [Algebra ℂ S] [IsScalarTower ℂ K S] [Fintype n] [DecidableEq n]

omit [DifferentialAlgebra K S] [Algebra ℂ S] [IsScalarTower ℂ K S] in
def fixes (T : IntermediateField K S) : Subgroup (automorphisms S) where
  carrier := {g | ∀ x ∈ T, g.val x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x hx
    change g.val (h.val x) = x
    rw [hh _ hx,hg _ hx]
  inv_mem' := by
    intro g hg x hx
    change g.val.symm x = x
    exact g.val.symm_apply_eq.mpr (hg _ hx).symm

theorem fixes_normal
    (hc : ∀ x : S, x′ = 0 → ∃ c : ℂ, x = algebraMap ℂ S c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val) :
    (fixes (IntermediateField.adjoin K (Set.range (coordinates Y)))).Normal := by
  let T := IntermediateField.adjoin K (Set.range (coordinates Y))
  have hstab (g : automorphisms S) (x : S) (hx : x ∈ T) : g.val x ∈ T := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      have hm : g.val x ∈ (solutionRing (K := K) Y).map g.val.toAlgHom :=
        Subalgebra.mem_map.mpr ⟨x,Algebra.subset_adjoin hx,rfl⟩
      rw [differential_solutionRing_map_eq hc A Y hY g.val (fun x => (g.prop x).symm)] at hm
      exact IntermediateField.algebra_adjoin_le_adjoin K _ hm
    | algebraMap a => rw [g.val.commutes]; exact T.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact T.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact T.inv_mem hx
  constructor
  intro h hh g x hx
  change g.val (h.val (g.val.symm x)) = x
  rw [hh (g.val.symm x) (hstab g⁻¹ _ hx),g.val.apply_symm_apply]

end

def laurent : L →ₐ[K] E :=
  { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }

theorem laurent_diff (x : L) : laurent x′ = (laurent x)′ :=
  (FormalLog.derivative_coefficient L QuarticJet.x⁻¹ x).symm

theorem ordinary_constants (x : E) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c) := by
  obtain ⟨c,hc⟩ := FormalLog.Constants.logarithm_constants x hx
  exact ⟨c,hc.trans (FifthSolutionField.complex_constant_tower c)⟩

private def intoLog : Extension →ₐ[K] E :=
  { (ULift.ringEquiv : Ambient ≃+* E).toRingHom.comp field.val.toRingHom with
    commutes' := fun _ => rfl }

theorem quartic_covered :
    Covered FifthCompanionField.field.val (Set.range (laurent ∘ quarticLaurentTuple)) := by
  have hS : Generated Extension :=
    ⟨Index,inferInstance,inferInstance,systemMatrix,fundamentalUnit,fundamentalUnit_equation,
      fundamentalUnit_generates⟩
  have hF : Generated FifthCompanionField.Extension :=
    ⟨Fin 4 ⊕ Fin 2,inferInstance,inferInstance,FifthCompanionAffine.augmentedSystem,
      FifthCompanionField.fundamentalUnit,FifthCompanionField.fundamentalUnit_equation,
      FifthCompanionField.fractionRing⟩
  have hd (x : Extension) : intoLog x′ = (intoLog x)′ := rfl
  obtain ⟨p,_,hp⟩ := restriction hF hS (induced_constants ordinary_constants intoLog hd)
    fifthEmbedding fifthEmbedding_differential
  refine ⟨Extension,inferInstance,inferInstance,inferInstance,inferInstance,intoLog,
    fifthEmbedding,p,fixes quarticField,hS,hd,fun _ => rfl,hp,
    fixes_normal constants _ _ quarticUnit_equation,?_,?_⟩
  · intro σ
    obtain ⟨g,hg,hq,he⟩ := every_fifth_supported σ
    let a : automorphisms Extension := ⟨g,fun x => (hg x).symm⟩
    refine ⟨a,hq,Subtype.ext (AlgEquiv.ext fun x => fifthEmbedding.injective ?_)⟩
    exact (hp a x).trans (he x)
  · rintro _ ⟨i,rfl⟩
    exact ⟨quarticJetTuple i,congrArg ULift.down (quarticJetTuple_value i),
      fun _ hg => hg _ (quarticJetTuple_mem i)⟩

end
end BinomialPowerSums.JetExtension
