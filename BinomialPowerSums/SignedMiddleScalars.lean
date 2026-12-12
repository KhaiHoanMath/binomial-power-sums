import BinomialPowerSums.RelativeKaehlerSheaf
import Mathlib.RingTheory.Etale.Kaehler

/-! # Relative differentials after an unramified extension of constants

For a tower k → l → A with l/k formally unramified, relative one-forms
over k and l agree canonically. The comparison is natural in the algebra,
so regular forms can be transported on the actual signed compactification
without discarding its quadratic field of constants.
-/

namespace BinomialPowerSums.UnramifiedForms
open KaehlerDifferential SchemeForms
open scoped KaehlerDifferential TensorProduct
noncomputable section
universe u
variable (k l A : Type u) [Field k] [Field l] [Algebra k l]
  [Algebra.FormallyUnramified k l] [CommRing A] [Algebra k A] [Algebra l A]
  [IsScalarTower k l A]

/-- Changing the field of constants through an unramified extension
does not alter the module of relative one-forms. -/
def equiv : Ω[A⁄k] ≃ₗ[A] Ω[A⁄l] := by
  refine LinearEquiv.ofBijective (map k l A A) ⟨?_, map_surjective k l A⟩
  rw [← LinearMap.ker_eq_bot, ← range_mapBaseChange k l A]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro w
  have : Subsingleton (A ⊗[l] Ω[l⁄k]) := inferInstance
  rw [Subsingleton.elim w 0, map_zero]
  rfl

@[simp] theorem equiv_D (a : A) : equiv k l A (D k A a) = D l A a := map_D k l A A a

@[simp] theorem equiv_symm_D (a : A) : (equiv k l A).symm (D l A a) = D k A a := by
  rw [← equiv_D k l A, LinearEquiv.symm_apply_apply]

variable {k l A}
variable {B : Type u} [CommRing B] [Algebra k B] [Algebra l B] [IsScalarTower k l B]

/-- The comparison commutes with pullback along maps of l-algebras. -/
theorem pull_equiv (f : A →ₐ[l] B) (w : Ω[A⁄k]) :
    equiv k l B (pullOne (f.restrictScalars k) w) = pullOne f (equiv k l A w) := by
  have hw : w ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]; trivial
  refine Submodule.span_induction (p := fun w _ =>
    equiv k l B (pullOne (f.restrictScalars k) w) = pullOne f (equiv k l A w))
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩
    simp
  · simp
  · intro a b _ _ ha hb
    simp only [map_add,ha,hb]
  · intro a w _ h
    simp only [pullOne_smul,map_smul,AlgHom.restrictScalars_apply,h]

theorem pull_equiv_symm (f : A →ₐ[l] B) (w : Ω[A⁄l]) :
    pullOne (f.restrictScalars k) ((equiv k l A).symm w) =
      (equiv k l B).symm (pullOne f w) := by
  apply (equiv k l B).injective
  rw [pull_equiv,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- Cyclicity of the cotangent module descends with the constants. -/
theorem span_equiv_symm {w : Ω[A⁄l]} (h : Submodule.span A {w} = ⊤) :
    Submodule.span A {(equiv k l A).symm w} = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (h ▸ (Submodule.mem_top : equiv k l A v ∈ (⊤ : Submodule A Ω[A⁄l])))
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a,?_⟩
  apply (equiv k l A).injective
  rw [map_smul,LinearEquiv.apply_symm_apply]
  exact ha

end
end BinomialPowerSums.UnramifiedForms
