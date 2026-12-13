import Mathlib.CategoryTheory.Abelian.Refinements
import BinomialPowerSums.DerivedBoundaryExtension
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # Descent through short exact sequences of cochain complexes

A compatible pair of maps on successive filtered terms induces a map
on their quotient objects. This applies also to the signed right delay,
which preserves short exactness by degreewise inspection.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits UniversalExterior DerivedBoundary
open scoped ZeroObject
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [Abelian C]

/-- Functoriality of the signed right shift in nonnegative degrees. -/
def delay : CochainComplex C ℕ ⥤ CochainComplex C ℕ where
  obj := degreeDelay
  map := delayMap
  map_id _ := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero C).eq_of_src _ _
    | succ _ => rfl
  map_comp _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero C).eq_of_src _ _
    | succ _ => rfl

instance delay_zero : (delay C).PreservesZeroMorphisms where
  map_zero _ _ := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n <;> rfl

variable {C}

/-- Exactness of the delayed sequence, including the extra degree zero. -/
theorem delay_shortExact {S : ShortComplex (CochainComplex C ℕ)} (h : S.ShortExact) :
    (S.map (delay C)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | zero =>
    refine ShortComplex.ShortExact.mk' ?_ ((isZero_zero C).mono _) ((isZero_zero C).epi _)
    exact (ShortComplex.exact_iff_mono _ (by rfl)).mpr ((isZero_zero C).mono _)
  | succ n => exact (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp h n

section
variable {S T : ShortComplex C} (hs : S.ShortExact) (u : S.X₁ ⟶ T.X₁) (v : S.X₂ ⟶ T.X₂)
    (huv : S.f ≫ v = u ≫ T.f)

/-- Canonical map between the quotient objects of two sequences. -/
def through : S.X₃ ⟶ T.X₃ := by
  have := hs.epi_g
  exact hs.exact.desc (v ≫ T.g) (by rw [← Category.assoc, huv, Category.assoc, T.zero, comp_zero])

@[reassoc]
theorem through_fac : S.g ≫ through hs u v huv = v ≫ T.g := by
  have := hs.epi_g
  exact ShortComplex.Exact.g_desc _ _ _

end
/-- The bottom row of a diagram of three short exact columns is short
exact when its two upper rows are short exact. The proof uses local
lifts along epimorphisms in an arbitrary abelian category. -/
theorem bottom_shortExact {S T U : ShortComplex C} (v : S ⟶ T) (w : T ⟶ U)
    (hs : S.ShortExact) (ht : T.ShortExact)
    {z₁ : v.τ₁ ≫ w.τ₁ = 0} {z₂ : v.τ₂ ≫ w.τ₂ = 0} {z₃ : v.τ₃ ≫ w.τ₃ = 0}
    (h₁ : (ShortComplex.mk v.τ₁ w.τ₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk v.τ₂ w.τ₂ z₂).ShortExact)
    (h₃ : (ShortComplex.mk v.τ₃ w.τ₃ z₃).ShortExact) :
    U.ShortExact := by
  have e₁ : Epi w.τ₁ := h₁.epi_g
  have e₂ : Epi w.τ₂ := h₂.epi_g
  have e₃ : Epi w.τ₃ := h₃.epi_g
  have m₃ : Mono v.τ₃ := h₃.mono_f
  have := hs.mono_f
  have := hs.epi_g
  have := ht.mono_f
  have := ht.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    obtain ⟨B,π,hπ,y,hy⟩ := surjective_up_to_refinements_of_epi w.τ₂ x
    have hy' : (y ≫ T.g) ≫ w.τ₃ = 0 := by
      rw [Category.assoc, ← w.comm₂₃, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    obtain ⟨C',σ,hσ,z,hz⟩ := h₃.exact.exact_up_to_refinements (y ≫ T.g) hy'
    change σ ≫ y ≫ T.g = z ≫ v.τ₃ at hz
    obtain ⟨D,τ,hτ,t,ht'⟩ := surjective_up_to_refinements_of_epi S.g z
    let u := (τ ≫ σ ≫ y) - t ≫ v.τ₂
    have hu : u ≫ T.g = 0 := by
      unfold u
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hz, Category.assoc,
        v.comm₂₃, ← Category.assoc, ht', Category.assoc, sub_self]
    obtain ⟨E,ρ,hρ,r,hr⟩ := ht.exact.exact_up_to_refinements u hu
    refine ⟨E,ρ ≫ τ ≫ σ ≫ π,inferInstance,r ≫ w.τ₁,?_⟩
    rw [Category.assoc r, w.comm₁₂, ← Category.assoc r, ← hr, Category.assoc ρ]
    unfold u
    simp only [Preadditive.sub_comp, Category.assoc, z₂, comp_zero, sub_zero, hy]
  · apply Preadditive.mono_of_cancel_zero
    intro A x hx
    obtain ⟨B,π,hπ,y,hy⟩ := surjective_up_to_refinements_of_epi w.τ₁ x
    have hy' : (y ≫ T.f) ≫ w.τ₂ = 0 := by
      rw [Category.assoc, ← w.comm₁₂, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    obtain ⟨D,σ,hσ,z,hz⟩ := h₂.exact.exact_up_to_refinements (y ≫ T.f) hy'
    change σ ≫ y ≫ T.f = z ≫ v.τ₂ at hz
    have hz' : z ≫ S.g = 0 := by
      rw [← cancel_mono v.τ₃, zero_comp, Category.assoc, ← v.comm₂₃,
        ← Category.assoc z, ← hz, Category.assoc, Category.assoc, T.zero, comp_zero, comp_zero]
    obtain ⟨E,τ,hτ,t,ht'⟩ := hs.exact.exact_up_to_refinements z hz'
    have hu : τ ≫ σ ≫ y = t ≫ v.τ₁ := by
      rw [← cancel_mono T.f, Category.assoc, Category.assoc, hz, ← Category.assoc,
        ht', Category.assoc, Category.assoc, v.comm₁₂]
    rw [← cancel_epi π, hy, comp_zero, ← cancel_epi σ, comp_zero, ← cancel_epi τ,
      comp_zero, ← Category.assoc σ, ← Category.assoc τ, hu,
      Category.assoc, z₁, comp_zero]
  · have he : Epi (w.τ₂ ≫ U.g) := by rw [w.comm₂₃]; infer_instance
    exact epi_of_epi w.τ₂ _

end
end BinomialPowerSums.DivisorialLog.RingComplex
