import BinomialPowerSums.WeierstrassProjectiveClosure
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
/-! # Smooth charts on reduced closed subschemes
An immersion of a reduced scheme whose range is the intersection of an open
with a closed locus is an open immersion into the reduced closed subscheme.
-/
namespace BinomialPowerSums.ReducedCharts
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} (Z : Closeds Y)
abbrev locus := (vanishingIdeal Z).subscheme
abbrev inclusion := (vanishingIdeal Z).subschemeι
instance : IsReduced (locus Z) := by
  let I := vanishingIdeal Z
  have hI : I.radical = I := by
    rw [← vanishingIdeal_support]
    congr 1
  let D := I.subschemeCover.openCover
  apply (IsReduced.iff_of_openCover _ D).mpr
  intro i
  let U : Y.affineOpens := i
  have hr : (I.ideal U).IsRadical := by
    apply Ideal.radical_eq_iff.mp
    exact congrArg (fun J : Y.IdealSheafData => J.ideal i) hI
  have : _root_.IsReduced (Γ(Y,U.1) ⧸ I.ideal U) := (Ideal.isRadical_iff_quotient_reduced _).mp hr
  exact inferInstanceAs (IsReduced (Spec (.of (Γ(Y,U.1) ⧸ I.ideal U))))

theorem range_inclusion : Set.range (inclusion Z) = (Z : Set Y) := by
  rw [inclusion, range_subschemeι, coe_support_vanishingIdeal]

variable (f : X ⟶ Y) [IsReduced X]
def lift (h : Set.range f ⊆ Z) : X ⟶ locus Z :=
  IsClosedImmersion.lift _ f <| by
    change (vanishingIdeal Z).subschemeι.ker ≤ f.ker
    rw [ker_subschemeι, ← map_bot f, ← Scheme.nilradical_eq_bot (X:=X), ← vanishingIdeal_top, map_vanishingIdeal]
    apply vanishingIdeal_antimono
    exact Closeds.closure_le.mpr (by simpa using h)
@[simp] theorem lift_fac (h : Set.range f ⊆ Z) :
    lift Z f h ≫ inclusion Z = f := IsClosedImmersion.lift_fac _ _ _

theorem open_of_range [IsImmersion f] (U : Y.Opens) (h : Set.range f = (Z : Set Y) ∩ U) :
    IsOpenImmersion (lift Z f (h ▸ Set.inter_subset_left)) := by
  let g := lift Z f (h ▸ Set.inter_subset_left)
  let V := inclusion Z ⁻¹ᵁ U
  have hV : Set.range g = V := by
    ext z
    have hz : inclusion Z z ∈ (Z : Set Y) := range_inclusion Z ▸ Set.mem_range_self z
    change (∃ x, g x=z) ↔ inclusion Z z ∈ U
    constructor
    · rintro ⟨x,rfl⟩
      have he : inclusion Z (g x) = f x := congr($(lift_fac Z f _) x)
      exact he ▸ ((h ▸ Set.mem_range_self x) : f x ∈ (Z : Set Y) ∩ U).2
    · intro hzU
      have hx : inclusion Z z ∈ Set.range f := h ▸ ⟨hz,hzU⟩
      obtain ⟨x,hx⟩ := hx
      exact ⟨x,(inclusion Z).isClosedEmbedding.injective ((congr($(lift_fac Z f _) x)).trans hx)⟩
  let a := IsOpenImmersion.lift V.ι g (by simp [hV])
  have ha : a ≫ V.ι = g := IsOpenImmersion.lift_fac ..
  have : IsImmersion (g ≫ inclusion Z) := (lift_fac Z f _).symm ▸ inferInstanceAs (IsImmersion f)
  have : IsImmersion g := IsImmersion.of_comp g (inclusion Z)
  have : IsImmersion (a ≫ V.ι) := ha ▸ inferInstance
  have : IsImmersion a := IsImmersion.of_comp a V.ι
  have hs : Function.Surjective a := by
    intro v
    obtain ⟨x,hx⟩ := (hV ▸ v.2 : v.1 ∈ Set.range g)
    exact ⟨x,Subtype.ext ((congr($ha x)).trans hx)⟩
  have : IsClosedImmersion a := ⟨a.isEmbedding, by simp [Set.range_eq_univ.mpr hs]⟩
  have : Surjective a := ⟨hs⟩
  have := isIso_of_isClosedImmersion_of_surjective a
  change IsOpenImmersion g
  rw [← ha]
  infer_instance
end
end BinomialPowerSums.ReducedCharts
