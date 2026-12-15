import BinomialPowerSums.ProjectivePolynomialSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Coordinates as regular functions on projective space

On D₊(Xᵢ) take the actual element Xⱼ/Xᵢ of the scheme's structure sheaf.
It cuts out the open intersection with D₊(Xⱼ). The multiplication law
can be checked pointwise as an equality in each homogeneous localization.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ProjectivePolynomialChart MvPolynomial HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {k σ : Type} [CommRing k]

abbrev standard (k : Type) [CommRing k] (i : σ) : (projectiveSpace σ k).Opens :=
  Proj.basicOpen (Grading σ k) (X i)

def fraction (k : Type) [CommRing k] (i j : σ) : Chart k i :=
  Away.isLocalizationElem (𝒜 := Grading σ k) (isHomogeneous_X k i) (isHomogeneous_X k j)

def coord (k : Type) [CommRing k] (i j : σ) : Γ(projectiveSpace σ k, standard k i) :=
  Proj.awayToSection (Grading σ k) (X i) (fraction k i j)

theorem coord_self (i : σ) : coord k i i = 1 := by
  have h : fraction k i i = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [fraction,Away.isLocalizationElem,Away.val_mk,val_one,Localization.mk_eq_mk']
    exact IsLocalization.mk'_self _ _
  rw [coord,h,map_one]

theorem chart_coord (i j : σ) (h : j ≠ i) :
    chartEquiv k i (fraction k i j) = X ⟨j,h⟩ := by
  classical
  simp [fraction,Away.isLocalizationElem,chartEquiv_mk,h]

theorem coord_basicOpen (i j : σ) :
    (projectiveSpace σ k).basicOpen (coord k i j) = standard k i ⊓ standard k j := by
  let g := Proj.awayι (Grading σ k) (X i) (isHomogeneous_X k i) one_pos
  have h : g ⁻¹ᵁ (projectiveSpace σ k).basicOpen (coord k i j) = g ⁻¹ᵁ standard k j := by
    refine Eq.trans ?_ (Proj.awayι_preimage_basicOpen (Grading σ k)
      (isHomogeneous_X k i) one_pos (isHomogeneous_X k j) one_pos).symm
    let e := Proj.basicOpenIsoSpec (Grading σ k) (X i) (isHomogeneous_X k i) one_pos
    have he : g = e.inv ≫ (standard k i).ι := rfl
    rw [he,Scheme.Hom.comp_preimage,← Scheme.Opens.toSpecΓ_preimage_basicOpen,coord,
      ← SpecMap_preimage_basicOpen,← Scheme.Hom.comp_preimage]
    change e.inv ⁻¹ᵁ e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (fraction k i j) = _
    rw [← Scheme.Hom.comp_preimage,Iso.inv_hom_id]
    rfl
  have hr : g.opensRange = standard k i :=
    Proj.opensRange_awayι _ _ _ _
  have hh := congrArg (g ''ᵁ ·) h
  rw [g.image_preimage_eq_opensRange_inf,g.image_preimage_eq_opensRange_inf,
    hr,inf_eq_right.mpr ((projectiveSpace σ k).basicOpen_le _)] at hh
  exact hh

theorem coord_mul {V : (projectiveSpace σ k).Opens} {i j : σ} (hi : V ≤ standard k i)
    (hj : V ≤ standard k j) (l : σ) :
    (projectiveSpace σ k).presheaf.map (homOfLE hi).op (coord k i j) *
      (projectiveSpace σ k).presheaf.map (homOfLE hj).op (coord k j l) =
      (projectiveSpace σ k).presheaf.map (homOfLE hi).op (coord k i l) := by
  apply Subtype.ext
  ext ⟨p,hp⟩
  unfold coord fraction Away.isLocalizationElem
  erw [val_mul,ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply,ProjectiveSpectrum.Proj.awayToSection_apply]
  simp only [Away.val_mk,Localization.mk_eq_mk',IsLocalization.map_mk',RingHom.id_apply]
  erw [← IsLocalization.mk'_mul,← Localization.mk_eq_mk']
  refine Localization.mk_eq_mk_iff.mpr ?_
  rw [Localization.r_iff_exists]
  use 1
  simp
  ring

end
end BinomialPowerSums.KatzProjective
