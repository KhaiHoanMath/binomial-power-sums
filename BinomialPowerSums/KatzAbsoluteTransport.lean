import BinomialPowerSums.KatzAbsoluteCocycle

/-!
# Naturality of the two cone projections under an augmentation

The augmented and unaugmented sequences use different presentations of the
shifted kernel. We require their identifications to commute. Quasi-isomorphism
of the quotient map then transfers the cone computation of the boundary.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CochainComplex CochainComplex.mappingCone
open DerivedOpenDirectImage VectorSheafScalars
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {T : TopCat.{0}} {S R : ShortComplex (CxQ T)}
    [S.X₁.IsStrictlyGE 0] [S.X₂.IsStrictlyGE 0] [S.X₃.IsStrictlyGE 0]
    [R.X₁.IsStrictlyGE 0] [R.X₂.IsStrictlyGE 0] [R.X₃.IsStrictlyGE 0]

def boundedMap {A B : CxQ T} [A.IsStrictlyGE 0] [B.IsStrictlyGE 0]
    (f : A ⟶ B) : input A ⟶ input B := ObjectProperty.homMk f

variable (φ : S ⟶ R) (e : S.X₁⟦(1 : ℤ)⟧ ≅ S.X₃) (u : R.X₁⟦(1 : ℤ)⟧ ≅ R.X₃)
    (hu : e.hom ≫ φ.τ₃ = φ.τ₁⟦(1 : ℤ)⟧' ≫ u.hom)

private def coneMap : coneInput S ⟶ coneInput R :=
  ObjectProperty.homMk (mappingCone.map S.f R.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)

private theorem coneMap_proj :
    coneMap φ ≫ proj R = proj S ≫ boundedMap φ.τ₃ :=
  ObjectProperty.hom_ext _ (descShortComplex_naturality φ)

include hu in
private theorem coneMap_leg :
    coneMap φ ≫ leg R u = leg S e ≫ boundedMap φ.τ₃ := by
  apply ObjectProperty.hom_ext
  change mappingCone.map S.f R.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫ (triangle R.f).mor₃ ≫ u.hom =
    ((triangle S.f).mor₃ ≫ e.hom) ≫ φ.τ₃
  have h : (triangle S.f).mor₃ ≫ φ.τ₁⟦(1 : ℤ)⟧' =
      mappingCone.map S.f R.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫ (triangle R.f).mor₃ :=
    (mappingCone.triangleMap S.f R.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm).comm₃
  rw [Category.assoc _ e.hom, hu, ← Category.assoc, ← h, Category.assoc]

theorem proj_iso (q : ℤ) (h : S.ShortExact) : IsIso ((derived ℚ T q).map (proj S)) :=
  derived_inverts ℚ T q (proj S) (quasiIso_descShortComplex h)

include hu in
theorem transport (q : ℤ) (hs : S.ShortExact) (hr : R.ShortExact) (h : QuasiIso φ.τ₃)
    (d : (derived ℚ T q).obj (input S.X₃) ⟶ (derived ℚ T q).obj (input S.X₃))
    (hd : (derived ℚ T q).map (proj S) ≫ d = (derived ℚ T q).map (leg S e))
    (d' : (derived ℚ T q).obj (input R.X₃) ⟶ (derived ℚ T q).obj (input R.X₃))
    (hd' : d ≫ (derived ℚ T q).map (boundedMap φ.τ₃) =
      (derived ℚ T q).map (boundedMap φ.τ₃) ≫ d') :
    (derived ℚ T q).map (proj R) ≫ d' = (derived ℚ T q).map (leg R u) := by
  let H := derived ℚ T q
  have h₁ : IsIso (H.map (proj S)) := proj_iso q hs
  have h₂ : IsIso (H.map (proj R)) := proj_iso q hr
  have h₃ : IsIso (H.map (boundedMap φ.τ₃)) := derived_inverts ℚ T q (boundedMap φ.τ₃) h
  have hi : IsIso (H.map (coneMap φ)) := by
    apply (isIso_comp_right_iff _ (H.map (proj R))).mp
    rw [← H.map_comp, coneMap_proj, H.map_comp]
    infer_instance
  apply (cancel_epi (H.map (coneMap φ))).mp
  change H.map (coneMap φ) ≫ H.map (proj R) ≫ d' = H.map (coneMap φ) ≫ H.map (leg R u)
  rw [← H.map_comp, coneMap_leg φ e u hu, H.map_comp, ← Category.assoc, ← H.map_comp,
    coneMap_proj, H.map_comp, Category.assoc, ← hd', ← Category.assoc, hd]

end
end BinomialPowerSums.KatzAbsolute
