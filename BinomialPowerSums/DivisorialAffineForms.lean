import BinomialPowerSums.AffineExteriorSheaf
import BinomialPowerSums.DivisorialLogLocalTerms
import BinomialPowerSums.CartierCrossingQuasiIso
import Mathlib.CategoryTheory.Sites.CoverLifting

/-! # Exterior forms over affine opens of a scheme

For any affine open in a scheme over a field, the canonical map from exterior
Kähler forms of the section ring to sections of the sheaf of forms is an
isomorphism. This follows by restricting sheafification along the open immersion
from the spectrum of the section ring. On an affine intersection with the open
complement these maps identify the entire punctured de Rham complex, including
its differential, with the complex used for the affine comparison.
-/

namespace BinomialPowerSums
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

namespace UniversalExterior

private theorem unit_on_image {Y X : TopCat.{u}} {f : Y ⟶ X}
    (hf : Topology.IsOpenEmbedding f) (P : X.Presheaf (ModuleCat.{u} K))
    (W : Opens Y)
    (h : IsIso ((toSheafify (Opens.grothendieckTopology Y) (hf.functor.op ⋙ P)).app (op W))) :
    IsIso ((toSheafify (Opens.grothendieckTopology X) P).app (op (hf.functor.obj W))) := by
  let J := Opens.grothendieckTopology Y
  let L := Opens.grothendieckTopology X
  have := hf.functor_isContinuous
  have : hf.functor.IsCocontinuous J L :=
    (hf.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving J L).mpr
      (coverPreserving_opens_map f)
  let e := hf.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} K) J L
  have c := NatTrans.congr_app (hf.functor.toSheafify_pullbackSheafificationCompatibility
    (ModuleCat.{u} K) J L P) (op W)
  change (toSheafify J (hf.functor.op ⋙ P)).app (op W) ≫
      (e.hom.app P).hom.app (op W) = (toSheafify L P).app (op (hf.functor.obj W)) at c
  rw [← c]
  exact inferInstanceAs (IsIso ((toSheafify J (hf.functor.op ⋙ P)).app (op W) ≫
    (((sheafToPresheaf _ _).mapIso (e.app P)).app (op W)).hom))

private theorem unit_of_iso {X : TopCat.{u}} {P Q : X.Presheaf (ModuleCat.{u} K)} (e : P ≅ Q)
    (W : Opens X) (h : IsIso ((toSheafify (Opens.grothendieckTopology X) Q).app (op W))) :
    IsIso ((toSheafify (Opens.grothendieckTopology X) P).app (op W)) := by
  let J := Opens.grothendieckTopology X
  let s := ((sheafToPresheaf _ _).mapIso ((presheafToSheaf J _).mapIso e)).app (op W)
  have c := NatTrans.congr_app (toSheafify_naturality J e.hom) (op W)
  change e.hom.app (op W) ≫ (toSheafify J Q).app (op W) =
    (toSheafify J P).app (op W) ≫ s.hom at c
  apply (isIso_comp_right_iff ((toSheafify J P).app (op W)) s.hom).mp
  rw [← c]
  exact inferInstanceAs (IsIso ((e.app (op W)).hom ≫ (toSheafify J Q).app (op W)))

variable {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K))

/-- Via an open immersion the regular algebras restrict with their given
scalar action, since global constants restrict to the very same constants. -/
def regularAlgebrasOpenIso (f : Y ⟶ X) [IsOpenImmersion f] :
    f.opensFunctor.op ⋙ SchemeForms.regularAlgebras p ≅ SchemeForms.regularAlgebras (f ≫ p) := by
  let e (W : Y.Opens) : (SchemeForms.regularAlgebras p).obj (op (f ''ᵁ W)) ≃ₐ[K]
      (SchemeForms.regularAlgebras (f ≫ p)).obj (op W) := by
    refine AlgEquiv.ofRingEquiv (f := (f.appIso W).commRingCatIsoToRingEquiv) ?_
    intro x
    let res := X.presheaf.map (homOfLE (show f ''ᵁ W ≤ ⊤ from le_top)).op
    let res' := Y.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
    have h : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) ≫ res ≫ (f.appIso W).hom =
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (f ≫ p).appTop) ≫ res' := by
      dsimp only [res]
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.comp_appTop]
      simp only [Category.assoc]
      rfl
    exact congrArg (fun m : CommRingCat.of K ⟶ _ => m.hom x) h
  refine NatIso.ofComponents (fun W => CommAlgCat.isoMk (e W.unop)) ?_
  intro W V i
  ext x
  exact congrArg (fun m : Γ(X, f ''ᵁ W.unop) ⟶ _ => m.hom x) (f.appIso_hom_naturality i)

private theorem affine_unit_top {A : CommRingCat.{u}} (g : Spec A ⟶ Spec (.of K)) (n : ℕ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of (Spec A)))
      (formPresheaf (SchemeForms.regularAlgebras g) n)).app (op ⊤)) := by
  let φ := Spec.preimage g
  let _ : Algebra K A := φ.hom.toAlgebra
  have hg : g = Spec.map (CommRingCat.ofHom (algebraMap K A)) := (Spec.map_preimage g).symm
  rw [hg]
  apply unit_of_iso (Functor.isoWhiskerRight (affineAlgebrasIso K A) (formFunctor K n))
  have h := isIso_toSheafify_exterior_basic (K := K) (1 : A) n
  change IsIso ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A))
    (formPresheaf (affineAlgebras K A) n)).app (op (PrimeSpectrum.basicOpen (1 : A)))) at h
  rw [PrimeSpectrum.basicOpen_one] at h
  exact h

/-- On an arbitrary affine open the canonical sheafification map for
exterior Kähler forms is an isomorphism in every degree. -/
theorem isIso_toSheafify_exterior_affine {W : X.Opens} (hW : IsAffineOpen W) (n : ℕ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
      (formPresheaf (SchemeForms.regularAlgebras p) n)).app (op W)) := by
  let f := hW.fromSpec
  have h := unit_of_iso (Functor.isoWhiskerRight (regularAlgebrasOpenIso p f) (formFunctor K n))
    ⊤ (affine_unit_top (f ≫ p) n)
  have h' := unit_on_image (f := f.base) f.isOpenEmbedding (formPresheaf (SchemeForms.regularAlgebras p) n) ⊤ h
  change IsIso ((toSheafify _ (formPresheaf (SchemeForms.regularAlgebras p) n)).app (op (f ''ᵁ ⊤))) at h'
  rwa [Scheme.Hom.image_top_eq_opensRange, hW.opensRange_fromSpec] at h'

end UniversalExterior

namespace DivisorialLog
open UniversalExterior CartierCrossing

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X) (V : (Opens X)ᵒᵖ)

/-- The very map used to define the logarithmic generators is invertible
on forms of an affine intersection. -/
theorem isIso_puncturedUnit (h : IsAffineOpen (V.unop ⊓ U)) (n : ℕ) :
    IsIso (puncturedUnit p U n V) := by
  have h' : IsAffineOpen (X := X) (puncturedOpen U V).unop := by
    change IsAffineOpen (X := X) (U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop))
    rwa [Opens.functor_map_eq_inf]
  exact isIso_toSheafify_exterior_affine p h' n

/-- Differentiation of a form on the intersection agrees with the
differential in the direct image, even before assuming affineness. -/
theorem puncturedUnit_d (n : ℕ) :
    puncturedUnit p U n V ≫ (onComplementD p U n).app V =
      ModuleCat.ofHom (KaehlerDifferential.deRhamDifferential (A := K)
        (B := (SchemeForms.regularAlgebras p).obj (puncturedOpen U V)) n) ≫
        puncturedUnit p U (n+1) V :=
  (NatTrans.congr_app (toSheafify_naturality _
    (presheafDifferential (SchemeForms.regularAlgebras p) n)) (puncturedOpen U V)).symm

/-- The canonical isomorphism from the ordinary de Rham complex of the
affine intersection to the complex of sections used for logarithmic forms. -/
def puncturedUnitIso (h : IsAffineOpen (V.unop ⊓ U)) :
    punctureComplex K ((SchemeForms.regularAlgebras p).obj (puncturedOpen U V)) ≅
    (((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj V).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (CochainComplex.of (onComplement p U) (onComplementD p U) (onComplementD_squared p U)) := by
  have := isIso_puncturedUnit p U V h
  refine HomologicalComplex.Hom.isoOfComponents (fun n => asIso (puncturedUnit p U n V)) ?_
  rintro n j rfl
  have hd : (CochainComplex.of (onComplement p U) (onComplementD p U)
      (onComplementD_squared p U)).d n (n+1) = onComplementD p U n := by apply CochainComplex.of_d
  rw [punctureComplex_d, Functor.mapHomologicalComplex_obj_d, hd]
  exact puncturedUnit_d p U V n

@[simp] theorem puncturedUnitIso_hom_f (h : IsAffineOpen (V.unop ⊓ U)) (n : ℕ) :
    (puncturedUnitIso p U V h).hom.f n = puncturedUnit p U n V := rfl

end DivisorialLog
end
end BinomialPowerSums
