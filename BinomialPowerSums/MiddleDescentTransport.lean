import BinomialPowerSums.MiddleDescentClasses
import BinomialPowerSums.MiddleDescentEtale
import BinomialPowerSums.DixonUniversalProperClass

/-! # Evaluating a restricted regular form on a coordinate chart

The actual restriction morphism is compatible with ring coordinates
on the open, including the algebra structures furnished by its two
presentations as a scheme over the parameter field.
-/
namespace BinomialPowerSums.MiddleDescent.Etale
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra VectorSheafScalars PeriodSubquotient Opposite
open TopologicalSpace AffineRegular KaehlerDifferential EtaleCurveDeRham
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open SchemeForms DivisorialLog.RingComplex DerivedOpenDirectImage
attribute [local instance] algRat tower
variable (A : Type) [CommRing A] [Algebra K A]

abbrev av := affineAlgebras K A
abbrev ac := fromAlgebraPresheaf (av A)
abbrev space := Spec (.of A)
abbrev base := Spec.map (CommRingCat.ofHom (algebraMap K A))

def overIso (g : space A ⟶ Spec (.of K)) (h : g = base A) :
    regularAlgebras g ≅ av A := by
  subst g
  exact affineAlgebrasIso K A

theorem overIso_top (g : space A ⟶ Spec (.of K)) (h : g = base A)
    (a : (regularAlgebras g).obj (op ⊤)) :
    ((overIso A g h).hom.app (op ⊤)).hom a = (show S A from a) := by
  subst g
  rfl

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (j : space A ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ p = base A)

abbrev transport := algebraPresheafComplexIso (overIso A (j ≫ p) hj)

def resMap : sheafDeRhamComplex p ⟶ (directComplex j K).obj (ac A) :=
  restrictionComplex j p ≫ (directComplex j K).map (transport A p j hj).hom

def onH : DivisorialLog.hypercohomology (sheafDeRhamComplex p) 1 →ₗ[K]
    DivisorialLog.hypercohomology (ac A) 1 :=
  ((hyperFunctor K (TopCat.of X) 1).map (resMap A p j hj) ≫
    (VectorSheafImage.hyperComparison K j.base 1).app (ac A)).hom

theorem onH_eq :
    onH A p j hj = ((hyperFunctor K (T A) 1).map (transport A p j hj).hom).hom.comp
      (restriction j p 1) := by
  let H := hyperFunctor K (TopCat.of X) 1
  have e : H.map (resMap A p j hj) ≫ (VectorSheafImage.hyperComparison K j.base 1).app (ac A) =
      (H.map (restrictionComplex j p) ≫ (VectorSheafImage.hyperComparison K j.base 1).app
        (sheafDeRhamComplex (j ≫ p))) ≫ (hyperFunctor K (T A) 1).map (transport A p j hj).hom := by
    rw [resMap,H.map_comp,Category.assoc,Category.assoc]
    exact congrArg (H.map (restrictionComplex j p) ≫ ·)
      ((VectorSheafImage.hyperComparison K j.base 1).naturality (transport A p j hj).hom)
  exact congrArg ModuleCat.Hom.hom e

variable [Smooth p]

include hj in
theorem exact_chart : (katzOdaSequence (av A)).ShortExact :=
  ShortComplex.shortExact_of_iso (katzOdaSequenceIso (overIso A (j ≫ p) hj))
    (katzOdaSequence_shortExact (j ≫ p))

theorem onH_horizontal :
    (gaussManinConnection p 1).Horizontal (katzOdaConnectionOfExact (exact_chart A p j hj) 1)
      (onH A p j hj) := by
  rw [onH_eq]
  let H := hyperFunctor K (T A) 1
  let e := (H.map (transport A p j hj).hom).hom
  have he : (gaussManinConnection (j ≫ p) 1).Horizontal
      (katzOdaConnectionOfExact (exact_chart A p j hj) 1) e :=
    katzOdaConnectionOfExact_iso (overIso A (j ≫ p) hj)
      (katzOdaSequence_shortExact (j ≫ p)) (exact_chart A p j hj) 1
  exact fun y => (congrArg e (affine_horizontal A p j hj 1 y)).trans (he _)

private abbrev jm := regularAlgebrasOpenIso p j
private abbrev coords := chartCoordinates p j hj
private abbrev U := j ''ᵁ ⊤
private abbrev L := Opens.grothendieckTopology (TopCat.of X)
private abbrev J' := Opens.grothendieckTopology (T A)
private abbrev θ := (toSheafify (L (X := X)) (formPresheaf (regularAlgebras p) 1)).app (op (U A j))
private abbrev η₁ := (toSheafify (J' A) (formPresheaf (av A) 1)).app (op ⊤)

omit [Smooth p] in
private theorem eval_coords (a : A) :
    ((overIso A (j ≫ p) hj).hom.app (op ⊤)).hom
      (((jm A p j).hom.app (op ⊤)).hom (coords A p j hj a)) = α A a := by
  rw [overIso_top]
  let f := Scheme.ΓSpecIso (CommRingCat.of A)
  let g := j.appIso ⊤
  have h : (f.inv ≫ g.inv) ≫ g.hom = f.inv := by rw [Category.assoc, Iso.inv_hom_id,Category.comp_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

omit [Smooth p] [Algebra K A] in
private theorem comp_unit {P Q : (T A).Presheaf (ModuleCat.{0} K)}
    (f : P ⟶ Q) (x : P.obj (op ⊤)) :
    ((presheafToSheaf (J' A) _).map f).hom.app (op ⊤) ((toSheafify (J' A) P).app (op ⊤) x) =
      (toSheafify (J' A) Q).app (op ⊤) (f.app (op ⊤) x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (NatTrans.congr_app (toSheafify_naturality (J' A) f).symm (op ⊤))) x

omit [Smooth p] [Algebra K A] in
private theorem comp_open (x : (formPresheaf (regularAlgebras p) 1).obj (op (U A j))) :
    ((openPullbackComplexIso p j).inv.f 1).hom.app (op ⊤) (θ A p j x) =
      (toSheafify (J' A) (formPresheaf (j.opensFunctor.op ⋙ regularAlgebras p) 1)).app (op ⊤) x := by
  let Q := formPresheaf (regularAlgebras p) 1
  let i := openPullbackComplexIso p j
  let u := (toSheafify (J' A) (j.opensFunctor.op ⋙ Q)).app (op ⊤)
  have he : u ≫ (i.hom.f 1).hom.app (op ⊤) = θ A p j :=
    NatTrans.congr_app (j.opensFunctor.toSheafify_pullbackSheafificationCompatibility
      (ModuleCat.{0} K) (Opens.grothendieckTopology (TopCat.of (space A))) (L (X := X)) Q) (op ⊤)
  have h : (i.hom.f 1).hom.app (op ⊤) ≫ (i.inv.f 1).hom.app (op ⊤) = 𝟙 _ :=
    congrArg (fun m => (m.f 1).hom.app (op ⊤)) i.hom_inv_id
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (show θ A p j ≫ (i.inv.f 1).hom.app (op ⊤) = u from by
      erw [← he,Category.assoc,h,Category.comp_id])) x

omit [Smooth p] in
theorem resMap_apply (w : ((sheafDeRhamComplex p).X 1).obj.obj (op ⊤))
    (a b : A)
    (hw : ((sheafDeRhamComplex p).X 1).obj.map (homOfLE (j.image_preimage_le ⊤)).op w =
      θ A p j (coords A p j hj a • exactWedge K (fun _ : Fin 1 => coords A p j hj b))) :
    ((resMap A p j hj).f 1).hom.app (op ⊤) w =
      η₁ A (α A a • exactWedge K (fun _ : Fin 1 => α A b)) := by
  let c := coords A p j hj
  let d := Functor.whiskerRight (jm A p j).hom (formFunctor K 1)
  let g := Functor.whiskerRight (overIso A (j ≫ p) hj).hom (formFunctor K 1)
  let Sh := presheafToSheaf (J' A) (ModuleCat.{0} K)
  change (Sh.map g).hom.app (op ⊤) ((Sh.map d).hom.app (op ⊤)
    (((openPullbackComplexIso p j).inv.f 1).hom.app (op ⊤)
      (((sheafDeRhamComplex p).X 1).obj.map (homOfLE (j.image_preimage_le ⊤)).op w))) = _
  erw [hw,comp_open,comp_unit A d,comp_unit A g]
  let r := ((jm A p j).hom.app (op ⊤)).hom
  let s := ((overIso A (j ≫ p) hj).hom.app (op ⊤)).hom
  change η₁ A (pullForm s 1 (pullForm r 1 (c a • exactWedge K (fun _ : Fin 1 => c b)))) = _
  rw [pull_exactWedge,pull_exactWedge]
  have h (a : A) : s (r (c a)) = α A a := eval_coords A p j hj a
  simp only [Function.comp_def,h]
  rfl

end
end BinomialPowerSums.MiddleDescent.Etale
