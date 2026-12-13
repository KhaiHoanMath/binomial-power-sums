import BinomialPowerSums.KatzOdaSheaves
import BinomialPowerSums.FaceStratumLieDerivative
import BinomialPowerSums.UniversalAffineStructure

/-! # The lifted action on the complex of an affine face

Restricting scalars to ℚ turns the connection on each open into a
morphism of cochain complexes. We identify this action on the sheafified
Kähler complex by evaluating on the basis of distinguished opens. -/

namespace BinomialPowerSums.FaceStratumDeRham
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra RelativeTopDeRham AffineRegular ParameterCotangent
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

private abbrev A := FaceRing B E
private abbrev T := PrimeSpectrum.Top (A B E)
private abbrev J := Opens.grothendieckTopology (T B E)
private abbrev V := affineAlgebras K (A B E)
private abbrev F := stratumSheafComplex B E
private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev relP (q : ℕ) := formPresheaf (V B E) q ⋙ res
private abbrev rel := relativeOverBase (k := ℚ) (V B E)
private abbrev R := restrictVectorSheaves ℚ K (T B E)
private abbrev restricted := ((R B E).mapHomologicalComplex (.up ℕ)).obj (F B E)

private def sectionOperation (q : ℕ) :
    (R B E).obj ((F B E).X q) ⟶ (R B E).obj ((F B E).X q) where
  hom :=
    { app := fun U =>
        let M := ((R B E).obj ((F B E).X q)).obj.obj U
        let d : M →+ M := (stratumSectionConnection B E q U.unop).deriv
        ModuleCat.ofHom (X := ((R B E).obj ((F B E).X q)).obj.obj U)
          (Y := ((R B E).obj ((F B E).X q)).obj.obj U)
          { toFun := d
            map_add' := map_add _
            map_smul' := fun a x => map_rat_smul d a x }
      naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        (stratumSectionConnection_restrict B E q f.unop x).symm }

/-- The parameter lift on the framed sheaf complex is a cochain map over ℚ. -/
def stratumParameterMap : restricted B E ⟶ restricted B E :=
  HomologicalComplex.Hom.mk (sectionOperation B E) fun q j h => by
    change q+1 = j at h
    subst j
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact ModuleCat.hom_ext <| LinearMap.ext fun x => stratumSectionConnection_d B E q U.unop x

theorem stratumParameterMap_apply (q : ℕ) (U : Opens (T B E))
    (x : ((F B E).X q).obj.obj (op U)) :
    ((stratumParameterMap B E).f q).hom.app (op U) x = (stratumSectionConnection B E q U).deriv x := rfl

/-- The sheafification comparison with the framed complex after restricting scalars. -/
def faceRelativeIso : rel B E ≅ restricted B E :=
  relativeOverBaseIso (k := ℚ) (V B E) ≪≫
    ((R B E).mapHomologicalComplex (.up ℕ)).mapIso (faceSheafComplexIso B E)

private theorem toSheafify_relative (q : ℕ) :
    toSheafify (J B E) (relP B E q) ≫
      ((relativeOverBaseIso (k := ℚ) (V B E)).hom.f q).hom =
    Functor.whiskerRight (toSheafify (J B E) (formPresheaf (V B E) q)) res :=
  sheafComposeNatTrans_fac (J B E) res (sheafificationAdjunction (J B E) (ModuleCat K))
    (sheafificationAdjunction (J B E) (ModuleCat ℚ)) (formPresheaf (V B E) q)

private abbrev basic : A B E → Opens (T B E) := PrimeSpectrum.basicOpen

theorem toSheafify_faceRelativeIso (q : ℕ) (b : A B E) :
    (toSheafify (J B E) (relP B E q)).app (op (basic B E b)) ≫
      ((faceRelativeIso B E).hom.f q).hom.app (op (basic B E b)) =
    res.map ((basicKaehlerForms B E b q).toModuleIso.hom) := by
  let U := op (basic B E b)
  have h := congrArg (fun m => m.app U) (toSheafify_relative B E q)
  change (toSheafify (J B E) (relP B E q)).app U ≫
      (((relativeOverBaseIso (k := ℚ) (V B E)).hom.f q).hom.app U ≫
        res.map ((faceTermIso B E q).hom.hom.app U)) = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ res.map ((faceTermIso B E q).hom.hom.app U)) h).trans ?_
  change res.map _ ≫ res.map _ = _
  rw [← res.map_comp]
  exact congrArg res.map (BasisSheafification.liftBasis_at (basic B E) PrimeSpectrum.isBasis_basic_opens
    _ _ (faceBasisIso B E q) b)

/-- The parameter cochain map on the unframed relative complex. -/
def faceParameterMap : rel B E ⟶ rel B E :=
  (faceRelativeIso B E).hom ≫ stratumParameterMap B E ≫ (faceRelativeIso B E).inv

private abbrev S (b : A B E) := Sections (basic B E b)
private abbrev P (b : A B E) := sectionDerivation (faceDerivative B E) (basic B E b)

theorem faceParameterMap_basic (b : A B E) (q : ℕ) (x : ⋀[S B E b]^q Ω[S B E b⁄K]) :
    let η := (toSheafify (J B E) (relP B E q)).app (op (basic B E b))
    ((faceParameterMap B E).f q).hom.app (op (basic B E b)) (η x) =
      η (parameterAction (P B E b) (basicCotangentBasis B E b) x) := by
  let U := op (basic B E b)
  let e := faceRelativeIso B E
  let η := (toSheafify (J B E) (relP B E q)).app U
  have he (y : ⋀[S B E b]^q Ω[S B E b⁄K]) :
      (e.hom.f q).hom.app U (η y) = basicKaehlerForms B E b q y :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toSheafify_faceRelativeIso B E q b)) y
  have h : (faceParameterMap B E).f q ≫ e.hom.f q = e.hom.f q ≫ (stratumParameterMap B E).f q :=
    congrArg (fun k => HomologicalComplex.Hom.f k q)
      (show faceParameterMap B E ≫ e.hom = e.hom ≫ stratumParameterMap B E by
        rw [faceParameterMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  apply (ModuleCat.mono_iff_injective ((e.hom.f q).hom.app U)).mp (by infer_instance)
  change (((faceParameterMap B E).f q ≫ e.hom.f q).hom.app U) (η x) = _
  rw [h, he]
  change ((stratumParameterMap B E).f q).hom.app U ((e.hom.f q).hom.app U (η x)) = _
  rw [he]
  exact (basicKaehlerForms_parameter B E b q x).symm

end
end BinomialPowerSums.FaceStratumDeRham
