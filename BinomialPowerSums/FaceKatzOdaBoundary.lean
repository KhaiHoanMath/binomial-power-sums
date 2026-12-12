import BinomialPowerSums.HypercohomologySplitting
import BinomialPowerSums.KatzOdaBoundary
import BinomialPowerSums.KatzOdaAffineSplitting
import BinomialPowerSums.FaceKatzOdaAction

/-! # Identification of the Katz–Oda boundary on an affine face

We compute the boundary on derived global sections using the graded
spatial splitting of the absolute projection. Its defect is verified on
distinguished opens, where there is a commuting frame of one-forms.
-/

namespace BinomialPowerSums.FaceStratumDeRham
open CategoryTheory CategoryTheory.Preadditive Opposite AlgebraicGeometry TopologicalSpace
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra RelativeTopDeRham
open AffineRegular ParameterCotangent
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

section Basis
variable {X : TopCat.{0}} {ι : Type} (U : ι → Opens X) (hU : Opens.IsBasis (Set.range U))
  {P Q P' Q' : X.Presheaf (ModuleCat.{0} ℚ)}
local notation "J" => Opens.grothendieckTopology X
private abbrev sheafifyOn (X : TopCat.{0}) :=
  presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)

private theorem unit_naturality (f : P ⟶ Q) (V : (Opens X)ᵒᵖ) :
    (toSheafify J P).app V ≫ ((sheafifyOn X).map f).hom.app V =
      f.app V ≫ (toSheafify J Q).app V :=
  (congrArg (fun m => m.app V) (toSheafify_naturality J f)).symm

include hU in
private theorem defect_of_basis (s : P ⟶ Q) (d : Q ⟶ Q') (δ : P ⟶ P') (s' : P' ⟶ Q')
    (i : P ⟶ Q') (w : (sheafifyOn X).obj P ⟶ (sheafifyOn X).obj P)
    (a : ∀ b, P.obj (op (U b)) → P.obj (op (U b)))
    (hw : ∀ b x, w.hom.app (op (U b)) ((toSheafify J P).app (op (U b)) x) =
        (toSheafify J P).app (op (U b)) (a b x))
    (hd : ∀ b x, d.app (op (U b)) (s.app (op (U b)) x) =
      s'.app (op (U b)) (δ.app (op (U b)) x) + i.app (op (U b)) (a b x)) :
    (sheafifyOn X).map s ≫ (sheafifyOn X).map d = (sheafifyOn X).map δ ≫ (sheafifyOn X).map s' + w ≫ (sheafifyOn X).map i := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ ((sheafifyOn X).obj Q').property
  apply TopCat.Sheaf.hom_ext P ((sheafifyOn X).obj Q') hU
  intro b
  let V := op (U b)
  change (toSheafify J P).app V ≫ ((sheafifyOn X).map (s ≫ d)).hom.app V =
    (toSheafify J P).app V ≫ (((sheafifyOn X).map (δ ≫ s')).hom.app V + w.hom.app V ≫ ((sheafifyOn X).map i).hom.app V)
  rw [comp_add, unit_naturality, unit_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (toSheafify J Q').app V (d.app V (s.app V x)) =
    (toSheafify J Q').app V (s'.app V (δ.app V x)) +
    ((sheafifyOn X).map i).hom.app V (w.hom.app V ((toSheafify J P).app V x))
  rw [hd b x, map_add, hw b x]
  exact congrArg (_ + ·) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (unit_naturality i V).symm) (a b x))

end Basis

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
private abbrev A := FaceRing B E
private abbrev T := PrimeSpectrum.Top (A B E)
private abbrev V := affineAlgebras K (A B E)
private abbrev basic : A B E → Opens (T B E) := PrimeSpectrum.basicOpen
private abbrev S (b : A B E) := Sections (basic B E b)
private abbrev P (b : A B E) := sectionDerivation (faceDerivative B E) (basic B E b)
private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev relD (q : ℕ) := Functor.whiskerRight (presheafDifferential (V B E) q) res
private abbrev rel := relativeOverBase (k := ℚ) (V B E)
private abbrev absV := V B E ⋙ lowerAlgebras ℚ K
private abbrev abs := fromAlgebraPresheaf (absV B E)
private abbrev s := sectionLift (faceDerivative B E) (faceDerivative_base B E)
private abbrev sP := sectionLiftP (faceDerivative B E) (faceDerivative_base B E)
private abbrev dzP (q : ℕ) := Functor.whiskerLeft (V B E) (wedgeDzNat q)
private instance (b : A B E) : Algebra ℚ (S B E b) :=
  ((algebraMap K (S B E b)).comp (algebraMap ℚ K)).toAlgebra

theorem faceSectionLift_defect (q : ℕ) :
    s B E q ≫ (abs B E).d q (q+1) =
      (rel B E).d q (q+1) ≫ s B E (q+1) +
        (faceParameterMap B E).f q ≫ (dzInclusion (V B E)).f (q+1) := by
  rw [fromAlgebraPresheaf_d, show (rel B E).d q (q+1) =
    (presheafToSheaf (Opens.grothendieckTopology (T B E)) _).map (relD B E q)
    by apply CochainComplex.of_d]
  exact defect_of_basis (basic B E) PrimeSpectrum.isBasis_basic_opens
    (sP B E q) (presheafDifferential (absV B E) q) (relD B E q)
    (sP B E (q+1)) (dzP B E q) ((faceParameterMap B E).f q)
    (fun b => parameterAction (P B E b) (basicCotangentBasis B E b))
    (fun b => faceParameterMap_basic B E b q)
    (fun b x => spatialSection_defect (P B E b)
      (sectionParameter_rule _ (faceDerivative_base B E) _)
      (basicCotangentBasis B E b) (basicParameter_commutes B E b) (basicFrame_commutes B E b) x)

/-- The actual connecting operation equals the morphism induced by the
parameter action, with no restriction on the cohomological degree. -/
theorem faceKatzOdaBoundary_eq_map (h : (katzOdaSequence (V B E)).ShortExact) (q : ℤ) :
    katzOdaBoundaryOfExact h q =
      (HypercohomologyExact.derivedGroup (DerivedOpenDirectImage.sections ℚ (T B E)) q).map
        (faceParameterMap B E) :=
  HypercohomologyExact.boundary_of_splitting h (s B E)
    (sectionLift_proj _ (faceDerivative_base B E)) (faceParameterMap B E)
    (faceSectionLift_defect B E) _ q

end
end BinomialPowerSums.FaceStratumDeRham
