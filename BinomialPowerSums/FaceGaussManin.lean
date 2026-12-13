import BinomialPowerSums.FaceKatzOdaBoundary
import BinomialPowerSums.FaceKatzOdaDirect
import BinomialPowerSums.FaceKatzOdaCycles
import BinomialPowerSums.KatzOdaPresheafIso
import BinomialPowerSums.DivisorialOpenImage

/-! # Agreement of the Gauss–Manin and face connections

The canonical isomorphism between the sheafified de Rham complex of a
smooth affine face and its framed complex identifies the connection
defined by the Katz–Oda sequence with the one defined by coefficient
differentiation on global cycles. -/

namespace BinomialPowerSums.FaceStratumDeRham
open CategoryTheory AlgebraicGeometry RelativeTopDeRham UniversalExterior
open ParameterCotangent VectorSheafScalars RelativePeriodAlgebra DivisorialLog
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
attribute [local instance] smooth_faceStructure

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

private abbrev A := FaceRing B E
private abbrev T := PrimeSpectrum.Top (A B E)
private abbrev V := affineAlgebras K (A B E)
private abbrev G := fromAlgebraPresheaf (V B E)
private abbrev F := stratumSheafComplex B E
private abbrev R := restrictVectorSheaves ℚ K (T B E)
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev p := Spec.map (CommRingCat.ofHom (algebraMap K (A B E)))
private abbrev e (q : ℤ) := (hyperFunctor K (T B E) q).mapIso (faceSheafComplexIso B E)
private abbrev e' (q : ℤ) := (hyperFunctor ℚ (T B E) q).mapIso (faceRelativeIso B E)
private abbrev cmp (q : ℤ) := relativeHyperIso (V B E) q
private abbrev cmp' (q : ℤ) := restrictHyperIso ℚ K (T B E) q (F B E)

private theorem faceRelativeIso_hyper (q : ℤ) :
    res.map (e B E q).hom ≫ (cmp' B E q).hom = (cmp B E q).hom ≫ (e' B E q).hom := by
  let m := ((R B E).mapHomologicalComplex (.up ℕ)).map (faceSheafComplexIso B E).hom
  let H := hyperFunctor ℚ (T B E) q
  let a := relativeOverBaseIso (k := ℚ) (V B E)
  have hn : res.map (e B E q).hom ≫ (cmp' B E q).hom =
      (restrictHyperIso ℚ K (T B E) q (G B E)).hom ≫ H.map m :=
    (hypercohomologyRestriction ℚ K (T B E) q).hom.naturality (faceSheafComplexIso B E).hom
  rw [hn]
  change _ = ((restrictHyperIso ℚ K (T B E) q (G B E)).hom ≫ H.map a.inv) ≫ H.map (a.hom ≫ m)
  rw [Category.assoc, ← H.map_comp, Iso.inv_hom_id_assoc]

/-- The original connection on the face agrees with the connecting
operation computed using the regular functions of its affine algebra. -/
theorem faceSheafComplexIso_horizontal (h : (katzOdaSequence (V B E)).ShortExact) (q : ℕ) :
    (katzOdaConnectionOfExact h q).Horizontal (stratumHyperConnection B E q) (e B E q).hom.hom := by
  let H := hyperFunctor ℚ (T B E) q
  have hφ : katzOdaBoundaryOfExact h q ≫ (e' B E q).hom =
      (e' B E q).hom ≫ H.map (stratumParameterMap B E) := by
    rw [faceKatzOdaBoundary_eq_map]
    change H.map (faceParameterMap B E) ≫ H.map (faceRelativeIso B E).hom =
      H.map (faceRelativeIso B E).hom ≫ H.map (stratumParameterMap B E)
    rw [← H.map_comp, ← H.map_comp, faceParameterMap, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hc : ((cmp B E q).hom ≫ katzOdaBoundaryOfExact h q ≫ (cmp B E q).inv) ≫
      res.map (e B E q).hom ≫ (cmp' B E q).hom =
      res.map (e B E q).hom ≫ (cmp' B E q).hom ≫ H.map (stratumParameterMap B E) := by
    rw [faceRelativeIso_hyper, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hφ,
      ← Category.assoc (res.map _), faceRelativeIso_hyper, Category.assoc]
  intro x
  apply (ModuleCat.mono_iff_injective (cmp' B E q).hom).mp inferInstance
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x).trans
    (stratumParameterMap_on_cohomology B E q ((e B E q).hom x))

/-- The canonical comparison from relative de Rham hypercohomology of
the smooth structure morphism to the framed hypercohomology is horizontal
in every nonnegative degree. -/
theorem faceStructureHyperIso_horizontal (q : ℕ) :
    (gaussManinConnection (p B E) q).Horizontal (stratumHyperConnection B E q)
      (faceStructureHyperIso B E q).hom.hom := by
  let a := affineAlgebrasIso K (A B E)
  let h := katzOdaSequence_shortExact (p B E)
  let h' := ShortComplex.shortExact_of_iso (katzOdaSequenceIso a) h
  let H := hyperFunctor K (T B E) q
  have ha := katzOdaConnectionOfExact_iso a h h' q
  have he := faceSheafComplexIso_horizontal B E h' q
  change (gaussManinConnection (p B E) q).Horizontal (stratumHyperConnection B E q)
    (H.map ((algebraPresheafComplexIso a).hom ≫ (faceSheafComplexIso B E).hom)).hom
  rw [H.map_comp]
  intro x
  exact (congrArg (e B E q).hom (ha x)).trans (he (H.map (algebraPresheafComplexIso a).hom x))

private theorem structure_eq_horizontal
    (π : Spec (.of (A B E)) ⟶ Spec (.of K)) [Smooth π] (hπ : π = p B E) (q : ℕ) :
    (gaussManinConnection π q).Horizontal (stratumHyperConnection B E q)
      ((hyperFunctor K (T B E) q).map
        (eqToHom (congrArg sheafDeRhamComplex hπ) ≫ (faceStructureComplexIso B E).hom)).hom := by
  subst π
  rw [eqToHom_refl, Category.id_comp]
  exact faceStructureHyperIso_horizontal B E q

/-- The same horizontality when the structure morphism is presented as
a composite through a compactification. -/
theorem openFaceComplexIso_horizontal {X : Scheme} (π : X ⟶ Spec (.of K))
    (j : Spec (.of (A B E)) ⟶ X) [IsOpenImmersion j] [Smooth (j ≫ π)]
    (h : j ≫ π = p B E) (q : ℕ) :
    (gaussManinConnection (j ≫ π) q).Horizontal (stratumHyperConnection B E q)
      (hypercohomologyIso (openFaceComplexIso π B E j h).hom q).hom.hom :=
  structure_eq_horizontal B E (j ≫ π) h q

end
end BinomialPowerSums.FaceStratumDeRham
