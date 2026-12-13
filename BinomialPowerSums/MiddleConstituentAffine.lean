import BinomialPowerSums.MiddleConstituentEvaluation
import BinomialPowerSums.AffineExteriorSheaf

/-! # Degree zero on a smooth affine scheme

The graded Katz–Oda splitting computes the derivative of a closed
global function. The absolute differential of that function is the
derivative times the differential of the parameter. This calculation
takes place on the actual degree-zero sheaf hypercohomology.
-/

namespace BinomialPowerSums.AffineZeroEvaluation
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra VectorSheafScalars PeriodSubquotient DivisorialLog Opposite
open TopologicalSpace AffineRegular KaehlerDifferential
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable (L : Type) [CommRing L] [Algebra K L]

private instance algRat : Algebra ℚ L := ((algebraMap K L).comp (algebraMap ℚ K)).toAlgebra
private abbrev T := PrimeSpectrum.Top L
private abbrev V := affineAlgebras K L
private abbrev rel := relativeOverBase (k := ℚ) (V L)
private abbrev absV := V L ⋙ lowerAlgebras ℚ K
private abbrev abs := fromAlgebraPresheaf (absV L)
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev relP (q : ℕ) := formPresheaf (V L) q ⋙ res
private abbrev absP (q : ℕ) := formPresheaf (absV L) q
private abbrev relD := Functor.whiskerRight (presheafDifferential (V L) 0) res
private abbrev dzP := Functor.whiskerLeft (V L) (wedgeDzNat 0)
private abbrev J := Opens.grothendieckTopology (T L)
private abbrev Sh := presheafToSheaf (J L) (ModuleCat.{0} ℚ)
private abbrev S := Sections (⊤ : Opens (T L))
private instance : Algebra ℚ (S L) := ((algebraMap K (S L)).comp (algebraMap ℚ K)).toAlgebra
private instance : IsScalarTower K L (S L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
private abbrev η (P : (T L).Presheaf (ModuleCat.{0} ℚ)) := (toSheafify (J L) P).app (op ⊤)
private abbrev unitRel := exactWedge K (0 : Fin 0 → S L)
private abbrev raw (a : L) := algebraMap L (S L) a • unitRel L
private abbrev sectionOf (a : L) : (globalComplex (rel L)).X 0 := η L (relP L 0) (raw L a)

omit [Algebra K L] in
private theorem eta_map {P Q : (T L).Presheaf (ModuleCat.{0} ℚ)} (f : P ⟶ Q)
    (x : P.obj (op ⊤)) :
    ((Sh L).map f).hom.app (op ⊤) (η L P x) = η L Q (f.app (op ⊤) x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun m => m.app (op ⊤)) (toSheafify_naturality (J L) f).symm)) x

private theorem sectionOf_add (a b : L) :
    sectionOf L (a+b) = sectionOf L a + sectionOf L b := by
  simp only [sectionOf, raw, map_add, add_smul]

private theorem sectionOf_smul (k : K) (a : L) :
    sectionOf L (k • a) =
      ((scalarRelative (V L) k).f 0).hom.app (op ⊤) (sectionOf L a) := by
  refine Eq.trans ?_ (eta_map L (scalarRelativeP (V L) k 0) (raw L a)).symm
  apply congrArg (η L (relP L 0))
  change raw L (k • a) = k • raw L a
  rw [raw, raw, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    mul_smul, IsScalarTower.algebraMap_smul]

variable (P : Derivation ℤ L L)
  (hP : ∀ r : K, P (algebraMap K L r) = algebraMap K L (rationalParameter.deriv r))

private abbrev pt := sectionDerivation P (⊤ : Opens (T L))


private abbrev rawAbs (a : L) := algebraMap L (S L) a • exactWedge ℚ (0 : Fin 0 → S L)

private theorem rawAbs_bijective : Function.Bijective (rawAbs L) := by
  let e := exteriorPower.zeroEquiv (S L) Ω[S L⁄ℚ]
  have he (a : L) : e (rawAbs L a) = algebraMap L (S L) a := by
    rw [rawAbs, map_smul, exactWedge, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  have h : Function.Bijective (algebraMap L (S L)) := StructureSheaf.algebraMap_obj_top_bijective
  constructor
  · exact fun _ _ hab => h.1 ((he _).symm.trans ((congrArg e hab).trans (he _)))
  · intro y
    obtain ⟨a,ha⟩ := h.2 (e y)
    exact ⟨a,e.injective ((he a).trans ha)⟩

private theorem abs_iso (q : ℕ) : IsIso (η L (absP L q)) := by
  have h : IsIso ((toSheafify (J L) (formPresheaf (affineAlgebras ℚ L) q)).app
      (op (PrimeSpectrum.basicOpen (1 : L)))) := isIso_toSheafify_exterior_basic («K» := ℚ) (1 : L) q
  rw [PrimeSpectrum.basicOpen_one] at h
  exact h

include hP in
private theorem lift_section (a : L) :
    ((sectionLift P hP 0).hom.app (op ⊤)) (sectionOf L a) = η L (absP L 0) (rawAbs L a) := by
  refine (eta_map L (sectionLiftP P hP 0) (raw L a)).trans ?_
  apply congrArg (η L (absP L 0))
  change spatialSection (pt L P) (sectionParameter_rule P hP ⊤) 0 (raw L a) = rawAbs L a
  rw [raw, map_smul, rawAbs]
  apply congrArg (algebraMap L (S L) a • ·)
  rw [spatialSection, unitRel, exactWedge, exactWedge, exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti (S L) 0) (funext fun i => Fin.elim0 i)

include hP in
private theorem sectionOf_bijective : Function.Bijective (sectionOf L) := by
  let F := (sectionLift P hP 0).hom.app (op ⊤)
  have hF : Function.Injective F := by
    let G := ((baseProjectionSheafComplex (k := ℚ) (V L)).f 0).hom.app (op ⊤)
    have h : F ≫ G = 𝟙 _ := congrArg (fun m => m.hom.app (op ⊤)) (sectionLift_proj P hP 0)
    exact Function.LeftInverse.injective (g := G)
      (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x)
  have hη : Function.Bijective (η L (absP L 0)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp (abs_iso L 0)
  have he : F ∘ sectionOf L = η L (absP L 0) ∘ rawAbs L := funext (lift_section L P hP)
  have hb : Function.Bijective (F ∘ sectionOf L) := by rw [he]; exact hη.comp (rawAbs_bijective L)
  refine ⟨fun a b h => hb.1 (congrArg F h), ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hb.2 (F y)
  exact ⟨x,hF hx⟩

private abbrev H := DivisorialLog.hypercohomology (fromAlgebraPresheaf (V L)) 0
private abbrev cmp := relativeHyperIso (V L) 0
private abbrev rep (x : H L) := valueZero (rel L) ((cmp L).hom x)

private theorem rep_injective : Function.Injective (rep L) :=
  (valueZero_injective (rel L)).comp ((ModuleCat.mono_iff_injective (cmp L).hom).mp inferInstance)

private theorem rep_closed (x : H L) : (globalComplex (rel L)).d 0 1 (rep L x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((globalComplex (rel L)).iCycles_d 0 1))
    ((cycleClassZeroIso (rel L)).inv ((cmp L).hom x))

private def ev : H L →ₗ[K] L where
  toFun x := (Equiv.ofBijective _ (sectionOf_bijective L P hP)).symm (rep L x)
  map_add' x y := by
    let e := Equiv.ofBijective _ (sectionOf_bijective L P hP)
    apply e.injective
    change e (e.symm (rep L (x+y))) = sectionOf L (e.symm (rep L x) + e.symm (rep L y))
    rw [e.apply_symm_apply, sectionOf_add]
    change rep L (x+y) = e (e.symm (rep L x)) + e (e.symm (rep L y))
    simp only [e.apply_symm_apply, rep, map_add]
  map_smul' k x := by
    let e := Equiv.ofBijective _ (sectionOf_bijective L P hP)
    apply e.injective
    change e (e.symm (rep L (k • x))) = sectionOf L (k • e.symm (rep L x))
    have hs : (cmp L).hom (k • x) =
        (hyperFunctor ℚ (T L) 0).map (scalarRelative (V L) k) ((cmp L).hom x) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (relativeHyperIso_scalar (V L) 0 k)) x
    rw [e.apply_symm_apply, sectionOf_smul, show sectionOf L (e.symm (rep L x)) = rep L x
      from e.apply_symm_apply _, rep, hs]
    exact valueZero_natural (rel L) (scalarRelative (V L) k) ((cmp L).hom x)

private theorem rep_ev (x : H L) : sectionOf L (ev L P hP x) = rep L x :=
  (Equiv.ofBijective _ (sectionOf_bijective L P hP)).apply_symm_apply _

private theorem ev_injective : Function.Injective (ev L P hP) := by
  intro x y h
  apply rep_injective L
  rw [← rep_ev L P hP, ← rep_ev L P hP, h]

variable (h : (katzOdaSequence (V L)).ShortExact)

private theorem ev_boundary (x : H L) :
    deRhamDifferential (A := ℚ) 0 (rawAbs L (ev L P hP x)) =
    canonicalWedgeDz 0 (raw L (ev L P hP ((katzOdaConnectionOfExact h 0).deriv x))) := by
  obtain ⟨w, hw⟩ := HypercohomologyExact.exists_splitting_defect h
    (sectionLift P hP) (sectionLift_proj P hP)
  have hb : katzOdaBoundaryOfExact h 0 = (hyperFunctor ℚ (T L) 0).map w :=
    HypercohomologyExact.boundary_of_splitting h (sectionLift P hP)
      (sectionLift_proj P hP) w hw _ 0
  have he : rep L ((katzOdaConnectionOfExact h 0).deriv x) =
      (w.f 0).hom.app (op ⊤) (rep L x) := by
    change rep L ((cmp L).inv (katzOdaBoundaryOfExact h 0 ((cmp L).hom x))) = _
    rw [rep, Iso.inv_hom_id_apply, hb]
    exact valueZero_natural (rel L) w ((cmp L).hom x)
  have hc := congrArg (fun m => m.hom.app (op ⊤) (rep L x)) (hw 0)
  change ((abs L).d 0 1).hom.app (op ⊤)
      ((sectionLift P hP 0).hom.app (op ⊤) (rep L x)) =
    (sectionLift P hP 1).hom.app (op ⊤) ((globalComplex (rel L)).d 0 1 (rep L x)) +
    ((dzInclusion (V L)).f 1).hom.app (op ⊤) ((w.f 0).hom.app (op ⊤) (rep L x)) at hc
  rw [rep_closed, map_zero, zero_add, ← he, ← rep_ev L P hP,
    ← rep_ev L P hP, lift_section L P hP] at hc
  erw [fromAlgebraPresheaf_d (absV L) 0] at hc
  change ((Sh L).map (presheafDifferential (absV L) 0)).hom.app (op ⊤)
        (η L (absP L 0) (rawAbs L (ev L P hP x))) =
    ((Sh L).map (dzP L)).hom.app (op ⊤)
      (η L (relP L 0) (raw L (ev L P hP ((katzOdaConnectionOfExact h 0).deriv x)))) at hc
  erw [eta_map L (presheafDifferential (absV L) 0), eta_map L (dzP L)] at hc
  exact ((ConcreteCategory.isIso_iff_bijective _).mp (abs_iso L 1)).1 hc

private theorem ev_differential (x : H L) :
    D ℚ (S L) (algebraMap L (S L) (ev L P hP x)) =
      algebraMap L (S L) (ev L P hP ((katzOdaConnectionOfExact h 0).deriv x)) • dz (S L) := by
  have hc := ev_boundary L P hP h x
  rw [rawAbs, d_exactWedge, raw, map_smul, unitRel, canonicalWedgeDz_exactWedge] at hc
  have he (b : S L) : exactWedge ℚ (Fin.cons b (0 : Fin 0 → S L)) =
      exteriorPower.ιMulti (S L) 1 (Matrix.vecCons (D ℚ (S L) b) (D ℚ (S L) ∘ 0)) :=
    congrArg (exteriorPower.ιMulti (S L) 1) (Fin.comp_cons _ _ _)
  rw [he, he] at hc
  have hd := congrArg (exteriorPower.oneEquiv (S L) Ω[S L⁄ℚ]) hc
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti] at hd
  exact hd

private theorem integer_differential {A : Type} [CommRing A] [Algebra ℚ A] {a b z : A}
    (hd : D ℚ A a = b • D ℚ A z) : D ℤ A a = b • D ℤ A z := by
  let d : Derivation ℚ A Ω[A⁄ℤ] := {
    toLinearMap := {
      toFun := D ℤ A
      map_add' := map_add (D ℤ A)
      map_smul' := map_rat_smul (D ℤ A).toLinearMap.toAddMonoidHom }
    map_one_eq_zero' := (D ℤ A).map_one_eq_zero
    leibniz' := (D ℤ A).leibniz }
  have he := congrArg d.liftKaehlerDifferential hd
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at he
  exact he

private abbrev π := Spec.map (CommRingCat.ofHom (algebraMap K L))
variable [Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L)))]

private def structureEquiv : DivisorialLog.hypercohomology (sheafDeRhamComplex (π L)) 0 ≃ₗ[K] H L :=
  ((hyperFunctor K (T L) 0).mapIso
    (algebraPresheafComplexIso (affineAlgebrasIso K L))).toLinearEquiv

/-- A single affine coordinate algebra suffices for all classes at once.
The evaluation map is injective and computes the connection on functions. -/
theorem exists_evaluation [IsReduced L] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A) (_ : IsReduced A)
      (p : DivisorialLog.hypercohomology (sheafDeRhamComplex
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))) 0 →ₗ[K] A),
      (∀ y, D ℤ A (p y) = p ((gaussManinConnection
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) 0).deriv y) •
          D ℤ A (algebraMap K A RatFunc.X)) ∧ Function.Injective p := by
  have hsm : Algebra.Smooth K L := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (π L) from inferInstance))
  obtain ⟨P,hP⟩ := SmoothParameterLift.exists_derivation K L
  let i := affineAlgebrasIso K L
  have hv := ShortComplex.shortExact_of_iso (katzOdaSequenceIso i)
    (katzOdaSequence_shortExact (π L))
  have hs : (gaussManinConnection (π L) 0).Horizontal (katzOdaConnectionOfExact hv 0)
      (structureEquiv L).toLinearMap :=
    katzOdaConnectionOfExact_iso i (katzOdaSequence_shortExact (π L)) hv 0
  let α := IsScalarTower.toAlgHom K L (S L)
  have hα : Function.Bijective α := StructureSheaf.algebraMap_obj_top_bijective
  let e := AlgEquiv.ofBijective α hα
  have : Algebra.FiniteType K (S L) := Algebra.FiniteType.of_surjective α hα.2
  have : IsReduced (S L) := isReduced_of_injective e.symm.toRingHom e.symm.injective
  let p := α.toLinearMap.comp ((ev L P hP).comp (structureEquiv L).toLinearMap)
  refine ⟨S L,inferInstance,inferInstance,inferInstance,inferInstance,p,?_,?_⟩
  · intro y
    apply integer_differential
    change D ℚ (S L) (algebraMap L (S L) (ev L P hP (structureEquiv L y))) =
      algebraMap L (S L) (ev L P hP ((structureEquiv L).toLinearMap
        ((gaussManinConnection (π L) 0).deriv y))) • dz (S L)
    refine (ev_differential L P hP hv (structureEquiv L y)).trans ?_
    exact congrArg (fun t => algebraMap L (S L) (ev L P hP t) • dz (S L)) (hs y).symm
  · exact hα.1.comp ((ev_injective L P hP).comp (structureEquiv L).injective)

/-- The affine chart condition for the actual Gauss–Manin connection
on a smooth reduced affine scheme over the parameter field. -/
theorem detected [IsReduced L] :
    (gaussManinConnection (Spec.map (CommRingCat.ofHom (algebraMap K L))) 0).DetectedOnAffineCharts := by
  obtain ⟨A,_,_,_,_,p,hp,hi⟩ := exists_evaluation L
  intro x hx
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,p,hp,
    (map_ne_zero_iff _ hi).mpr hx⟩

end
end BinomialPowerSums.AffineZeroEvaluation
