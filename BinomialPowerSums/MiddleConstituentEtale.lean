import BinomialPowerSums.MiddleConstituent
import BinomialPowerSums.PointGaussManin
import BinomialPowerSums.KatzOdaAffineSplitting
import BinomialPowerSums.HypercohomologySplitting

/-! # Degree zero of a finite étale field and the exponent-two seed

On a one-point affine scheme, sheafification does not change global
sections. The degree-zero part of the defect of a graded Katz–Oda
splitting is the lifted parameter derivative. Factoring the defect
through the kernel constructs the cochain endomorphism computing the
boundary and hence gives an actual horizontal comparison on degree-zero
hypercohomology.
-/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open UniversalExterior HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]
  {A B : CochainComplex C ℕ} {f : degreeDelay A ⟶ B} {g : B ⟶ A} {hfg : f ≫ g = 0}

/-- The defect of a degreewise splitting factors through a unique map
in each degree. The sign in the delayed differential makes the resulting
family a cochain endomorphism. -/
theorem exists_splitting_defect (hS : (ShortComplex.mk f g hfg).ShortExact)
    (s : ∀ n, A.X n ⟶ B.X n) (hs : ∀ n, s n ≫ g.f n = 𝟙 (A.X n)) :
    ∃ w : A ⟶ A, ∀ n, s n ≫ B.d n (n+1) =
      A.d n (n+1) ≫ s (n+1) + w.f n ≫ f.f (n+1) := by
  have hf (n : ℕ) : Mono (f.f n) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hS n).mono_f
  have lift (n : ℕ) : ∃ w : A.X n ⟶ A.X n, w ≫ f.f (n+1) =
      s n ≫ B.d n (n+1) - A.d n (n+1) ≫ s (n+1) := by
    have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hS (n+1)
    have := h.mono_f
    apply h.exact.lift'
    change (_ - _) ≫ g.f (n+1) = 0
    rw [sub_comp, Category.assoc, Category.assoc, hs, Category.comp_id, ← g.comm,
      ← Category.assoc, hs, Category.id_comp, sub_self]
  choose w hw using lift
  have hc (n : ℕ) : w n ≫ A.d n (n+1) = A.d n (n+1) ≫ w (n+1) := by
    have hd : A.d n (n+1) ≫ f.f (n+2) = -(f.f (n+1) ≫ B.d (n+1) (n+2)) := by
      rw [f.comm]
      erw [degreeDelay_succ_d, neg_comp, neg_neg]
    have := hf (n+2)
    apply (cancel_mono (f.f (n+2))).mp
    rw [Category.assoc, hd, comp_neg, ← Category.assoc, hw, sub_comp, Category.assoc,
      d_comp_d, comp_zero, zero_sub, neg_neg, Category.assoc, Category.assoc, hw, comp_sub,
      ← Category.assoc (A.d _ _) (A.d _ _), d_comp_d, zero_comp, sub_zero]
  exact ⟨CochainComplex.ofHom w hc, fun n => by
    change _ = _ + w n ≫ f.f (n+1)
    rw [hw, add_sub_cancel]⟩

end
end BinomialPowerSums.HypercohomologyExact

namespace BinomialPowerSums.EtaleFieldGaussManin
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

variable (L : Type) [Field L] [Algebra K L]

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

private theorem raw_bijective : Function.Bijective (raw L) := by
  let e := exteriorPower.zeroEquiv (S L) Ω[S L⁄K]
  have he (a : L) : e (raw L a) = algebraMap L (S L) a := by
    rw [raw, map_smul, unitRel, exactWedge, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, mul_one]
  have h : Function.Bijective (algebraMap L (S L)) := StructureSheaf.algebraMap_obj_top_bijective
  constructor
  · exact fun _ _ hab => h.1 ((he _).symm.trans ((congrArg e hab).trans (he _)))
  · intro y
    obtain ⟨a,ha⟩ := h.2 (e y)
    exact ⟨a,e.injective ((he a).trans ha)⟩

private theorem sectionOf_bijective : Function.Bijective (sectionOf L) := by
  let : Unique (T L) := inferInstanceAs (Unique (PrimeSpectrum L))
  exact (PointGaussManin.toSheafify_top_bijective (relP L 0)).comp (raw_bijective L)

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

variable [Algebra.FormallyUnramified K L]

private theorem relative_d_zero (a : L) : D K (S L) (algebraMap L (S L) a) = 0 := by
  rw [← map_D K K L (S L), show D K L a = 0 from Subsingleton.elim _ _, map_zero]

private theorem sectionOf_closed (a : L) :
    (globalComplex (rel L)).d 0 1 (sectionOf L a) = 0 := by
  have hd : (relD L).app (op ⊤) (raw L a) = 0 := by
    change deRhamDifferential (A := K) 0 (raw L a) = 0
    rw [raw, unitRel, d_exactWedge]
    apply (exteriorPower.ιMulti (S L) 1).map_coord_zero 0
    exact relative_d_zero L a
  change ((rel L).d 0 1).hom.app (op ⊤) (η L (relP L 0) (raw L a)) = 0
  have hq (q : ℕ) : (rel L).d q (q+1) =
      (Sh L).map (Functor.whiskerRight (presheafDifferential (V L) q) res) :=
    by apply CochainComplex.of_d
  erw [hq 0, eta_map L (relD L), hd, map_zero]

variable (P : Derivation ℤ L L)
  (hP : ∀ r : K, P (algebraMap K L r) = algebraMap K L (rationalParameter.deriv r))

private abbrev pt := sectionDerivation P (⊤ : Opens (T L))

include hP in
private theorem absolute_d (a : L) :
    deRhamDifferential (A := ℚ) 0
      (spatialSection (pt L P) (sectionParameter_rule P hP ⊤) 0 (raw L a)) =
    canonicalWedgeDz 0 (raw L (P a)) := by
  have ha : D ℚ (S L) (algebraMap L (S L) a) = algebraMap L (S L) (P a) • dz (S L) := by
    have h := liftOne_D (pt L P) (sectionParameter_rule P hP ⊤) (algebraMap L (S L) a)
    rw [relative_d_zero, map_zero, pt, sectionDerivation_algebraMap] at h
    exact sub_eq_zero.mp h.symm
  have hs : spatialSection (pt L P) (sectionParameter_rule P hP ⊤) 0 (unitRel L) =
      exactWedge ℚ (0 : Fin 0 → S L) := by
    rw [spatialSection, unitRel, exactWedge, exactWedge, exteriorPower.map_apply_ιMulti]
    exact congrArg (exteriorPower.ιMulti (S L) 0) (funext fun i => Fin.elim0 i)
  rw [raw, map_smul, hs, d_exactWedge, raw, map_smul, unitRel, canonicalWedgeDz_exactWedge]
  have he (b : S L) : exactWedge ℚ (Fin.cons b (0 : Fin 0 → S L)) =
      exteriorPower.ιMulti (S L) 1 (Matrix.vecCons (D ℚ (S L) b) (D ℚ (S L) ∘ 0)) :=
    congrArg (exteriorPower.ιMulti (S L) 1) (Fin.comp_cons _ _ _)
  rw [he, he, ha, AlternatingMap.map_vecCons_smul]
  rfl

include hP in
private theorem lift_d (a : L) :
    ((abs L).d 0 1).hom.app (op ⊤)
      ((sectionLift P hP 0).hom.app (op ⊤) (sectionOf L a)) =
      ((dzInclusion (V L)).f 1).hom.app (op ⊤) (sectionOf L (P a)) := by
  erw [fromAlgebraPresheaf_d (absV L) 0]
  change ((Sh L).map (presheafDifferential (absV L) 0)).hom.app (op ⊤)
      (((Sh L).map (sectionLiftP P hP 0)).hom.app (op ⊤) (sectionOf L a)) =
    ((Sh L).map (dzP L)).hom.app (op ⊤) (sectionOf L (P a))
  have he : (presheafDifferential (absV L) 0).app (op ⊤)
      ((sectionLiftP P hP 0).app (op ⊤) (raw L a)) =
      (dzP L).app (op ⊤) (raw L (P a)) := absolute_d L P hP a
  erw [sectionOf, eta_map L (sectionLiftP P hP 0), eta_map L (presheafDifferential (absV L) 0),
    he, sectionOf, eta_map L (dzP L)]
  rfl

private abbrev H := DivisorialLog.hypercohomology (fromAlgebraPresheaf (V L)) 0
private abbrev cmp := relativeHyperIso (V L) 0
private abbrev rep (x : H L) := valueZero (rel L) ((cmp L).hom x)
private def toClass (a : L) : H L :=
  (cmp L).inv (exists_valueZero (rel L) (sectionOf L a) (sectionOf_closed L a)).choose

private theorem rep_toClass (a : L) : rep L (toClass L a) = sectionOf L a := by
  rw [rep, toClass, Iso.inv_hom_id_apply]
  exact (exists_valueZero (rel L) (sectionOf L a) (sectionOf_closed L a)).choose_spec

omit [Algebra.FormallyUnramified K L] in
private theorem rep_injective : Function.Injective (rep L) :=
  (valueZero_injective (rel L)).comp ((ModuleCat.mono_iff_injective (cmp L).hom).mp inferInstance)

private def classEquiv : L ≃ₗ[K] H L where
  toFun := toClass L
  invFun := fun x => (Equiv.ofBijective _ (sectionOf_bijective L)).symm (rep L x)
  left_inv a := by
    let e := Equiv.ofBijective _ (sectionOf_bijective L)
    exact (congrArg e.symm (rep_toClass L a)).trans (e.symm_apply_apply a)
  right_inv x := by
    apply rep_injective L
    rw [rep_toClass]
    exact (Equiv.ofBijective _ (sectionOf_bijective L)).apply_symm_apply (rep L x)
  map_add' a b := by
    apply rep_injective L
    rw [rep_toClass, sectionOf_add, ← rep_toClass, ← rep_toClass]
    simp only [rep, map_add]
  map_smul' k a := by
    apply rep_injective L
    have hs : (cmp L).hom (k • toClass L a) =
        (hyperFunctor ℚ (T L) 0).map (scalarRelative (V L) k) ((cmp L).hom (toClass L a)) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (relativeHyperIso_scalar (V L) 0 k))
        (toClass L a)
    change rep L (toClass L (k • a)) = rep L (k • toClass L a)
    rw [rep_toClass, sectionOf_smul, ← rep_toClass, rep, rep, hs]
    exact (valueZero_natural (rel L) (scalarRelative (V L) k) ((cmp L).hom (toClass L a))).symm

variable (h : (katzOdaSequence (V L)).ShortExact)

include hP in
private theorem classEquiv_deriv (a : L) :
    (katzOdaConnectionOfExact h 0).deriv (classEquiv L a) = classEquiv L (P a) := by
  obtain ⟨w, hw⟩ := HypercohomologyExact.exists_splitting_defect h
    (sectionLift P hP) (sectionLift_proj P hP)
  have hw₀ : (w.f 0).hom.app (op ⊤) (sectionOf L a) = sectionOf L (P a) := by
    have hi : Mono ((dzInclusion (V L)).f 1) :=
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h 1).mono_f
    apply (ModuleCat.mono_iff_injective (((dzInclusion (V L)).f 1).hom.app (op ⊤))).mp inferInstance
    have hc := congrArg (fun m => m.hom.app (op ⊤) (sectionOf L a)) (hw 0)
    change ((abs L).d 0 1).hom.app (op ⊤)
        ((sectionLift P hP 0).hom.app (op ⊤) (sectionOf L a)) =
      (sectionLift P hP 1).hom.app (op ⊤) ((globalComplex (rel L)).d 0 1 (sectionOf L a)) +
      ((dzInclusion (V L)).f 1).hom.app (op ⊤) ((w.f 0).hom.app (op ⊤) (sectionOf L a)) at hc
    rw [sectionOf_closed, map_zero, zero_add, lift_d] at hc
    exact hc.symm
  have hb : katzOdaBoundaryOfExact h 0 = (hyperFunctor ℚ (T L) 0).map w :=
    HypercohomologyExact.boundary_of_splitting h (sectionLift P hP)
      (sectionLift_proj P hP) w hw _ 0
  apply rep_injective L
  change rep L ((cmp L).inv (katzOdaBoundaryOfExact h 0 ((cmp L).hom (toClass L a)))) =
    rep L (toClass L (P a))
  rw [rep_toClass, rep, Iso.inv_hom_id_apply, hb]
  refine (valueZero_natural (rel L) w ((cmp L).hom (toClass L a))).trans ?_
  change (w.f 0).hom.app (op ⊤) (rep L (toClass L a)) = _
  rw [rep_toClass, hw₀]

private abbrev π := Spec.map (CommRingCat.ofHom (algebraMap K L))
variable [Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L)))]

private def structureEquiv : DivisorialLog.hypercohomology (sheafDeRhamComplex (π L)) 0 ≃ₗ[K] H L :=
  ((hyperFunctor K (T L) 0).mapIso
    (algebraPresheafComplexIso (affineAlgebrasIso K L))).toLinearEquiv

/-- Degree-zero de Rham hypercohomology of an étale field over the
parameter field is canonically its field of regular functions. -/
def fieldEquiv :
    DivisorialLog.hypercohomology (sheafDeRhamComplex (Spec.map (CommRingCat.ofHom (algebraMap K L)))) 0 ≃ₗ[K] L :=
  (structureEquiv L).trans (classEquiv L).symm

include hP in
/-- The Katz–Oda connecting map agrees with the lifted derivative, for
every lift of the base derivation to the unramified field. -/
theorem fieldEquiv_deriv
    (x : DivisorialLog.hypercohomology (sheafDeRhamComplex (Spec.map (CommRingCat.ofHom (algebraMap K L)))) 0) :
    fieldEquiv L ((gaussManinConnection (Spec.map (CommRingCat.ofHom (algebraMap K L))) 0).deriv x) =
      P (fieldEquiv L x) := by
  let i := affineAlgebrasIso K L
  have hv := ShortComplex.shortExact_of_iso (katzOdaSequenceIso i)
    (katzOdaSequence_shortExact (π L))
  have hs : (gaussManinConnection (π L) 0).Horizontal (katzOdaConnectionOfExact hv 0)
      (structureEquiv L).toLinearMap :=
    katzOdaConnectionOfExact_iso i (katzOdaSequence_shortExact (π L)) hv 0
  apply (classEquiv L).injective
  change classEquiv L ((classEquiv L).symm (structureEquiv L
      ((gaussManinConnection (π L) 0).deriv x))) =
    classEquiv L (P ((classEquiv L).symm (structureEquiv L x)))
  rw [LinearEquiv.apply_symm_apply, ← classEquiv_deriv L P hP hv, LinearEquiv.apply_symm_apply]
  exact hs x

end
end BinomialPowerSums.EtaleFieldGaussManin
