import BinomialPowerSums.MiddleDescentAffineClass

/-! # Horizontality of coefficient classes

We apply the graded Katz–Oda splitting to a dx, and compute the
connecting morphism on its genuine hypercohomology class.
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

variable (A : Type) [CommRing A] [Algebra K A] [Algebra (Polynomial K) A]
    [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A]
attribute [local instance] algRat tower

private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev rel := relativeOverBase (k := ℚ) (V A)
private abbrev absV := V A ⋙ lowerAlgebras ℚ K
private abbrev abs := fromAlgebraPresheaf (absV A)
private abbrev relP (q : ℕ) := formPresheaf (V A) q ⋙ res
private abbrev absP (q : ℕ) := formPresheaf (absV A) q
private abbrev relD (q : ℕ) := Functor.whiskerRight (presheafDifferential (V A) q) res
private abbrev dzP (q : ℕ) := Functor.whiskerLeft (V A) (wedgeDzNat q)
private abbrev Sh := presheafToSheaf (J A) (ModuleCat.{0} ℚ)
private abbrev η' (Q : (T A).Presheaf (ModuleCat.{0} ℚ)) := (toSheafify (J A) Q).app (op ⊤)
private abbrev e := relativeOverBaseIso (k := ℚ) (V A)
private abbrev u (a : A) := η' A (relP A 1) (raw A a)

omit [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Algebra.FormallyEtale (Polynomial K) A] in
private theorem eta_map {Q Q' : (T A).Presheaf (ModuleCat.{0} ℚ)} (f : Q ⟶ Q')
    (a : Q.obj (op ⊤)) :
    ((Sh A).map f).hom.app (op ⊤) (η' A Q a) = η' A Q' (f.app (op ⊤) a) :=
  ConcreteCategory.congr_hom
    (congrArg (fun m => m.app (op ⊤)) (toSheafify_naturality (J A) f).symm) a

omit [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A] in
private theorem scalar_unit (a : A) :
    ((e A).hom.f 1).hom.app (op ⊤) (u A a) = η A 1 (raw A a) := by
  have he : toSheafify (J A) (relP A 1) ≫ ((e A).hom.f 1).hom =
      Functor.whiskerRight (toSheafify (J A) (formPresheaf (V A) 1)) res :=
    sheafComposeNatTrans_fac (J A) res (sheafificationAdjunction (J A) (ModuleCat K))
      (sheafificationAdjunction (J A) (ModuleCat ℚ)) (formPresheaf (V A) 1)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⊤)) (raw A a)

omit [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A] in
private theorem scalar_inv (a : A) :
    ((e A).inv.f 1).hom.app (op ⊤) (η A 1 (raw A a)) = u A a := by
  have hh : (e A).hom.f 1 ≫ (e A).inv.f 1 = 𝟙 _ :=
    congrArg (fun m => m.f 1) (e A).hom_inv_id
  exact (congrArg (((e A).inv.f 1).hom.app (op ⊤)) (scalar_unit A a).symm).trans
    (ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app (op ⊤)) hh) (u A a))

private theorem u_closed (a : A) : ((rel A).d 1 2).hom.app (op ⊤) (u A a) = 0 := by
  have hd : (rel A).d 1 2 = (Sh A).map (relD A 1) :=
    CochainComplex.of_d (fun q => (Sh A).obj (relP A q)) (fun q => (Sh A).map (relD A q)) 1
  rw [hd,u]
  refine (eta_map A (relD A 1) (raw A a)).trans ?_
  exact (congrArg (η' A (relP A 2)) (raw_closed A a)).trans (map_zero _)

private abbrev s := sectionLift (P A) (param_scalar K A)

private theorem lifted_d (a : A) :
    ((abs A).d 1 2).hom.app (op ⊤) ((s A 1).hom.app (op ⊤) (u A a)) =
      ((dzInclusion (V A)).f 2).hom.app (op ⊤) (u A (P A a)) := by
  erw [fromAlgebraPresheaf_d (absV A) 1]
  refine (congrArg (((Sh A).map (presheafDifferential (absV A) 1)).hom.app (op ⊤))
    (eta_map A (sectionLiftP (P A) (param_scalar K A) 1) (raw A a))).trans ?_
  refine (eta_map A (presheafDifferential (absV A) 1) _).trans ?_
  exact (congrArg (η' A (absP A 2)) (raw_derivative A a)).trans
    (eta_map A (dzP A 1) (raw A (P A a))).symm

variable (h : (katzOdaSequence (V A)).ShortExact)

include h in
private theorem defect_value (w : rel A ⟶ rel A)
    (hw : s A 1 ≫ (abs A).d 1 2 = (rel A).d 1 2 ≫ s A 2 +
      w.f 1 ≫ (dzInclusion (V A)).f 2) (a : A) :
    (w.f 1).hom.app (op ⊤) (u A a) = u A (P A a) := by
  have h₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h 2
  have : Mono ((dzInclusion (V A)).f 2) := h₁.mono_f
  have hm : Mono (((dzInclusion (V A)).f 2).hom.app (op ⊤)) := by infer_instance
  apply (ModuleCat.mono_iff_injective _).mp hm
  have hc := congrArg (fun m => m.hom.app (op ⊤) (u A a)) hw
  change ((abs A).d 1 2).hom.app (op ⊤) ((s A 1).hom.app (op ⊤) (u A a)) =
    (s A 2).hom.app (op ⊤) (((rel A).d 1 2).hom.app (op ⊤) (u A a)) +
      ((dzInclusion (V A)).f 2).hom.app (op ⊤) ((w.f 1).hom.app (op ⊤) (u A a)) at hc
  rw [u_closed,map_zero,zero_add,lifted_d] at hc
  exact hc.symm

private theorem transfer {D : Type*} [Category* D] (F : D ⥤ ModuleCat.{0} ℚ)
    {X Y : D} (i : X ≅ Y) (w : X ⟶ X) {U : ModuleCat.{0} ℚ}
    (r : U ≅ F.obj Y) (a b : U)
    (hr : F.map (i.inv ≫ w ≫ i.hom) (r.hom a) = r.hom b) :
    b = (r ≪≫ F.mapIso i.symm).inv (F.map w ((r ≪≫ F.mapIso i.symm).hom a)) := by
  rw [F.map_comp,F.map_comp] at hr
  exact (ConcreteCategory.congr_hom r.hom_inv_id b).symm.trans (congrArg r.inv hr.symm)

include h in
private theorem on_classes (w : rel A ⟶ rel A)
    (hw : s A 1 ≫ (abs A).d 1 2 = (rel A).d 1 2 ≫ s A 2 +
      w.f 1 ≫ (dzInclusion (V A)).f 2) (a : A) :
    (hyperFunctor ℚ (T A) 1).map ((e A).inv ≫ w ≫ (e A).hom)
      ((restrictHyperIso ℚ K (T A) 1 (C A)).hom (affineClass A a)) =
        (restrictHyperIso ℚ K (T A) 1 (C A)).hom (affineClass A (P A a)) := by
  apply restrictHyperIso_cycleClassMap
  erw [cycle_i,cycle_i]
  change ((e A).hom.f 1).hom.app (op ⊤) ((w.f 1).hom.app (op ⊤)
    (((e A).inv.f 1).hom.app (op ⊤) (η A 1 (raw A a)))) = _
  rw [scalar_inv,defect_value A h w hw,scalar_unit]

/-- Coefficient differentiation is the genuine Gauss–Manin action on a dx. -/
theorem affineClass_horizontal :
    (functionConnection K A).Horizontal (katzOdaConnectionOfExact h 1) (affineClass A) := by
  obtain ⟨w,hw⟩ := HypercohomologyExact.exists_splitting_defect h
    (s A) (sectionLift_proj (P A) (param_scalar K A))
  let H := hyperFunctor ℚ (T A) 1
  have hb : katzOdaBoundaryOfExact h 1 = H.map w :=
    HypercohomologyExact.boundary_of_splitting h (s A) (sectionLift_proj _ (param_scalar K A)) w hw _ 1
  intro a
  change affineClass A (P A a) = (relativeHyperIso (V A) 1).inv
    (katzOdaBoundaryOfExact h 1 ((relativeHyperIso (V A) 1).hom (affineClass A a)))
  rw [hb]
  exact transfer H (e A) w (restrictHyperIso ℚ K (T A) 1 (C A))
    (affineClass A a) (affineClass A (P A a)) (on_classes A h w (hw 1) a)

end
end BinomialPowerSums.MiddleDescent.Etale
