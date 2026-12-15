import BinomialPowerSums.KatzAbsoluteCells
import BinomialPowerSums.KatzAbsoluteFormula
import BinomialPowerSums.KatzAbsoluteTransport
import BinomialPowerSums.KatzCechShift
import BinomialPowerSums.KatzCechExact
import BinomialPowerSums.KatzCechQuasiIso

/-!
# The horizontal comparison for the ordered Čech total

The relative Čech total is a complex of acyclic sheaves. On hypercohomology
its comparison with the relative de Rham complex commutes with scalar
multiplication and with the Katz–Oda operator. The signed identification
of the left term makes the cone formula work in every cohomological degree.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent RelativePeriodAlgebra KatzCech
open VectorSheafScalars DivisorialLog
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    {σ : Type} [LinearOrder σ] (U : σ → Opens X)

/-- The sequence on the Čech totals, as complexes of sheaves. -/
abbrev cech := (sequence p).map (totalFunctor U)

/-- The signed identification of the shifted left term and the relative
Čech complex. -/
def cechDelay : (cech p U).X₁⟦(1 : ℤ)⟧ ≅ (cech p U).X₃ :=
  total_shiftIso U (sequence p).X₁ ≪≫ (totalFunctor U).mapIso (delay p)

/-- Restrict each term of the sequence to Čech degree zero. -/
def augmentation : sequence p ⟶ cech p U :=
  ShortComplex.homMk (aug U _) (aug U _) (aug U _)
    (aug_naturality U (sequence p).f) (aug_naturality U (sequence p).g)

theorem delay_aug :
    (delay p).hom ≫ (augmentation p U).τ₃ =
      (augmentation p U).τ₁⟦(1 : ℤ)⟧' ≫ (cechDelay p U).hom := by
  change (delay p).hom ≫ aug U (sequence p).X₃ =
    (aug U (sequence p).X₁)⟦(1 : ℤ)⟧' ≫ (total_shiftIso U (sequence p).X₁).hom ≫
      totalMap U (delay p).hom
  rw [← Category.assoc, aug_shift, aug_naturality]
  rfl

private instance : CochainComplex.IsStrictlyGE (sequence p).X₁ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    ((KO p).X₁.extend ComplexShape.embeddingUpNat) 0)
private instance : (cech p U).X₁.IsStrictlyGE 0 :=
  total_strictlyGE U (sequence p).X₁ 0
private instance : CochainComplex.IsStrictlyGE (sequence p).X₂ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    ((KO p).X₂.extend ComplexShape.embeddingUpNat) 0)
private instance : (cech p U).X₂.IsStrictlyGE 0 :=
  total_strictlyGE U (sequence p).X₂ 0
private instance : CochainComplex.IsStrictlyGE (sequence p).X₃ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    ((KO p).X₃.extend ComplexShape.embeddingUpNat) 0)
private instance : (cech p U).X₃.IsStrictlyGE 0 :=
  total_strictlyGE U (sequence p).X₃ 0

private abbrev T (X : Scheme.{0}) := TopCat.of X
private abbrev V := SchemeForms.regularAlgebras p
private abbrev B := input (sequence p).X₃
private abbrev C := input (cech p U).X₃
private abbrev H (X : Scheme.{0}) := derived ℚ (T X)
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)

abbrev cochains := global (cech p U).X₃
abbrev multiply (c : K) : cochains p U ⟶ cochains p U :=
  (Γc (T X)).map (totalMap U (scalar p c))

private def augMap : B p ⟶ C p U := ObjectProperty.homMk (aug U (sequence p).X₃)

variable (h : iSup U = ⊤) (q : ℤ)

private def inclusion (h : iSup U = ⊤) (q : ℤ) :
    (H X q).obj (B p) ≅ (H X q).obj (C p U) :=
  letI := derived_inverts ℚ (T X) q (augMap p U)
    (aug_quasiIso U (sequence p).X₃ h)
  asIso ((H X q).map (augMap p U))

variable [Smooth p]

private def action (h : iSup U = ⊤) (q : ℤ) :
    (H X q).obj (C p U) ⟶ (H X q).obj (C p U) :=
  (inclusion p U h q).inv ≫ katzOdaBoundary p q ≫ (inclusion p U h q).hom

variable (ha : ∀ s : Cell σ, IsAffineOpen (X := X) (meet U s))

include ha in
theorem cech_exact : (cech p U).ShortExact :=
  total_shortExact U (sequence p) fun s V n => sections_exact p (ha s) V n

include ha in
theorem cech_global_exact (n : ℤ) :
    (((cech p U).map (HomologicalComplex.eval _ _ n)).map (Γ (T X))).ShortExact :=
  total_sections_shortExact U (sequence p) (fun s V i => sections_exact p (ha s) V i) ⊤ n

include ha in
/-- Exactness on global cochains forces the coefficient of dz in an
absolute differential to be closed in the signed kernel. -/
theorem lift_closed
    (a : (global (cech p U).X₁).X (q+1)) (b : (global (cech p U).X₂).X q)
    (hb : (global (cech p U).X₂).d q (q+1) b =
      ((cech p U).f.f (q+1)).hom.app (op ⊤) a) :
    (global (cech p U).X₁).d (q+1) (q+1+1) a = 0 := by
  let S := cech p U
  let f := (Γc (T X)).map S.f
  let A := global S.X₁
  let B := global S.X₂
  have hm : Mono (f.f (q+1+1)) := (cech_global_exact p U ha (q+1+1)).mono_f
  apply (ModuleCat.mono_iff_injective _).mp hm
  rw [map_zero]
  change (A.d (q+1) (q+1+1) ≫ f.f (q+1+1)) a = 0
  erw [← f.comm, ConcreteCategory.comp_apply, ← show B.d q (q+1) b = f.f (q+1) a from hb]
  exact ConcreteCategory.congr_hom (B.d_comp_d q (q+1) (q+1+1)) b

omit [Smooth p] in
/-- Removing the signed Čech delay carries kernel cocycles to relative
cocycles in the preceding degree. -/
theorem delay_closed (a : (global (cech p U).X₁).X (q+1))
    (ha' : (global (cech p U).X₁).d (q+1) (q+1+1) a = 0) :
    (cochains p U).d q (q+1) (((cechDelay p U).hom.f q).hom.app (op ⊤) a) = 0 := by
  let S := cech p U
  let L := Γ (T X)
  let f := (cechDelay p U).hom
  have h := congrArg L.map (f.comm q (q+1))
  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul,
    one_smul, L.map_comp, L.map_comp, L.map_neg] at h
  change (L.map (f.f q) ≫ L.map (S.X₃.d q (q+1))) a = 0
  erw [h, ConcreteCategory.comp_apply]
  change L.map (f.f (q+1)) (-((global S.X₁).d (q+1) (q+1+1) a)) = 0
  rw [ha', neg_zero, map_zero]

include ha in
private theorem action_eq :
    (H X q).map (proj (cech p U)) ≫ action p U h q =
      (H X q).map (leg (cech p U) (cechDelay p U)) := by
  have hs := katzOdaSequence_shortExact p
  refine transport (augmentation p U) (delay p) (cechDelay p U) (delay_aug p U) q
    (HypercohomologyExact.extend_shortExact hs) (cech_exact p U ha)
    (aug_quasiIso U (sequence p).X₃ h) (katzOdaBoundary p q) ?_ _ ?_
  · exact BoundaryCone.projection_boundary hs (delay p) (Γ (T X)) q
  · change katzOdaBoundary p q ≫ (inclusion p U h q).hom =
      (inclusion p U h q).hom ≫ (inclusion p U h q).inv ≫ katzOdaBoundary p q ≫ (inclusion p U h q).hom
    rw [Iso.hom_inv_id_assoc]

private def bridge (h : iSup U = ⊤) (q : ℤ) :
    (H X q).obj (C p U) ≅ res.obj (hypercohomology (sheafDeRhamComplex p) q) :=
  (inclusion p U h q).symm ≪≫ (relativeHyperIso (V p) q).symm

omit [Smooth p] in
private theorem bridge_scalar (c : K) :
    (H X q).map (boundedMap (totalMap U (scalar p c))) ≫ (bridge p U h q).hom =
      (bridge p U h q).hom ≫ res.map (c • 𝟙 (hypercohomology (sheafDeRhamComplex p) q)) := by
  let i := inclusion p U h q
  let e := relativeHyperIso (V p) q
  let a := boundedMap (scalar p c)
  let b := boundedMap (totalMap U (scalar p c))
  have hi : i.hom ≫ (H X q).map b = (H X q).map a ≫ i.hom := by
    change (H X q).map (augMap p U) ≫ (H X q).map b =
      (H X q).map a ≫ (H X q).map (augMap p U)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (H X q).map (ObjectProperty.hom_ext _ (aug_naturality U (scalar p c)))
  have he : res.map (c • 𝟙 (hypercohomology (sheafDeRhamComplex p) q)) ≫ e.hom =
      e.hom ≫ (H X q).map a := relativeHyperIso_scalar (V p) q c
  change (H X q).map b ≫ i.inv ≫ e.inv =
    (i.inv ≫ e.inv) ≫ res.map (c • 𝟙 (hypercohomology (sheafDeRhamComplex p) q))
  apply (cancel_epi i.hom).mp
  apply (cancel_mono e.hom).mp
  rw [← Category.assoc i.hom, hi]
  simp only [Category.assoc, he, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id]

private theorem bridge_action (x : (H X q).obj (C p U)) :
    (gaussManinConnection p q).deriv ((bridge p U h q).hom x) =
      (bridge p U h q).hom (action p U h q x) := by
  let i := inclusion p U h q
  let e := relativeHyperIso (V p) q
  rw [gaussManinConnection_apply]
  change e.inv (katzOdaBoundary p q (e.hom (e.inv (i.inv x)))) =
    e.inv (i.inv (i.hom (katzOdaBoundary p q (i.inv x))))
  rw [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply]

variable [Fintype σ] [IsSeparated p]

/-- Ordinary Čech cohomology compared directly with the Gauss–Manin
space. Scalar compatibility is stated separately on the restricted
vector spaces. -/
def ordinaryIso (h : iSup U = ⊤)
    (ha : ∀ s : Cell σ, IsAffineOpen (X := X) (meet U s)) (q : ℤ) :
    (cochains p U).homology q ≅ res.obj (hypercohomology (sheafDeRhamComplex p) q) :=
  letI := comparison_iso (C p U) (acyclic_term p U ha) q
  asIso ((VectorSheafScalars.comparison ℚ (T X) q).app (C p U)) ≪≫ bridge p U h q

omit [Smooth p] in
/-- Multiplication on relative cochains induces multiplication by the
same rational function on de Rham hypercohomology. -/
theorem ordinaryIso_scalar (c : K) (x : (cochains p U).homology q) :
    (ordinaryIso p U h ha q).hom (HomologicalComplex.homologyMap (multiply p U c) q x) =
      c • ((ordinaryIso p U h ha q).hom x : hypercohomology (sheafDeRhamComplex p) q) := by
  let m := boundedMap (totalMap U (scalar p c))
  let H₀ := VectorSheafScalars.ordinary ℚ (T X) q
  let u := VectorSheafScalars.comparison ℚ (T X) q
  have he : H₀.map m ≫ u.app (C p U) ≫ (bridge p U h q).hom =
      (u.app (C p U) ≫ (bridge p U h q).hom) ≫
        res.map (c • 𝟙 (hypercohomology (sheafDeRhamComplex p) q)) := by
    rw [← Category.assoc, show H₀.map m ≫ u.app (C p U) =
      u.app (C p U) ≫ (H X q).map (boundedMap (totalMap U (scalar p c))) from u.naturality m,
      Category.assoc, bridge_scalar, Category.assoc]
  exact ConcreteCategory.congr_hom he x

/-- The derivative associated to any absolute lift with a specified
differential in the kernel. -/
theorem ordinaryIso_deriv
    (x y : (cochains p U).cycles q)
    (a : (global (cech p U).X₁).X (q+1)) (b : (global (cech p U).X₂).X q)
    (ha' : (global (cech p U).X₁).d (q+1) (q+1+1) a = 0)
    (hb : (global (cech p U).X₂).d q (q+1) b =
      ((cech p U).f.f (q+1)).hom.app (op ⊤) a)
    (hx : ((cech p U).g.f q).hom.app (op ⊤) b = (cochains p U).iCycles q x)
    (hy : ((cechDelay p U).hom.f q).hom.app (op ⊤) a = (cochains p U).iCycles q y) :
    (gaussManinConnection p q).deriv
        ((ordinaryIso p U h ha q).hom ((cochains p U).homologyπ q x)) =
      (ordinaryIso p U h ha q).hom ((cochains p U).homologyπ q y) := by
  have hc := cocycle_formula (cech p U) (cechDelay p U) q a b (action p U h q)
    (action_eq p U h q ha) x y ha' hb hx hy
  exact (bridge_action p U h q (classZ (C p U) q x)).trans
    (congrArg (bridge p U h q).hom hc)

omit [Smooth p] [Fintype σ] [LinearOrder σ] in
include p in
/-- The cell hypothesis follows from affineness of the individual
members of the cover on a separated scheme over the parameter field. -/
theorem affine_cells (hu : ∀ i, IsAffineOpen (X := X) (U i)) (s : Cell σ) :
    IsAffineOpen (X := X) (meet U s) := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from p]
    infer_instance
  exact IsAffineOpen.biInf (s.val : Set σ) s.val.finite_toSet s.prop (fun i _ => hu i)

/-- Every genuine hypercohomology class and its derivative are represented
by one absolute cochain and its differential. In particular there is no
extra lifting hypothesis on the class, even in positive degree. -/
theorem ordinaryIso_representative (hu : ∀ i, IsAffineOpen (X := X) (U i))
    (v : hypercohomology (sheafDeRhamComplex p) q) :
    let e := ordinaryIso p U h (affine_cells p U hu) q
    ∃ (x y : (cochains p U).cycles q) (a : (global (cech p U).X₁).X (q+1))
      (b : (global (cech p U).X₂).X q),
      ((cech p U).g.f q).hom.app (op ⊤) b = (cochains p U).iCycles q x ∧
      (global (cech p U).X₂).d q (q+1) b = ((cech p U).f.f (q+1)).hom.app (op ⊤) a ∧
      ((cechDelay p U).hom.f q).hom.app (op ⊤) a = (cochains p U).iCycles q y ∧
      e.hom ((cochains p U).homologyπ q x) = v ∧
      e.hom ((cochains p U).homologyπ q y) = (gaussManinConnection p q).deriv v := by
  intro e
  let ha := affine_cells p U hu
  let M := cochains p U
  let B := global (cech p U).X₂
  let g := (Γc (TopCat.of X)).map (cech p U).g
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective (M.homologyπ q)).mp inferInstance (e.inv v)
  have hv : e.hom (M.homologyπ q x) = v := by rw [hx, Iso.inv_hom_id_apply]
  have hs : Epi (g.f q) := (cech_global_exact p U ha q).epi_g
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective _).mp hs (M.iCycles q x)
  have hz : g.f (q+1) (B.d q (q+1) b) = 0 := by
    change (B.d q (q+1) ≫ g.f (q+1)) b = 0
    erw [← g.comm, ConcreteCategory.comp_apply, hb]
    exact ConcreteCategory.congr_hom (M.iCycles_d q (q+1)) x
  obtain ⟨a,hit⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (cech_global_exact p U ha (q+1)).exact _ hz
  have ha' := lift_closed p U q ha a b hit.symm
  let t := ((cechDelay p U).hom.f q).hom.app (op ⊤) a
  let y := (cyclesIso M q).hom ⟨t,delay_closed p U q a ha'⟩
  have hy : t = M.iCycles q y := (cyclesIso_i M q ⟨t,delay_closed p U q a ha'⟩).symm
  refine ⟨x,y,a,b,hb,hit.symm,hy,hv,?_⟩
  rw [← hv]
  exact (ordinaryIso_deriv p U h q ha x y a b ha' hit.symm hb hy).symm

end
end BinomialPowerSums.KatzAbsolute
