import BinomialPowerSums.SignedMiddleScalars
import BinomialPowerSums.DeRhamProjectionOnSchemes
import BinomialPowerSums.MiddleProjectiveDixon
import BinomialPowerSums.VectorSheafHypercohomology
import BinomialPowerSums.DixonUniversalProperClass
import BinomialPowerSums.MiddleProjectiveRestriction
import BinomialPowerSums.EtaleDerivations
import BinomialPowerSums.RationalParameterDerivative
import BinomialPowerSums.MiddleDescentDixon

/-! # Minimal alternating-cubic realization on the signed compactification

This file completes the transfer of the alternating cubic to the specific
signed compactification over K = ℚ(z), retaining its quadratic constant
field L. The construction follows four steps:

* identify the actual K-relative de Rham complex with the L-relative one;
* glue the invariant form over K and compare it with the signed residue;
* extend the original Dixon residue functional by the horizontal normalized
  trace of L/K, and identify its chart with an open of the compactification;
* apply the regular-period criterion to obtain the least scalar module as
  a horizontal subquotient of the actual Gauss–Manin connection in degree 1.

The public endpoint `alternating_three_signed_projective_minimal` includes
exact order 2, rank 2, the specified compactification, and sharp minimal
cohomological degree 1. `least_signed_integer_bound` also excludes every
integer degree below 1 on arbitrary smooth quasi-compact K-schemes.

No general exponent claim is made here.
-/


/-! # The full de Rham complex of the signed cubic over ℚ(z)

The comparison from the composite structural map to forms relative to
the quadratic constant field is an actual isomorphism in every degree.
The same fact holds for any formally unramified field extension.
-/

namespace BinomialPowerSums.UnramifiedForms
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {k l : Type u} [Field k] [Field l] [Algebra k l]
  [Algebra.FormallyUnramified k l]
set_option backward.isDefEq.respectTransparency false

theorem baseProjection_bijective (A : Type u) [CommRing A] [Algebra k A] [Algebra l A]
    [IsScalarTower k l A] (n : ℕ) : Function.Bijective (baseProjection k l A n) := by
  refine ⟨?_,baseProjection_surjective n⟩
  apply exteriorPower.map_injective (equiv k l A).symm.toLinearMap
  apply LinearMap.ext
  intro a
  exact (equiv k l A).symm_apply_apply a

private instance (priority := 50) lowerAlg (A : CommAlgCat.{u} l) : Algebra k A :=
  ((algebraMap l A).comp (algebraMap k l)).toAlgebra

private instance (priority := 50) lowerTower (A : CommAlgCat.{u} l) : IsScalarTower k l A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem projectionNat_isIso (n : ℕ) : IsIso (baseProjectionNat (k := k) (K := l) n) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro A
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective (baseProjection k l A n)
  exact baseProjection_bijective A n

variable {X : TopCat.{u}} (V : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} l)

theorem projectionSheaf_isIso (n : ℕ) :
    IsIso ((baseProjectionSheafComplex (k := k) V).f n) := by
  let := projectionNat_isIso (k := k) (l := l) n
  change IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map
    (Functor.whiskerLeft V (baseProjectionNat n)))
  infer_instance

theorem projectionComplex_isIso : IsIso (baseProjectionSheafComplex (k := k) V) := by
  let (n : ℕ) := projectionSheaf_isIso (k := k) V n
  exact HomologicalComplex.Hom.isIso_of_components _

variable {Y : Scheme.{u}} (p : Y ⟶ Spec (.of l))

/-- The absolute-to-relative comparison is invertible for unramified
extensions of the field of constants, on the actual structure morphisms. -/
theorem absoluteRelativeProjection_isIso :
    IsIso (absoluteRelativeProjection (k := k) p) := by
  let := projectionComplex_isIso (k := k) (SchemeForms.regularAlgebras p)
  unfold absoluteRelativeProjection schemeBaseProjection
  infer_instance

def deRhamIso : sheafDeRhamComplex (absoluteStructure p k) ≅
    ((restrictVectorSheaves k l (TopCat.of Y)).mapHomologicalComplex (.up ℕ)).obj
      (sheafDeRhamComplex p) := by
  letI := absoluteRelativeProjection_isIso (k := k) p
  exact asIso (absoluteRelativeProjection (k := k) p)

end
end BinomialPowerSums.UnramifiedForms

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory AlgebraicGeometry UniversalExterior ProjectiveModel
noncomputable section

private instance constantsEtale0 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

/-- All relative forms over the original parameter field on the specific
signed compactification agree with the relative forms over its quadratic
constant field, restricted to the original scalars. -/
def signed_deRhamIso : sheafDeRhamComplex structuralMap ≅
    ((restrictVectorSheaves K L (TopCat.of completion)).mapHomologicalComplex (.up ℕ)).obj
      (sheafDeRhamComplex (toBase t)) :=
  UnramifiedForms.deRhamIso (k := K) (toBase t)

/-- The canonical comparison itself, rather than an unspecified comparison,
is invertible in all degrees on the signed compactification. -/
theorem signed_projection_isIso :
    IsIso (absoluteRelativeProjection (k := K) (toBase t)) :=
  UnramifiedForms.absoluteRelativeProjection_isIso (k := K) (toBase t)

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # Cohomology of the signed compactification over the original field

Scalar restriction is exact and preserves injective vector sheaves.
The canonical unramified comparison therefore identifies the actual
de Rham hypercohomology groups over K with those over L, viewed as
K-vector spaces. The signed curve's higher relative forms vanish over K.
-/

namespace BinomialPowerSums.UnramifiedForms
open CategoryTheory AlgebraicGeometry UniversalExterior VectorSheafScalars DivisorialLog
noncomputable section
universe u
variable {k l : Type u} [Field k] [Field l] [Algebra k l]
  [Algebra.FormallyUnramified k l]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- Hypercohomology comparison for the actual composite structural map,
in every integer degree. -/
def hyperIso {X : Scheme.{u}} (p : X ⟶ Spec (.of l)) (q : ℤ) :
    (ModuleCat.restrictScalars (algebraMap k l)).obj
      (hypercohomology (sheafDeRhamComplex p) q) ≅
        hypercohomology (sheafDeRhamComplex (absoluteStructure p k)) q :=
  restrictHyperIso k l (TopCat.of X) q (sheafDeRhamComplex p) ≪≫
    (hyperFunctor k (TopCat.of X) q).mapIso (deRhamIso (k := k) p).symm

end
end BinomialPowerSums.UnramifiedForms

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open UniversalExterior VectorSheafScalars DivisorialLog ProjectiveModel
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private instance constantsEtale1 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

/-- The signed compactification has relative dimension one over K as
detected by its full universal de Rham complex. -/
theorem signed_higherForms_zero (n : ℕ) (hn : 2 ≤ n) :
    IsZero ((sheafDeRhamComplex structuralMap).X n) := by
  let F := restrictVectorSheaves K L (TopCat.of completion)
  have h := F.map_isZero (higherSheaf_isZero t discriminant_ne n hn)
  exact h.of_iso ((HomologicalComplex.eval _ (.up ℕ) n).mapIso signed_deRhamIso)

/-- The full de Rham complex of the composite structural map is the
two-term complex of regular K-functions and K-relative one-forms. -/
def signed_curveComplexIso :
    sheafDeRhamComplex structuralMap ≅ SchemeForms.curveComplex structuralMap :=
  curveComplexIso structuralMap signed_higherForms_zero

/-- Canonical cohomology comparison, retaining both quadratic conjugates. -/
def signed_hyperIso (q : ℤ) :
    (ModuleCat.restrictScalars (algebraMap K L)).obj
      (hypercohomology (sheafDeRhamComplex (toBase t)) q) ≅
        hypercohomology (sheafDeRhamComplex structuralMap) q :=
  UnramifiedForms.hyperIso (k := K) (toBase t) q

/-- The regular Dixon class transported canonically into the de Rham
group of the signed compactification over the original parameter field. -/
def signed_invariantClass : hypercohomology (sheafDeRhamComplex structuralMap) 1 :=
  (signed_hyperIso 1).hom
    (canonicalInvariantClass t (parameter_ne_zero d t branch_relation) discriminant_ne)

theorem signed_invariantClass_comparison :
    (signed_hyperIso 1).inv signed_invariantClass =
      canonicalInvariantClass t (parameter_ne_zero d t branch_relation) discriminant_ne := by
  change (signed_hyperIso 1).inv ((signed_hyperIso 1).hom _) = _
  rw [← ModuleCat.comp_apply,Iso.hom_inv_id,ModuleCat.id_apply]

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # The invariant differential over the original parameter field

The two full Weierstrass charts are viewed as K-algebras. Since the
quadratic extension L/K is unramified, the invariant forms descend to
K-relative one-forms and glue on the actual composite structural map.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open SchemeForms FullAffine ProjectiveModel OpenHypercohomology UnramifiedForms
open scoped KaehlerDifferential
noncomputable section
attribute [local instance] chart_open
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

private instance constantsEtale2 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

private abbrev nz := parameter_ne_zero d t branch_relation

def invariantOverK : Ω[FullAffine.Ring t⁄K] :=
  (UnramifiedForms.equiv K L (FullAffine.Ring t)).symm (invariantForm t discriminant_ne)

theorem invariantOverK_span :
    Submodule.span (FullAffine.Ring t) {invariantOverK} = ⊤ :=
  span_equiv_symm (span_invariant t discriminant_ne)

theorem chart_over_K (s : Bool) :
    chartMap t s nz ≫ structuralMap =
      Spec.map (CommRingCat.ofHom (algebraMap K (FullAffine.Ring t))) := by
  rw [structuralMap,← Category.assoc,chart_over,baseChange,← Spec.map_comp]
  congr 1

abbrev coordinateOverK (s : Bool) :=
  chartCoordinates structuralMap (chartMap t s nz) (chart_over_K s)

def chartFormOverK (s : Bool) :
    (omegaPresheaf structuralMap).obj (op (chartOpen t nz s)) :=
  if s then pullOne (coordinateOverK s) invariantOverK
    else -(pullOne (coordinateOverK s) invariantOverK)

private theorem agree_on_intersection {X : Scheme} (F : (Opens X)ᵒᵖ ⥤ ModuleCat K)
    {U V W : Opens X} (h : W=U⊓V) (a : F.obj (op U)) (b : F.obj (op V))
    (hw : F.map (homOfLE (h ▸ inf_le_left : W ≤ U)).op a =
      F.map (homOfLE (h ▸ inf_le_right : W ≤ V)).op b) :
    F.map (Opens.infLELeft U V).op a = F.map (Opens.infLERight U V).op b := by
  subst W
  exact hw

theorem chartFormOverK_agrees (i j : Bool) :
    (omegaPresheaf structuralMap).map
      (Opens.infLELeft (chartOpen t nz i) (chartOpen t nz j)).op (chartFormOverK i) =
    (omegaPresheaf structuralMap).map
      (Opens.infLERight (chartOpen t nz i) (chartOpen t nz j)).op (chartFormOverK j) := by
  let f (s : Bool) := chartMap t s nz
  let a := firstMap t ≫ f true
  let W := a ''ᵁ ⊤
  let α := IsScalarTower.toAlgHom L (FullAffine.Ring t) (OverlapRing t)
  have hW : W = chartOpen t nz true ⊓ chartOpen t nz false := by
    simpa only [W,chartOpen,Scheme.Hom.image_top_eq_opensRange,a,f] using overlap_opensRange t nz
  have ha : a ≫ structuralMap =
      Spec.map (CommRingCat.ofHom (algebraMap K (OverlapRing t))) := by
    change (firstMap t ≫ chartMap t true nz) ≫ _ = _
    rw [Category.assoc,chart_over_K,firstMap,← Spec.map_comp]
    congr 1
  let coord := chartCoordinates structuralMap a ha
  have hform : pullOne ((second t).restrictScalars K) invariantOverK =
      -pullOne (α.restrictScalars K) invariantOverK := by
    rw [invariantOverK,pull_equiv_symm,pull_equiv_symm]
    have h : pullOne (second t) (invariantForm t discriminant_ne) =
        -pullOne α (invariantForm t discriminant_ne) := overlap_forms t discriminant_ne
    rw [h,map_neg]
  have hT (m : W ⟶ chartOpen t nz true) :
      (omegaPresheaf structuralMap).map m.op (chartFormOverK true) =
        pullOne coord (pullOne (α.restrictScalars K) invariantOverK) := by
    change pullOne _ (pullOne (coordinateOverK true) _) = _
    rw [← pullOne_comp,chartCoordinates_restrict structuralMap (α.restrictScalars K)
      (f true) a _ ha rfl m,pullOne_comp]
  have hF (m : W ⟶ chartOpen t nz false) :
      (omegaPresheaf structuralMap).map m.op (chartFormOverK false) =
        pullOne coord (pullOne (α.restrictScalars K) invariantOverK) := by
    change pullOne _ (-pullOne (coordinateOverK false) _) = _
    rw [map_neg,← pullOne_comp,chartCoordinates_restrict structuralMap
      ((second t).restrictScalars K) (f false) a _ ha (overlap_square t nz).symm m,
      pullOne_comp,hform,map_neg,neg_neg]
  cases i <;> cases j
  · rfl
  · apply agree_on_intersection _ (hW.trans (inf_comm ..))
    exact (hF _).trans (hT _).symm
  · apply agree_on_intersection _ hW
    exact (hT _).trans (hF _).symm
  · rfl

private theorem chartOpens_cover_K : ⊤ ≤ iSup (chartOpen t nz) := by
  have hc := (cover t nz).iSup_opensRange
  change ⨆ i : Bool, (chartMap t i nz).opensRange = ⊤ at hc
  have hfun : chartOpen t nz = fun i => (chartMap t i nz).opensRange :=
    funext fun i => (chartMap t i nz).image_top_eq_opensRange
  rw [hfun]
  exact le_of_eq hc.symm

theorem existsUnique_globalInvariantOverK :
    ∃! s : (omegaSheaf structuralMap).obj.obj (op ⊤), ∀ i,
      (omegaSheaf structuralMap).obj.map
        (homOfLE (show chartOpen t nz i ≤ ⊤ from le_top)).op s =
          regularize structuralMap (chartOpen t nz i) (chartFormOverK i) :=
  existsUnique_globalForm structuralMap _ chartOpens_cover_K _ chartFormOverK_agrees

/-- A genuine global regular K-relative differential on the signed
compactification, rather than a form over the larger constant field. -/
def properInvariantOverK : (omegaSheaf structuralMap).obj.obj (op ⊤) :=
  existsUnique_globalInvariantOverK.exists.choose

theorem properInvariantOverK_restrict (i : Bool) :
    (omegaSheaf structuralMap).obj.map
      (homOfLE (show chartOpen t nz i ≤ ⊤ from le_top)).op properInvariantOverK =
        regularize structuralMap (chartOpen t nz i) (chartFormOverK i) :=
  existsUnique_globalInvariantOverK.exists.choose_spec i

def properInvariantClassOverK : group (boundedCurve structuralMap) ⊤ 1 :=
  regularFormClass structuralMap ⊤ properInvariantOverK

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # Signed residue comparison over the original parameter field

The residue identity now lives in the curve complex of the composite
structural morphism to Spec ℚ(z). The quadratic constant field is kept
in the scheme, while both the global differential and its restriction
are genuinely relative to ℚ(z).
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open SchemeForms FullAffine ProjectiveModel OpenHypercohomology UnramifiedForms
open scoped KaehlerDifferential
noncomputable section
attribute [local instance] chart_open
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

private instance constantsEtale3 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

private instance branchOpen : IsOpenImmersion (inclusion d t branch_relation) :=
  inclusion_open d t branch_relation (by norm_num)

local notation "ι" => inclusion d t branch_relation
local notation "nz" => parameter_ne_zero d t branch_relation

theorem signed_inclusion_over_K : ι ≫ structuralMap =
    Spec.map (CommRingCat.ofHom (algebraMap K Branch)) := by
  rw [structuralMap,← Category.assoc,inclusion_over,baseChange,← Spec.map_comp]
  congr 1

theorem residue_equiv (ρ : Ω[Branch⁄K])
    (hρ : ((universal d).onTorus branch_equation).IsResidue (D K Branch) ρ) :
    ((universal d).onTorus branch_equation).IsResidue (D L Branch)
      (UnramifiedForms.equiv K L Branch ρ) := by
  obtain ⟨hu,hv⟩ := hρ
  constructor
  · have h := congrArg (UnramifiedForms.equiv K L Branch) hu
    simpa only [map_smul,map_neg,equiv_D] using h
  · have h := congrArg (UnramifiedForms.equiv K L Branch) hv
    simpa only [map_smul,map_neg,equiv_D] using h

/-- Comparison of the invariant differential and the signed residue
inside the cotangent module over K. -/
theorem residue_invariant_over_K (ρ : Ω[Branch⁄K])
    (hρ : ((universal d).onTorus branch_equation).IsResidue (D K Branch) ρ) :
    (2:Branch) • ρ =
      pullOne ((projection d t branch_relation).restrictScalars K) invariantOverK := by
  apply (UnramifiedForms.equiv K L Branch).injective
  rw [map_smul,pull_equiv,invariantOverK,LinearEquiv.apply_symm_apply]
  exact ((universal d).residue_value_iff t discriminant_ne branch_equation
    (UnramifiedForms.equiv K L Branch ρ)).mp (residue_equiv ρ hρ)

/-- Restriction of the actual K-relative global differential. -/
theorem proper_restrict_over_K (ρ : Ω[Branch⁄K])
    (hρ : ((universal d).onTorus branch_equation).IsResidue (D K Branch) ρ) :
    (omegaSheaf structuralMap).obj.map
      (homOfLE (show ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op properInvariantOverK =
      regularize structuralMap (ι ''ᵁ ⊤)
        (pullOne (chartCoordinates structuralMap ι signed_inclusion_over_K)
          (-((2:Branch) • ρ))) := by
  let g := chartMap t false nz
  let α := (projection d t branch_relation).restrictScalars K
  let j := Spec.map (CommRingCat.ofHom α.toRingHom)
  let W := ι ''ᵁ ⊤
  let U := chartOpen t nz false
  have hWU : W ≤ U := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨j x,trivial,rfl⟩
  let i : W ⟶ U := homOfLE hWU
  let φ := chartCoordinates structuralMap ι signed_inclusion_over_K
  let w := chartFormOverK false
  have hw : (omegaPresheaf structuralMap).map i.op w =
      pullOne φ (-((2:Branch) • ρ)) := by
    change pullOne _ (-pullOne (coordinateOverK false) _) = _
    rw [residue_invariant_over_K ρ hρ,map_neg,map_neg,← pullOne_comp,
      chartCoordinates_restrict structuralMap α g ι _ signed_inclusion_over_K rfl i,
      pullOne_comp]
  have hr : (omegaSheaf structuralMap).obj.map i.op (regularize structuralMap U w) =
      regularize structuralMap W (pullOne φ (-((2:Branch) • ρ))) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (regularize_restrict structuralMap i)) w).symm.trans
        (congrArg (fun ω => regularize structuralMap W ω) hw)
  rw [← hr]
  have ht := congrArg ((omegaSheaf structuralMap).obj.map i.op)
    (properInvariantOverK_restrict false)
  erw [← ModuleCat.comp_apply,← Functor.map_comp] at ht
  exact ht

/-- Comparison in degree-one hypercohomology over K on the specified
compactification, retaining all its components. -/
theorem proper_class_restrict_over_K (ρ : Ω[Branch⁄K])
    (hρ : ((universal d).onTorus branch_equation).IsResidue (D K Branch) ρ) :
    restrict (boundedCurve structuralMap)
      (homOfLE (show ι ''ᵁ ⊤ ≤ ⊤ from le_top)) 1 properInvariantClassOverK =
      regularFormClass structuralMap _ (regularize structuralMap (ι ''ᵁ ⊤)
        (pullOne (chartCoordinates structuralMap ι signed_inclusion_over_K)
          (-((2:Branch) • ρ)))) := by
  have hr := regularFormClass_restrict structuralMap
    (homOfLE (show ι ''ᵁ ⊤ ≤ ⊤ from le_top))
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) properInvariantOverK
  exact e.trans (congrArg (regularFormClass structuralMap (ι ''ᵁ ⊤))
    (proper_restrict_over_K ρ hρ))

theorem signed_residue_class_over_K (ρ : Ω[Hypersurface⁄K])
    (hρ : (torus z).IsResidue (D K Hypersurface) ρ) :
    restrict (boundedCurve structuralMap)
      (homOfLE (show ι ''ᵁ ⊤ ≤ ⊤ from le_top)) 1 properInvariantClassOverK =
      regularFormClass structuralMap _ (regularize structuralMap (ι ''ᵁ ⊤)
        (pullOne (chartCoordinates structuralMap ι signed_inclusion_over_K)
          (-((2:Branch) • pullResidue K z ((universal d).onTorus branch_equation) ρ)))) :=
  proper_class_restrict_over_K _
    (isResidue_pull K z ((universal d).onTorus branch_equation) ρ hρ)

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # The horizontal projection from the signed quadratic constants

The extension is K(d), with d²z = -1. Differentiation preserves both
summands K and Kd. The coefficient of 1 is therefore a horizontal
K-linear retraction. This is the normalized trace on the quadratic
extension and supplies the scalar retraction for signed periods.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open Polynomial RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private instance constantsEtale4 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

def constantsBasis : Module.Basis (Fin 2) K L :=
  (AdjoinRoot.powerBasis extension_irreducible.ne_zero).basis.reindex
    (finCongr (show extensionPolynomial.natDegree = 2 from natDegree_X_pow_add_C))

@[simp] theorem constantsBasis_zero : constantsBasis 0 = 1 := by
  rw [constantsBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

@[simp] theorem constantsBasis_one : constantsBasis 1 = d := by
  rw [constantsBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  exact pow_one _

/-- Projection to the coefficient of 1 in the basis 1,d. -/
def constantProjection : L →ₗ[K] K :=
  (Finsupp.lapply 0).comp constantsBasis.repr.toLinearMap

@[simp] theorem constantProjection_one : constantProjection 1 = 1 := by
  change constantsBasis.repr 1 0 = 1
  rw [← constantsBasis_zero,Module.Basis.repr_self_apply]
  rfl

@[simp] theorem constantProjection_d : constantProjection d = 0 := by
  change constantsBasis.repr d 0 = 0
  rw [← constantsBasis_one,Module.Basis.repr_self_apply]
  rfl

@[simp] theorem constantProjection_scalar (a : K) :
    constantProjection (algebraMap K L a) = a := by
  have h := constantProjection.map_smul a (1 : L)
  simpa only [Algebra.smul_def,mul_one,constantProjection_one,smul_eq_mul,
    Algebra.algebraMap_self_apply] using h

theorem constants_decomposition (a : L) :
    constantsBasis.repr a 0 • (1:L) + constantsBasis.repr a 1 • d = a := by
  simpa only [Fin.sum_univ_two,constantsBasis_zero,constantsBasis_one] using constantsBasis.sum_repr a

/-- The unique extension of d/dz to the quadratic constant field. -/
def constantDerivative : Derivation ℤ L L := liftEtale L rationalParameter.deriv

@[simp] theorem constantDerivative_scalar (a : K) :
    constantDerivative (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a) :=
  liftEtale_algebraMap _ _ _

@[simp] theorem constantDerivative_t : constantDerivative t = 1 := by
  rw [t,constantDerivative_scalar,rationalParameter_X,map_one]

theorem d_ne_zero : d ≠ 0 := by
  intro h
  have e := branch_relation
  rw [h,zero_pow (by decide),zero_mul] at e
  norm_num at e

theorem t_ne_zero : t ≠ 0 :=
  (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr RatFunc.X_ne_zero

/-- The other basis vector spans a stable line: d' = -d/(2z). -/
theorem constantDerivative_d :
    constantDerivative d = (-(2*z)⁻¹ : K) • d := by
  have h := congrArg constantDerivative branch_relation
  simp only [Derivation.leibniz,Derivation.leibniz_pow,constantDerivative_t,
    map_neg,Derivation.map_one_eq_zero,neg_zero,smul_eq_mul] at h
  rw [Algebra.smul_def,map_neg,map_inv₀,map_mul,map_ofNat]
  change constantDerivative d = -(2*t)⁻¹*d
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:L) ≠ 0) d_ne_zero) t_ne_zero)
  have hi : (2*t)*(2*t)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (by norm_num : (2:L) ≠ 0) t_ne_zero)
  calc
    (2*d*t)*constantDerivative d = -d^2 := by linear_combination h
    _ = (2*d*t)*(-(2*t)⁻¹*d) := by linear_combination d^2*hi

theorem constantDerivative_smul (c : K) (a : L) :
    constantDerivative (c • a) = rationalParameter.deriv c • a + c • constantDerivative a := by
  rw [Algebra.smul_def,Derivation.leibniz,constantDerivative_scalar]
  simp only [Algebra.smul_def,Algebra.algebraMap_self_apply]
  ring

/-- Normalized trace commutes with parameter differentiation. -/
theorem constantProjection_derivative (a : L) :
    constantProjection (constantDerivative a) = rationalParameter.deriv (constantProjection a) := by
  obtain ⟨c,e,h⟩ : ∃ c e : K, c • (1:L) + e • d = a :=
    ⟨constantsBasis.repr a 0,constantsBasis.repr a 1,constants_decomposition a⟩
  rw [← h]
  simp [constantDerivative_smul,constantDerivative_d]

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # Retraction of the signed affine scalar extension

The normalized trace of the quadratic constants extends to every
K-algebra A. It commutes with every derivation extending d/dz. Applied
to the étale period chart, it therefore gives a horizontal retraction
before taking relative de Rham classes.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open RelativePeriodAlgebra
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter Algebra.TensorProduct.rightAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

private instance constantsEtale5 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

variable (A : Type) [CommRing A] [Algebra K A]

abbrev extendedChart := A ⊗[K] L

/-- The coefficient-of-one retraction on the scalar extension. -/
def scalarRetraction : extendedChart A →ₗ[A] A :=
  ((Algebra.linearMap K A).comp constantProjection).liftBaseChange A

@[simp] theorem scalarRetraction_tmul (a : A) (b : L) :
    scalarRetraction A (a ⊗ₜ[K] b) = a * algebraMap K A (constantProjection b) := by
  rw [scalarRetraction,LinearMap.liftBaseChange_tmul]
  rfl

@[simp] theorem scalarRetraction_left (a : A) :
    scalarRetraction A (algebraMap A (extendedChart A) a) = a := by
  rw [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
    scalarRetraction_tmul,constantProjection_one,map_one,mul_one]

variable (D : Derivation ℤ A A)
    (hD : ∀ c : K, D (algebraMap K A c) = algebraMap K A (rationalParameter.deriv c))

def extendedDerivative : Derivation ℤ (extendedChart A) (extendedChart A) :=
  liftEtale (extendedChart A) D

@[simp] theorem extendedDerivative_left (a : A) :
    extendedDerivative A D (algebraMap A (extendedChart A) a) =
      algebraMap A (extendedChart A) (D a) := liftEtale_algebraMap _ _ _

include hD in
theorem extendedDerivative_right (b : L) :
    extendedDerivative A D (algebraMap L (extendedChart A) b) =
      algebraMap L (extendedChart A) (constantDerivative b) := by
  let u := (extendedDerivative A D).compAlgebraMap L
  let v := (Algebra.linearMap L (extendedChart A)).compDer constantDerivative
  have e : u = v := by
    apply etale_derivation_ext (A := K) L
    intro c
    change extendedDerivative A D (algebraMap L (extendedChart A) (algebraMap K L c)) =
      algebraMap L (extendedChart A) (constantDerivative (algebraMap K L c))
    rw [← IsScalarTower.algebraMap_apply,constantDerivative_scalar,
      ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K A (extendedChart A),extendedDerivative_left,hD,
      ← IsScalarTower.algebraMap_apply]
  exact Derivation.congr_fun e b

include hD in
theorem extendedDerivative_tmul (a : A) (b : L) :
    extendedDerivative A D (a ⊗ₜ[K] b) =
      (D a ⊗ₜ[K] b) + (a ⊗ₜ[K] constantDerivative b) := by
  have h : a ⊗ₜ[K] b =
      algebraMap A (extendedChart A) a * algebraMap L (extendedChart A) b := by
    simp only [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.right_algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,
      mul_one,one_mul]
  rw [h,Derivation.leibniz,extendedDerivative_left,extendedDerivative_right A D hD]
  simp only [smul_eq_mul,Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply,Algebra.TensorProduct.right_algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  exact add_comm _ _

include hD in
/-- The scalar retraction is horizontal for every extension of d/dz. -/
theorem scalarRetraction_derivative (a : extendedChart A) :
    scalarRetraction A (extendedDerivative A D a) = D (scalarRetraction A a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [extendedDerivative_tmul A D hD,map_add,scalarRetraction_tmul,
      scalarRetraction_tmul,scalarRetraction_tmul,constantProjection_derivative,
      Derivation.leibniz,hD]
    simp only [smul_eq_mul]
    ring
  | add a b ha hb => simp only [map_add,ha,hb]

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # A horizontal residue functional after adjoining signed constants

On the scalar extension of the original Dixon period chart, normalized
trace is compatible with both the relative and parameter derivatives.
The resulting functional has exactly the original alternating cubic
as its period, without choosing a geometric component of the signed
hypersurface.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open RelativePeriodAlgebra EtaleCurveDeRham PeriodSubquotient
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter Algebra.TensorProduct.rightAlgebra
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

private instance constantsEtale6 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

abbrev PeriodChart := extendedChart Affine.A

instance periodChart_etale : Algebra.FormallyEtale (Polynomial K) PeriodChart :=
  Algebra.FormallyEtale.comp (Polynomial K) Affine.A PeriodChart

/-- The parameter derivation on the scalar extension is the unique lift
of the original period chart's derivation. -/
theorem periodChart_param :
    param K PeriodChart = extendedDerivative Affine.A (param K Affine.A) := by
  apply etale_derivation_ext (A := Polynomial K) PeriodChart
  intro p
  rw [IsScalarTower.algebraMap_apply (Polynomial K) Affine.A PeriodChart,
    extendedDerivative_left,← IsScalarTower.algebraMap_apply]
  rw [param,liftEtale_algebraMap,param,liftEtale_algebraMap,
    ← IsScalarTower.algebraMap_apply]

theorem periodChart_param_trace (a : PeriodChart) :
    scalarRetraction Affine.A (param K PeriodChart a) =
      param K Affine.A (scalarRetraction Affine.A a) := by
  rw [periodChart_param]
  exact scalarRetraction_derivative Affine.A (param K Affine.A)
    (param_scalar K Affine.A) a

private def extendedFiber : Derivation K PeriodChart PeriodChart :=
  liftEtale PeriodChart (fiber K Affine.A)

private theorem extendedFiber_right (b : L) :
    extendedFiber (algebraMap L PeriodChart b) = 0 := by
  let u := extendedFiber.compAlgebraMap L
  have h : u = 0 := by
    apply etale_derivation_ext (A := K) L
    intro c
    simp only [Derivation.map_algebraMap]
  exact Derivation.congr_fun h b

private theorem periodChart_fiber : fiber K PeriodChart = extendedFiber := by
  apply etale_derivation_ext (A := Polynomial K) PeriodChart
  intro p
  rw [IsScalarTower.algebraMap_apply (Polynomial K) Affine.A PeriodChart]
  change fiber K PeriodChart (algebraMap _ _ (algebraMap _ _ p)) =
    liftEtale PeriodChart (fiber K Affine.A) (algebraMap _ _ (algebraMap _ _ p))
  rw [liftEtale_algebraMap,← IsScalarTower.algebraMap_apply,fiber,liftEtale_algebraMap,
    fiber,liftEtale_algebraMap,← IsScalarTower.algebraMap_apply]

private theorem fiber_tmul (a : Affine.A) (b : L) :
    fiber K PeriodChart (a ⊗ₜ[K] b) = fiber K Affine.A a ⊗ₜ[K] b := by
  have h : a ⊗ₜ[K] b =
      algebraMap Affine.A PeriodChart a * algebraMap L PeriodChart b := by
    simp only [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.right_algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,
      mul_one,one_mul]
  rw [periodChart_fiber,h,Derivation.leibniz,extendedFiber_right,smul_zero,zero_add]
  rw [extendedFiber,liftEtale_algebraMap]
  simp only [smul_eq_mul,Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply,Algebra.TensorProduct.right_algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem periodChart_fiber_trace (a : PeriodChart) :
    scalarRetraction Affine.A (fiber K PeriodChart a) =
      fiber K Affine.A (scalarRetraction Affine.A a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [fiber_tmul,scalarRetraction_tmul,scalarRetraction_tmul,Derivation.leibniz,
      Derivation.map_algebraMap,smul_zero,zero_add,smul_eq_mul,mul_comm]
  | add a b ha hb => simp only [map_add,ha,hb]

/-- Residue followed by normalized trace over the actual quadratic
constant extension. -/
def signedCoefficientPeriod : PeriodChart →ₗ[K] CentralBinomialGeometry.Expansion :=
  Affine.coefficientPeriod.comp ((scalarRetraction Affine.A).restrictScalars K)

theorem signedCoefficientPeriod_horizontal :
    (functionConnection K PeriodChart).Horizontal
      CentralBinomialGeometry.expansionConnection signedCoefficientPeriod := by
  intro a
  change Affine.coefficientPeriod (scalarRetraction Affine.A (param K PeriodChart a)) = _
  rw [periodChart_param_trace]
  exact Affine.coefficientPeriod_horizontal _

theorem signedCoefficientPeriod_factors :
    LinearMap.ker (MiddleDescent.Etale.affineClass PeriodChart) ≤
      LinearMap.ker signedCoefficientPeriod := by
  intro a h
  obtain ⟨b,rfl⟩ := MiddleDescent.Etale.exact_of_zero PeriodChart a h
  change Affine.coefficientPeriod (scalarRetraction Affine.A (fiber K PeriodChart b)) = 0
  rw [periodChart_fiber_trace]
  change FormalResidue.pairing (classOf K Affine.A
    (fiber K Affine.A (scalarRetraction Affine.A b))) = 0
  rw [classOf_fiber,map_zero]

theorem signedCoefficientPeriod_inverseY :
    signedCoefficientPeriod (algebraMap Affine.A PeriodChart Affine.inverseY) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n => (alternating 3 n : ℚ)) := by
  change Affine.coefficientPeriod (scalarRetraction Affine.A
    (algebraMap Affine.A PeriodChart Affine.inverseY)) = _
  rw [scalarRetraction_left]
  exact Affine.coefficientPeriod_inverseY

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # The signed period chart inside the specified compactification

The scalar extension of Dixon's original étale period chart is identified
with the derivative localization of the Weierstrass chart over the
quadratic field. This identifies the chart used by the normalized trace
period with an actual open subscheme of the signed compactification.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory AlgebraicGeometry Polynomial
open FullAffine ProjectiveModel SchemeForms
open scoped TensorProduct KaehlerDifferential
noncomputable section
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

namespace PeriodChartModel

abbrev W := (curve t).toAffine

def chart : StandardEtalePair (Polynomial L) where
  f := W.polynomial
  monic_f := WeierstrassCurve.Affine.monic_polynomial
  g := W.polynomial.derivative
  cond := ⟨1,0,1,by simp⟩

abbrev C := chart.Ring

instance algebraL : Algebra L C :=
  ((algebraMap (Polynomial L) C).comp (Polynomial.C : L →+* Polynomial L)).toAlgebra
instance towerL : IsScalarTower L (Polynomial L) C := IsScalarTower.of_algebraMap_eq' rfl
instance algebraK : Algebra K C := ((algebraMap L C).comp (algebraMap K L)).toAlgebra
instance towerK : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq' rfl
instance polyAlgebra : Algebra (Polynomial K) (Polynomial L) :=
  (Polynomial.mapRingHom (algebraMap K L)).toAlgebra
instance algebraPolyK : Algebra (Polynomial K) C :=
  ((algebraMap (Polynomial L) C).comp (algebraMap (Polynomial K) (Polynomial L))).toAlgebra
instance towerPoly : IsScalarTower (Polynomial K) (Polynomial L) C :=
  IsScalarTower.of_algebraMap_eq' rfl
instance towerKPoly : IsScalarTower K (Polynomial K) C :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (Polynomial L) C (Polynomial.C (algebraMap K L a)) =
      algebraMap (Polynomial L) C ((Polynomial.C a).map (algebraMap K L))
    rw [Polynomial.map_C]

def x : C := algebraMap (Polynomial L) C Polynomial.X
def y : C := chart.X

theorem polyX : algebraMap (Polynomial K) C Polynomial.X = x := by
  change algebraMap (Polynomial L) C (Polynomial.X.map (algebraMap K L)) = _
  rw [Polynomial.map_X]
  rfl

theorem polynomial_map : Affine.chart.f.map (algebraMap (Polynomial K) (Polynomial L)) = chart.f := by
  change Affine.W.polynomial.map (Polynomial.mapRingHom (algebraMap K L)) = W.polynomial
  simp [WeierstrassCurve.Affine.polynomial,curve,Affine.W,W]
  rfl

theorem derivative_map : Affine.chart.g.map (algebraMap (Polynomial K) (Polynomial L)) = chart.g := by
  change Affine.chart.f.derivative.map _ = chart.f.derivative
  rw [← Polynomial.derivative_map,polynomial_map]

theorem original_hasMap : Affine.chart.HasMap y := by
  have h : (Affine.chart.map (algebraMap (Polynomial K) (Polynomial L))).HasMap y := by
    change Polynomial.aeval y (Affine.chart.f.map _) = 0 ∧
      IsUnit (Polynomial.aeval y (Affine.chart.g.map _))
    rw [polynomial_map,derivative_map]
    exact chart.hasMap_X
  simpa only [StandardEtalePair.HasMap,StandardEtalePair.map_f,StandardEtalePair.map_g,
    Polynomial.aeval_map_algebraMap] using h

def fromOriginal : Affine.A →ₐ[Polynomial K] C := Affine.chart.lift y original_hasMap

@[simp] theorem fromOriginal_y : fromOriginal Affine.y = y := Affine.chart.lift_X _ _

@[simp] theorem fromOriginal_x : fromOriginal Affine.x = x := by
  change fromOriginal (algebraMap (Polynomial K) Affine.A Polynomial.X) = _
  rw [fromOriginal.commutes,polyX]

instance scalarPolyL : Algebra (Polynomial L) PeriodChart :=
  (Polynomial.eval₂RingHom (algebraMap L PeriodChart)
    (algebraMap Affine.A PeriodChart Affine.x)).toAlgebra

instance scalarTowerL : IsScalarTower L (Polynomial L) PeriodChart :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap L PeriodChart a = Polynomial.eval₂ (algebraMap L PeriodChart)
      (algebraMap Affine.A PeriodChart Affine.x) (Polynomial.C a)
    rw [Polynomial.eval₂_C]

instance scalarTowerPoly : IsScalarTower (Polynomial K) (Polynomial L) PeriodChart :=
  IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap (Polynomial K) PeriodChart p =
      Polynomial.eval₂ (algebraMap L PeriodChart)
        (algebraMap Affine.A PeriodChart Affine.x) (p.map (algebraMap K L))
    rw [Polynomial.eval₂_map]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.eval₂_C]
      change algebraMap (Polynomial K) PeriodChart (algebraMap K (Polynomial K) a) =
        algebraMap L PeriodChart (algebraMap K L a)
      rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp only [map_add,Polynomial.eval₂_add,hp,hq]
    | monomial n a hp =>
      rw [pow_succ,← mul_assoc,map_mul,Polynomial.eval₂_mul,hp,Polynomial.eval₂_X]
      rfl

instance scalarTowerKPolyL : IsScalarTower K (Polynomial L) PeriodChart :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K PeriodChart a = Polynomial.eval₂ (algebraMap L PeriodChart)
      (algebraMap Affine.A PeriodChart Affine.x) (Polynomial.C (algebraMap K L a))
    rw [Polynomial.eval₂_C,← IsScalarTower.algebraMap_apply]

theorem scalar_hasMap : chart.HasMap (algebraMap Affine.A PeriodChart Affine.y) := by
  have h : (Affine.chart.map (algebraMap (Polynomial K) (Polynomial L))).HasMap
      (algebraMap Affine.A PeriodChart Affine.y) :=
    (Affine.chart.hasMap_X.map
      (IsScalarTower.toAlgHom (Polynomial K) Affine.A PeriodChart)).map_algebraMap
  change Polynomial.aeval _ (Affine.chart.f.map _) = 0 ∧
    IsUnit (Polynomial.aeval _ (Affine.chart.g.map _)) at h
  rw [polynomial_map,derivative_map] at h
  exact h

def toScalar : C →ₐ[Polynomial L] PeriodChart :=
  chart.lift (algebraMap Affine.A PeriodChart Affine.y) scalar_hasMap

@[simp] theorem toScalar_y : toScalar y = algebraMap Affine.A PeriodChart Affine.y :=
  chart.lift_X _ _

@[simp] theorem toScalar_x : toScalar x = algebraMap Affine.A PeriodChart Affine.x := by
  rw [x,toScalar.commutes]
  change Polynomial.eval₂ (algebraMap L PeriodChart)
    (algebraMap Affine.A PeriodChart Affine.x) Polynomial.X = _
  exact Polynomial.eval₂_X _ _

def fromScalarK : PeriodChart →ₐ[K] C :=
  Algebra.TensorProduct.lift (fromOriginal.restrictScalars K)
    (IsScalarTower.toAlgHom K L C) (fun _ _ => Commute.all _ _)

theorem fromScalarK_tmul (a : Affine.A) (b : L) :
    fromScalarK (a ⊗ₜ[K] b) = fromOriginal a * algebraMap L C b := rfl

def fromScalar : PeriodChart →ₐ[L] C where
  __ := fromScalarK.toRingHom
  commutes' b := by
    change fromScalarK (1 ⊗ₜ[K] b) = algebraMap L C b
    rw [fromScalarK_tmul,map_one,one_mul]

@[simp] theorem fromScalar_left (a : Affine.A) :
    fromScalar (algebraMap Affine.A PeriodChart a) = fromOriginal a := by
  change fromScalarK (a ⊗ₜ[K] 1) = _
  rw [fromScalarK_tmul,map_one,mul_one]

def fromScalarPoly : PeriodChart →ₐ[Polynomial L] C where
  __ := fromScalar.toRingHom
  commutes' p := by
    change fromScalar (Polynomial.aeval (algebraMap Affine.A PeriodChart Affine.x) p) = _
    rw [← Polynomial.aeval_algHom_apply,fromScalar_left,fromOriginal_x]
    change Polynomial.aeval (algebraMap (Polynomial L) C Polynomial.X) p = _
    rw [Polynomial.aeval_algebraMap_apply,Polynomial.aeval_X_left_apply]

theorem scalar_original :
    (toScalar.restrictScalars (Polynomial K)).comp fromOriginal =
      IsScalarTower.toAlgHom (Polynomial K) Affine.A PeriodChart := by
  apply Affine.chart.hom_ext
  change toScalar (fromOriginal Affine.y) = _
  rw [fromOriginal_y,toScalar_y]
  rfl

def scalarEquiv : PeriodChart ≃ₐ[L] C := by
  refine AlgEquiv.ofAlgHom fromScalar (toScalar.restrictScalars L) ?_ ?_
  · have h : fromScalarPoly.comp toScalar = AlgHom.id (Polynomial L) C := by
      apply chart.hom_ext
      change fromScalar (toScalar y) = y
      rw [toScalar_y,fromScalar_left,fromOriginal_y]
    exact AlgHom.ext fun a => DFunLike.congr_fun h a
  · apply AlgHom.ext
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      change toScalar (fromScalarK (a ⊗ₜ[K] b)) = a ⊗ₜ[K] b
      rw [fromScalarK_tmul,map_mul]
      have h : toScalar (fromOriginal a) = algebraMap Affine.A PeriodChart a :=
        DFunLike.congr_fun scalar_original a
      have hb : toScalar (algebraMap L C b) = algebraMap L PeriodChart b :=
        (toScalar.restrictScalars L).commutes b
      rw [h,hb]
      simp only [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
        Algebra.TensorProduct.right_algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,one_mul]

theorem coordinates_satisfy :
    FullAffine.equation (algebraMap L C t) x y = 0 := by
  have e := chart.hasMap_X.1
  change Polynomial.aeval y W.polynomial = 0 at e
  simp only [WeierstrassCurve.Affine.polynomial,curve,W,map_sub,map_add,map_mul,
    map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_one,map_zero,one_mul,zero_mul,add_zero] at e
  exact e

def chartEquiv : C ≃ₐ[Polynomial L]
    Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative) :=
  chart.equivAwayAdjoinRoot

theorem pointMap_is_localization :
    (pointMap t x y coordinates_satisfy).toRingHom =
      chartEquiv.symm.toRingHom.comp (algebraMap W.CoordinateRing
        (Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative))) := by
  let R := W.CoordinateRing
  let Q := Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative)
  let ψ := chartEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom (Polynomial L) R Q)
  have h : pointMap t x y coordinates_satisfy = ψ.restrictScalars L := by
    apply point_ext
    · rw [pointMap_x]
      exact (ψ.commutes Polynomial.X).symm
    · rw [pointMap_y]
      change y = chartEquiv.symm (algebraMap R Q (AdjoinRoot.root W.polynomial))
      apply chartEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      change chart.equivAwayAdjoinRoot chart.X =
        algebraMap (AdjoinRoot chart.f) (Localization.Away (AdjoinRoot.mk chart.f chart.g))
          (AdjoinRoot.root chart.f)
      exact chart.lift_X _ ⟨by
        rw [Polynomial.aeval_algebraMap_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero],by
        rw [Polynomial.aeval_algebraMap_apply,AdjoinRoot.aeval_eq]
        exact IsLocalization.Away.algebraMap_isUnit ..⟩
  exact congrArg AlgHom.toRingHom h

def chartInCompletion : Spec (.of C) ⟶ completion :=
  Spec.map (CommRingCat.ofHom (pointMap t x y coordinates_satisfy).toRingHom) ≫
    chartMap t true (parameter_ne_zero d t branch_relation)

instance chartInCompletion_open : IsOpenImmersion chartInCompletion := by
  have := chart_open t true (parameter_ne_zero d t branch_relation)
  unfold chartInCompletion
  rw [pointMap_is_localization,CommRingCat.ofHom_comp,Spec.map_comp]
  have : IsIso (CommRingCat.ofHom chartEquiv.symm.toRingHom) :=
    inferInstanceAs (IsIso chartEquiv.toRingEquiv.toCommRingCatIso.inv)
  infer_instance

end PeriodChartModel

/-- The scalar-extended period chart is an actual open subscheme of the
compactification specified for the signed torus. -/
def signedPeriodChart : Spec (.of PeriodChart) ⟶ completion :=
  Spec.map (CommRingCat.ofHom PeriodChartModel.scalarEquiv.symm.toRingHom) ≫
    PeriodChartModel.chartInCompletion

instance signedPeriodChart_open : IsOpenImmersion signedPeriodChart := by
  have : IsIso (CommRingCat.ofHom PeriodChartModel.scalarEquiv.symm.toRingHom) :=
    inferInstanceAs (IsIso PeriodChartModel.scalarEquiv.toRingEquiv.toCommRingCatIso.inv)
  unfold signedPeriodChart
  infer_instance

end
end BinomialPowerSums.DixonElliptic.SignedTorus


/-! # Minimal realization on the specified signed compactification

The normalized trace period extends from the scalar-extended étale
chart to a global regular differential on the signed compactification
over K = ℚ(z). Its least scalar differential module is consequently
a horizontal subquotient of the actual Katz–Oda connection in degree
one on that compactification. The degree-zero obstruction makes this
degree minimal among all smooth quasi-compact K-schemes.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open SchemeForms FullAffine ProjectiveModel UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient DifferentialBound ParameterCotangent
open scoped KaehlerDifferential
noncomputable section
attribute [local instance] rationalParameter HasDerivedCategory.standard structural_smooth
  Algebra.TensorProduct.rightAlgebra chart_open
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

private instance constantsEtale8 : Algebra.FormallyEtale K L :=
  Algebra.FormallyEtale.of_isSeparable _ _

def signedPeriodPoint : FullAffine.Ring t →ₐ[L] PeriodChart :=
  PeriodChartModel.scalarEquiv.symm.toAlgHom.comp
    (pointMap t PeriodChartModel.x PeriodChartModel.y PeriodChartModel.coordinates_satisfy)

@[simp] theorem signedPeriodPoint_x :
    signedPeriodPoint (FullAffine.x t) = algebraMap Affine.A PeriodChart Affine.x := by
  change PeriodChartModel.toScalar (pointMap t PeriodChartModel.x PeriodChartModel.y
    PeriodChartModel.coordinates_satisfy (FullAffine.x t)) = _
  rw [pointMap_x,PeriodChartModel.toScalar_x]

@[simp] theorem signedPeriodPoint_y :
    signedPeriodPoint (FullAffine.y t) = algebraMap Affine.A PeriodChart Affine.y := by
  change PeriodChartModel.toScalar (pointMap t PeriodChartModel.x PeriodChartModel.y
    PeriodChartModel.coordinates_satisfy (FullAffine.y t)) = _
  rw [pointMap_y,PeriodChartModel.toScalar_y]

theorem signedPeriodPoint_dy :
    signedPeriodPoint (dy (algebraMap L (FullAffine.Ring t) t)
      (FullAffine.x t) (FullAffine.y t)) = algebraMap Affine.A PeriodChart Affine.Y := by
  simp only [dy,map_add,map_mul,map_ofNat,signedPeriodPoint_x,signedPeriodPoint_y,
    AlgHom.commutes,Affine.Y,Affine.t]
  simp only [← IsScalarTower.algebraMap_apply]

theorem signedPeriodChart_eq :
    signedPeriodChart = Spec.map (CommRingCat.ofHom signedPeriodPoint.toRingHom) ≫
      chartMap t true (parameter_ne_zero d t branch_relation) := by
  rw [signedPeriodChart,PeriodChartModel.chartInCompletion,← Category.assoc,← Spec.map_comp]
  rfl

theorem signedPeriodChart_over :
    signedPeriodChart ≫ structuralMap =
      Spec.map (CommRingCat.ofHom (algebraMap K PeriodChart)) := by
  rw [signedPeriodChart_eq,Category.assoc,chart_over_K,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (signedPeriodPoint.restrictScalars K).commutes)

/-- The restriction of the invariant form before passing to classes. -/
theorem signedPeriodPoint_invariant :
    pullOne (signedPeriodPoint.restrictScalars K) invariantOverK =
      algebraMap Affine.A PeriodChart Affine.inverseY •
        D K PeriodChart (algebraMap Affine.A PeriodChart Affine.x) := by
  have h := congrArg (pullOne signedPeriodPoint)
    (invariantForm_coordinates t discriminant_ne).1
  rw [pullOne_smul,pullOne_D,signedPeriodPoint_dy,signedPeriodPoint_x] at h
  have hi : algebraMap Affine.A PeriodChart Affine.inverseY *
      algebraMap Affine.A PeriodChart Affine.Y = 1 := by
    rw [← map_mul,mul_comm,Affine.Y_mul_inverse,map_one]
  have hform : pullOne signedPeriodPoint (invariantForm t discriminant_ne) =
      algebraMap Affine.A PeriodChart Affine.inverseY •
        D L PeriodChart (algebraMap Affine.A PeriodChart Affine.x) := by
    rw [← h,smul_smul,hi,one_smul]
  rw [invariantOverK,UnramifiedForms.pull_equiv_symm,hform,map_smul,
    UnramifiedForms.equiv_symm_D]

theorem properInvariantOverK_periodChart :
    (omegaSheaf structuralMap).obj.map
      (homOfLE (show signedPeriodChart ''ᵁ ⊤ ≤ ⊤ from le_top)).op properInvariantOverK =
      regularize structuralMap (signedPeriodChart ''ᵁ ⊤)
        (pullOne (chartCoordinates structuralMap signedPeriodChart signedPeriodChart_over)
          (algebraMap Affine.A PeriodChart Affine.inverseY •
            D K PeriodChart (EtaleCurveDeRham.x K PeriodChart))) := by
  let f := chartMap t true (parameter_ne_zero d t branch_relation)
  let α := signedPeriodPoint.restrictScalars K
  let a := Spec.map (CommRingCat.ofHom α.toRingHom)
  have hdf : a ≫ f = signedPeriodChart := signedPeriodChart_eq.symm
  let V := signedPeriodChart ''ᵁ ⊤
  let U := chartOpen t (parameter_ne_zero d t branch_relation) true
  have hVU : V ≤ U := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hz
    rw [← hdf]
    exact ⟨a x,trivial,rfl⟩
  let i : V ⟶ U := homOfLE hVU
  let φ := chartCoordinates structuralMap signedPeriodChart signedPeriodChart_over
  have hform : (omegaPresheaf structuralMap).map i.op (chartFormOverK true) =
      pullOne φ (algebraMap Affine.A PeriodChart Affine.inverseY •
        D K PeriodChart (EtaleCurveDeRham.x K PeriodChart)) := by
    change pullOne _ (pullOne (coordinateOverK true) _) = _
    rw [← pullOne_comp,chartCoordinates_restrict structuralMap α f signedPeriodChart
      _ signedPeriodChart_over hdf i,pullOne_comp,signedPeriodPoint_invariant]
    rfl
  let g := chartFormOverK true
  have hres : (omegaSheaf structuralMap).obj.map i.op (regularize structuralMap U g) =
      regularize structuralMap V (pullOne φ
        (algebraMap Affine.A PeriodChart Affine.inverseY •
          D K PeriodChart (EtaleCurveDeRham.x K PeriodChart))) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (regularize_restrict structuralMap i)) g).symm.trans
        (congrArg (fun w => regularize structuralMap V w) hform)
  rw [← hres]
  have h := congrArg ((omegaSheaf structuralMap).obj.map i.op)
    (properInvariantOverK_restrict true)
  erw [← ModuleCat.comp_apply,← Functor.map_comp] at h
  exact h

local notation "F" => (PowerSeries.mk fun n => (alternating 3 n : ℚ))

/-- The least alternating-cubic module occurs in the actual degree-one
Gauss–Manin connection of the specified signed compactification over K. -/
theorem least_in_signed_H1 {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection structuralMap 1) :=
  MiddleDescent.Etale.period_of_regular PeriodChart structuralMap signedPeriodChart
    signedPeriodChart_over (signed_higherForms_zero 2 le_rfl)
    (algebraMap Affine.A PeriodChart Affine.inverseY) properInvariantOverK
    properInvariantOverK_periodChart signedCoefficientPeriod signedCoefficientPeriod_horizontal
    signedCoefficientPeriod_factors signedCoefficientPeriod_inverseY
    DixonElliptic.least_rational_order_two hm hl

/-- The lower bound includes negative cohomological degrees and does
not require the competing smooth scheme to be proper or separated. -/
theorem least_signed_integer_bound {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0)
    {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p] [QuasiCompact p]
    {q : ℤ}
    (h : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p q)) : 1 ≤ q :=
  MiddleDescent.positive_integer_degree p (r := 3) le_rfl (by simp)
    DixonElliptic.least_rational_order_two hm hl h

theorem signed_projective : ProjectiveDegree 1 (gaussManinConnection structuralMap 1) :=
  ⟨completion,structuralMap,structural_smooth,5,closedMap,closedMap_closed,closedMap_over,
    Connection.IsSubquotientOf.refl _⟩

theorem least_signed_projective_minimal {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0) :
    let D := scalarOperatorConnection (differentialCoefficients M)
    ProjectiveDegree (3-2) D ∧ IsLeast {j | SmoothDegree j D} (3-2) := by
  have hp := signed_projective.subquotient (least_in_signed_H1 hm hl)
  refine ⟨hp,hp.smooth,fun _ h => ?_⟩
  exact MiddleDescent.positive_degree (r := 3) (u := fun n => (alternating 3 n : ℚ))
    le_rfl (by simp) DixonElliptic.least_rational_order_two hm hl h

/-- Existence, rank, exact order, the specified compactification and
sharp minimal degree in one unconditional theorem. -/
theorem alternating_three_signed_projective_minimal :
    IsLeast {d | HasRationalOrderAtMost d F} 2 ∧
    ∃ M : Fin (2+1) → K, M (Fin.last 2) = 1 ∧ RationalOperatorAnnihilates M F ∧
      Module.finrank K ((ℕ →₀ K) ⧸
        (differentialRightProduct (differentialCoefficients M)).range) = 2 ∧
      let D := scalarOperatorConnection (differentialCoefficients M)
      D.IsSubquotientOf (gaussManinConnection structuralMap 1) ∧
      ProjectiveDegree (3-2) D ∧ IsLeast {j | SmoothDegree j D} (3-2) := by
  obtain ⟨M,⟨hl,hm⟩,_⟩ := existsUnique_monic_of_least DixonElliptic.least_rational_order_two
  have hn : M (Fin.last 2) ≠ 0 := by rw [hl]; exact one_ne_zero
  exact ⟨DixonElliptic.least_rational_order_two,M,hl,hm,
    finrank_minimalOperatorQuotient DixonElliptic.least_rational_order_two hm hn,
    least_in_signed_H1 hm hn,least_signed_projective_minimal hm hn⟩

end
end BinomialPowerSums.DixonElliptic.SignedTorus
