import BinomialPowerSums.AffineExteriorSheaf
import BinomialPowerSums.FaceStratumAffineDirectImage
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Smooth.Basic
import BinomialPowerSums.KatzOdaAffineSplitting
import BinomialPowerSums.KatzOdaPresheafIso
import BinomialPowerSums.SmoothParameterLift
import BinomialPowerSums.DerivedOpenDirectImage
import BoundaryStrata.SmoothAffineCompactification
import BoundaryStrata.MiddleDegree
import Hironaka.Scheme.Snc.EmptyFamily

/-! # Smooth affine comparison and degree-sensitive proper realization

Finite-projective differential forms are acyclic on affine charts. Formal smoothness
lifts the parameter derivation, giving degreewise split Katz–Oda sequences and a
horizontal logarithmic comparison. For a smooth integral finite-type affine
algebra, a compactification is constructed and its actual SNC boundary
filtration places every simple de Rham constituent in a smooth proper group
of no larger nonnegative degree. Scheme presentations are identified
horizontally, without a chosen global cotangent frame.

The lower-degree exclusion needed to stay on the ambient compactification is
stated explicitly in `simple_affine_in_ambient_of_minimal`.
-/

/-! ## Affine acyclicity for finite projective differential forms

A finite projective module has a finite dual-basis decomposition of its
identity. The associated sheaf has the same decomposition. Applying scalar
Čech acyclicity to each coordinate and summing the resulting primitives
proves affine acyclicity without a global coframe for the module.
-/

namespace BinomialPowerSums.AffineProjectiveAcyclic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AffineRegular AffineCech AffineCechLifting AffineDirectImage UniversalExterior
noncomputable section
universe u
variable {K A S : Type u} [Field K] [CommRing A] [Algebra K A] [CommRing S]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- Associated module sheaves, retaining the scalar action of the base field. -/
def vectorTilde : ModuleCat A ⥤ (PrimeSpectrum.Top A).Sheaf (ModuleCat K) :=
  tilde.functor (CommRingCat.of A) ⋙ modulesSpecToSheaf ⋙
    sheafCompose (Opens.grothendieckTopology (PrimeSpectrum.Top A))
      (ModuleCat.restrictScalars (algebraMap K A))

private instance vectorTilde_additive : (vectorTilde (K := K) (A := A)).Additive where
  map_add := by
    intro M N f g
    change (sheafCompose (Opens.grothendieckTopology (PrimeSpectrum.Top A))
      (ModuleCat.restrictScalars (algebraMap K A))).map
        ((modulesSpecToSheaf (R := CommRingCat.of A)).map (tilde.map (f+g))) = _
    rw [tilde.map_add]
    rfl

private theorem diff_sum {R : Type u} [CommRing R] (F : VectorSheaf K R)
    {ι : Type u} {J : Type*} (f : ι → R) {n : ℕ} (s : Finset J) (a : J → Row F f n) :
    differential F f (∑ i ∈ s, a i) = ∑ i ∈ s, differential F f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext t
    simp [AffineCechLifting.differential]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, diff_add, ih]

/-- A finite decomposition of the identity through one acyclic sheaf
transfers principal-cover acyclicity to the original sheaf. -/
theorem acyclic_of_finite_identity {R : Type u} [CommRing R]
    {F G : VectorSheaf K R} {J : Type*} [Fintype J]
    (i : J → (F ⟶ G)) (r : J → (G ⟶ F))
    (h : ∑ j, i j ≫ r j = 𝟙 F) (hG : AcyclicOnPrincipalCovers G) :
    AcyclicOnPrincipalCovers F := by
  intro b ι _ f cover n a ha
  have hc (j : J) : differential G f (mapRow f (i j) a) = 0 := by
    rw [← mapRow_differential,ha,mapRow_zero]
  choose z hz using fun j => hG b ι f cover n _ (hc j)
  refine ⟨∑ j, mapRow f (r j) (z j), ?_⟩
  rw [diff_sum]
  simp_rw [← mapRow_differential,hz]
  funext s
  let E : (F ⟶ F) →+ (F.obj.obj (op (chart f s)) →ₗ[K] F.obj.obj (op (chart f s))) :=
    { toFun g := (g.hom.app (op (chart f s))).hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg E h
  rw [map_sum] at he
  have hev := LinearMap.congr_fun he (a s)
  simpa only [E,AddMonoidHom.coe_mk,ZeroHom.coe_mk,LinearMap.sum_apply,
    ObjectProperty.FullSubcategory.comp_hom,ObjectProperty.FullSubcategory.id_hom,
    NatTrans.comp_app,NatTrans.id_app,ModuleCat.hom_comp,ModuleCat.hom_id,
    LinearMap.comp_apply,LinearMap.id_apply,mapRow,Finset.sum_apply] using hev

variable (k : Spec (.of S) ⟶ Spec (.of A)) [IsOpenImmersion k]
private abbrev coeff := (vectorTilde (K := K) (A := A)).obj (ModuleCat.of A A)
private abbrev restrictedCoeff :=
  (k.isOpenEmbedding.sheafPullback (ModuleCat K)).obj (coeff (K := K) (A := A))

private def coords {ι : Type u} (f : ι → S) {n : ℕ}
    (a : Row (restrictedCoeff (K := K) k) f n) : SectionCochain f n :=
  fun s => (k.appIso (chart f s)).hom (a s)

private theorem coords_d {ι : Type u} (f : ι → S) {n : ℕ}
    (a : Row (restrictedCoeff (K := K) k) f n) :
    coords k f (differential (restrictedCoeff (K := K) k) f a) =
      sectionD f (coords k f a) := by
  funext s
  rw [sectionD_zsmul]
  change (k.appIso (chart f s)).hom (∑ i : Fin (n+1), (-1 : ℤ)^i.val • _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg ((-1 : ℤ)^i.val • ·)
  exact CategoryTheory.congr_fun
    (k.appIso_hom_naturality (homOfLE (chart_le_delete f s i)).op) (a (i.removeNth s))

/-- The coefficient sheaf is acyclic on every affine open chart. -/
theorem coefficient_acyclic :
    AcyclicOnChart k.base k.isOpenEmbedding (coeff (K := K) (A := A)) := by
  intro b ι _ f cover n a ha
  have hc : sectionD f (coords k f a) = 0 := by
    rw [← coords_d,ha]
    funext s
    exact map_zero _
  obtain ⟨v,hv⟩ := principal_section_cocycle_is_boundary b f n cover _ hc
  let z : Row (restrictedCoeff (K := K) k) f (n+1) :=
    fun s => (k.appIso (chart f s)).inv (v s)
  have hz : coords k f z = v := by
    funext s
    exact CategoryTheory.congr_fun (k.appIso (chart f s)).inv_hom_id (v s)
  refine ⟨z,funext fun s => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (k.appIso (chart f s)).hom).injective
  exact (congrFun (coords_d k f z) s).trans
    ((congrFun (congrArg (sectionD f) hz) s).trans (congrFun hv s))

private theorem module_identity (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ (n : ℕ) (i : Fin n → (ModuleCat.of A M ⟶ ModuleCat.of A A))
      (r : Fin n → (ModuleCat.of A A ⟶ ModuleCat.of A M)),
      ∑ j, i j ≫ r j = 𝟙 (ModuleCat.of A M) := by
  classical
  obtain ⟨n,f,g,_,_,hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let i (j : Fin n) := ModuleCat.ofHom ((LinearMap.proj j).comp g)
  let r (j : Fin n) := ModuleCat.ofHom (f.comp (LinearMap.single A (fun _ : Fin n => A) j))
  refine ⟨n,i,r,?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.hom_comp,
    LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply]
  change (∑ j, f (Pi.single j (g x j))) = x
  rw [← map_sum,LinearMap.sum_single_apply]
  exact LinearMap.congr_fun hfg x

private instance restrict_additive :
    (k.isOpenEmbedding.sheafPullback (ModuleCat K)).Additive where
  map_add := rfl

/-- Every finite projective module sheaf is acyclic on every affine open
chart. This does not require that the projective module be free. -/
theorem projective_acyclic (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    AcyclicOnChart k.base k.isOpenEmbedding
      ((vectorTilde (K := K) (A := A)).obj (ModuleCat.of A M)) := by
  obtain ⟨n,i,r,h⟩ := module_identity (A := A) M
  let F := vectorTilde (K := K) (A := A) ⋙ k.isOpenEmbedding.sheafPullback (ModuleCat K)
  have : F.Additive := by
    constructor
    intro M N f g
    change (k.isOpenEmbedding.sheafPullback (ModuleCat K)).map
      ((vectorTilde (K := K) (A := A)).map (f+g)) = _
    rw [(vectorTilde (K := K) (A := A)).map_add]
    rfl
  have hh : ∑ j, F.map (i j) ≫ F.map (r j) = 𝟙 (F.obj (ModuleCat.of A M)) := by
    simp only [← F.map_comp,← F.map_sum,h,F.map_id]
  exact acyclic_of_finite_identity (fun j => F.map (i j)) (fun j => F.map (r j))
    hh (coefficient_acyclic k)

open KaehlerDifferential

private theorem exterior_projective [Algebra.Smooth K A] (q : ℕ) :
    Module.Projective A (⋀[A]^q Ω[A⁄K]) := by
  obtain ⟨n,f,g,_,_,h⟩ := Module.Finite.exists_comp_eq_id_of_projective A Ω[A⁄K]
  apply Module.Projective.of_split (exteriorPower.map q g) (exteriorPower.map q f)
  rw [← exteriorPower.map_comp,h,exteriorPower.map_id]

private def exteriorTildeIso (q : ℕ) :
    ((vectorTilde (K := K) (A := A)).obj (ModuleCat.of A (⋀[A]^q Ω[A⁄K]))) ≅
      tildeExterior (K := K) (A := A) q :=
  (sheafCompose (Opens.grothendieckTopology (PrimeSpectrum.Top A))
    (ModuleCat.restrictScalars (algebraMap K A))).mapIso
      ((fullyFaithfulSheafToPresheaf _ _).preimageIso
        (tilde.modulesSpecToSheafIso (R := CommRingCat.of A)
          (ModuleCat.of A (⋀[A]^q Ω[A⁄K]))))

/-- Every actual exterior differential sheaf of a smooth affine variety
satisfies the affine direct-image acyclicity criterion. -/
theorem exterior_acyclic [Algebra.Smooth K A] (q : ℕ) :
    AcyclicOnChart k.base k.isOpenEmbedding (formSheaf (affineAlgebras K A) q) := by
  have := exterior_projective (K := K) (A := A) q
  let e := exteriorTildeIso (K := K) (A := A) q ≪≫ (sheafExteriorTildeIso q).symm
  exact acyclicOnPrincipalCovers_of_iso
    ((k.isOpenEmbedding.sheafPullback (ModuleCat K)).mapIso e) (projective_acyclic k _)

attribute [local instance] HasDerivedCategory.standard

/-- The ordinary direct image of the intrinsic de Rham complex of a
smooth affine variety computes its derived direct image along every affine
morphism. -/
theorem isIso_directImage [Algebra.Smooth K A] {Y : Scheme.{u}}
    (j : Spec (.of A) ⟶ Y) [IsAffineHom j] :
    IsIso (comparison j.base (fromAlgebraPresheaf (affineAlgebras K A))) := by
  let R (i : Y.affineOpens) := Γ(Spec (.of A),j ⁻¹ᵁ i.1)
  let k (i : Y.affineOpens) := (i.2.preimage j).fromSpec
  refine isIso_comparison_of_affine_charts j.base Y.affineOpens Y.isBasis_affineOpens
    (fun i => R i) (fun i => (k i).base) (fun i => (k i).isOpenEmbedding) ?_
    (fromAlgebraPresheaf (affineAlgebras K A)) ?_
  · intro i
    change (k i) ''ᵁ ⊤ = j ⁻¹ᵁ i.1
    exact ((k i).image_top_eq_opensRange).trans (i.2.preimage j).opensRange_fromSpec
  · intro i q
    exact exterior_acyclic (K := K) (k i) q

end
end BinomialPowerSums.AffineProjectiveAcyclic

/-! ## Direct images of Katz–Oda sequences for smooth affine varieties

Formal smoothness lifts the derivation of the parameter field to the whole
affine coordinate algebra. Its action on regular sections splits the
Katz–Oda sequence in each degree. Every additive functor therefore preserves
the short exact sequence, including ordinary direct image along the open
immersion in an actual compactification.
-/

namespace BinomialPowerSums.SmoothAffineKatzOda
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra DerivedOpenDirectImage
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A]
private abbrev T := PrimeSpectrum.Top A
private abbrev V := affineAlgebras K A
private abbrev p := Spec.map (CommRingCat.ofHom (algebraMap K A))

private instance structure_smooth : Smooth (p A) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- The actual affine regular-algebra sequence is short exact. -/
theorem shortExact : (katzOdaSequence (V A)).ShortExact :=
  ShortComplex.shortExact_of_iso (katzOdaSequenceIso (affineAlgebrasIso K A))
    (katzOdaSequence_shortExact (p A))

/-- The formally smooth lifting property gives an actual degreewise
sheaf splitting, without a specified global coordinate frame. -/
def splitting (n : ℕ) :
    ((katzOdaSequence (V A)).map (HomologicalComplex.eval _ _ n)).Splitting := by
  let P := Classical.choose (SmoothParameterLift.exists_derivation K A)
  have hP := Classical.choose_spec (SmoothParameterLift.exists_derivation K A)
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (shortExact A) n
  exact ShortComplex.Splitting.ofExactOfSection _ h.exact
    (sectionLift P hP n) (sectionLift_proj P hP n) h.mono_f

/-- Any additive functor preserves this degreewise split sequence of
sheaf complexes for a smooth affine variety. -/
theorem map_shortExact {D : Type*} [Category* D] [Abelian D]
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (T A) ⥤ D) [F.Additive] :
    ((katzOdaSequence (SchemeForms.regularAlgebras (p A))).map
      (F.mapHomologicalComplex (.up ℕ))).ShortExact := by
  let e := katzOdaSequenceIso (affineAlgebrasIso K A)
  apply ShortComplex.shortExact_of_iso
    ((F.mapHomologicalComplex (.up ℕ)).mapShortComplex.mapIso e.symm)
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ((splitting A n).map F).shortExact

private theorem direct_eq_shortExact {X : Scheme} (j : Spec (.of A) ⟶ X)
    (π : Spec (.of A) ⟶ Spec (.of K)) (hπ : π = p A) :
    ((katzOdaSequence (SchemeForms.regularAlgebras π)).map
      ((direct ℚ j.base).mapHomologicalComplex (.up ℕ))).ShortExact := by
  subst π
  exact map_shortExact A (direct ℚ j.base)

/-- Ordinary direct image preserves the actual Katz–Oda sequence of the
specified affine variety over the original parameter field. -/
theorem direct_shortExact {X : Scheme} (π : X ⟶ Spec (.of K))
    (j : Spec (.of A) ⟶ X) (h : j ≫ π = p A) :
    ((katzOdaSequence (SchemeForms.regularAlgebras (j ≫ π))).map
      ((direct ℚ j.base).mapHomologicalComplex (.up ℕ))).ShortExact :=
  direct_eq_shortExact A j (j ≫ π) h

end
end BinomialPowerSums.SmoothAffineKatzOda

/-! ## Degree-sensitive proper realization from any smooth integral affine variety

Finite-projective affine acyclicity and the formally smooth parameter lift
make the logarithmic comparison horizontal for an arbitrary smooth affine
coordinate algebra. The constructed SNC compactification then gives the
same degree-sensitive residue extraction as for an affine coordinate face.
-/

namespace BinomialPowerSums.SmoothAffineLogComparison
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior SchemeForms
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars VectorSheafImage
open DivisorialLog ParameterCotangent
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A]

private instance structure_smooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

/-- The derived direct-image comparison for the actual structure morphism
of a smooth affine source in a separated scheme over the parameter field. -/
theorem isIso_structure_directImage {X : Scheme} (p : X ⟶ Spec (.of K))
    [IsSeparated p] (j : Spec (.of A) ⟶ X)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    IsIso (AffineDirectImage.comparison j.base (sheafDeRhamComplex (j ≫ p))) := by
  have : IsAffineHom j := IsAffineHom.of_comp j p
  let e := eqToIso (congrArg sheafDeRhamComplex hj) ≪≫
    algebraPresheafComplexIso (affineAlgebrasIso K A)
  let e' : AffineDirectImage.bounded (sheafDeRhamComplex (j ≫ p)) ≅
      AffineDirectImage.bounded (fromAlgebraPresheaf (affineAlgebras K A)) :=
    ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)
  exact (NatTrans.isIso_app_iff_of_iso
    (AffineDirectImage.image («K» := K) j.base).rightDerivedFunctorPlusUnit
    ((HomotopyCategory.Plus.quotient _).mapIso e')).mpr
      (AffineProjectiveAcyclic.isIso_directImage j)

/-- The horizontal logarithmic comparison transfers every Serre property
from the full logarithmic lattice to the actual affine Gauss–Manin group. -/
theorem open_property {X : Scheme} (p : X ⟶ Spec (.of K)) [IsSeparated p]
    (q : ℤ) (i : Spec (.of A) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    [Smooth (i ≫ p)]
    (hU : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p i.opensRange V))
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (hl : P (logConnection p i.opensRange hU q)) :
    P (gaussManinConnection (i ≫ p) q) := by
  have := isIso_structure_directImage A p i hi
  let f := RingComplex.adjointHyperIso i p q hU
  refine hP.equiv (ringConnection p i.opensRange hU q none) _ f.toLinearEquiv
    (RingComplex.open_horizontal i p hU q none (SmoothAffineKatzOda.direct_shortExact A p i hi)) ?_
  let g := ((hyperFunctor K X q).mapIso (RingComplex.fullIso p i.opensRange hU)).toLinearEquiv
  refine hP.equiv _ _ g.symm ?_ hl
  intro x
  apply g.injective
  change g (g.symm ((logConnection p i.opensRange hU q).deriv x)) =
    g ((ringConnection p i.opensRange hU q none).deriv (g.symm x))
  rw [g.apply_symm_apply]
  exact (congrArg (logConnection p i.opensRange hU q).deriv (g.apply_symm_apply x).symm).trans
    (fullIso_horizontal p i.opensRange hU q (g.symm x)).symm

end
end BinomialPowerSums.SmoothAffineLogComparison

namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open CategoryTheory AlgebraicGeometry DivisorialLog ParameterCotangent
open PeriodSubquotient RelativePeriodAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A]
  {X : Scheme} {i : Spec (.of A) ⟶ X} [IsOpenImmersion i] {f : X ⟶ Spec (.of K)}
  (R : ResolvedOpen i f)
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A)))
  {M : Type} [AddCommGroup M] [Module K M] {G : Connection K M}

private instance structure_smooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

include R hi

/-- A simple constituent of the specified smooth affine scheme occurs
in the logarithmic connection on its actual constructed SNC resolution. -/
theorem simple_affine_in_log (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) (q : ℤ))) :
    G.IsSubquotientOf
      (logConnection R.toBase R.boundary.support.compl R.adapted_cover (q : ℤ)) := by
  by_contra hl
  have : IsProper R.toBase := R.proper
  have : Smooth R.toBase := R.smooth
  have hi' := R.openMap_over.trans hi
  have hP := hG.exclusion_serreClosed
  have hU := R.adapted_cover
  rw [← R.openMap_range] at hU
  have hlog : ¬ G.IsSubquotientOf (logConnection R.toBase R.openMap.opensRange hU (q : ℤ)) := by
    revert hU
    rw [R.openMap_range]
    intro hU
    exact hl
  have hn := SmoothAffineLogComparison.open_property A R.toBase (q : ℤ)
    R.openMap hi' hU hP hlog
  have transfer (g : Spec (.of A) ⟶ Spec (.of K)) (hg : Smooth g)
      (he : g = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
      (¬ G.IsSubquotientOf (@gaussManinConnection _ g hg (q : ℤ))) →
        ¬ G.IsSubquotientOf (gaussManinConnection
          (Spec.map (CommRingCat.ofHom (algebraMap K A))) (q : ℤ)) := by
    subst g
    exact id
  exact (transfer (R.openMap ≫ R.toBase) inferInstance hi' hn) hf

/-- The actual affine constituent either lies in the original degree on
the proper model or in the explicitly shifted degree on a boundary stratum. -/
theorem simple_affine_constituent (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) (q : ℤ))) :
    G.IsSubquotientOf (@gaussManinConnection _ R.toBase R.smooth (q : ℤ)) ∨
      ∃ (w : ℕ), w < q ∧ ∃ T : Labels R.boundary.support.genericPoints (w+1),
        G.IsSubquotientOf (@gaussManinConnection _
          ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase)
          (R.smooth_proper_stratum T.1).1 ((q : ℤ)-(w+1:ℕ))) :=
  R.simple_log_constituent q hG (simple_affine_in_log A R hi q hG hf)

/-- Every simple constituent of a smooth affine group has a smooth proper
realization in a nonnegative degree at most its original degree. -/
theorem simple_affine_proper_degree_le (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) (q : ℤ))) :
    ∃ n : ℕ, n ≤ q ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProper p ∧ G.IsSubquotientOf (@gaussManinConnection Y p hs (n : ℤ)) := by
  rcases simple_affine_constituent A R hi q hG hf with
    ha | ⟨w,hw,T,hT⟩
  · exact ⟨q,le_rfl,R.sequence.last,R.toBase,R.smooth,R.proper,ha⟩
  · refine ⟨q-(w+1),by omega,(stratumIdeal R.components T.1).subscheme,
      (stratumIdeal R.components T.1).subschemeι ≫ R.toBase,
      (R.smooth_proper_stratum T.1).1,(R.smooth_proper_stratum T.1).2,?_⟩
    have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
    rw [hd]
    exact hT

/-- If all smaller smooth degrees are excluded, the same degree occurs
on this very proper compactification. The lower-degree exclusion is an
explicit assumption; the residue filtration and compactification are actual. -/
theorem simple_affine_in_ambient_of_minimal (q : ℕ) (hG : G.Simple)
    (hf : G.IsSubquotientOf (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) (q : ℤ)))
    (hmin : ∀ n : ℕ, n < q → ¬ SmoothDegree n G) :
    G.IsSubquotientOf (@gaussManinConnection _ R.toBase R.smooth (q : ℤ)) := by
  rcases simple_affine_constituent A R hi q hG hf with ha | ⟨w,hw,T,hT⟩
  · exact ha
  · have : Smooth ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase) :=
      (R.smooth_proper_stratum T.1).1
    have : IsProper ((stratumIdeal R.components T.1).subschemeι ≫ R.toBase) :=
      (R.smooth_proper_stratum T.1).2
    apply (hmin (q-(w+1)) (by omega)).elim
    refine ⟨(stratumIdeal R.components T.1).subscheme,
      (stratumIdeal R.components T.1).subschemeι ≫ R.toBase,
      inferInstance,inferInstance,inferInstance,?_⟩
    have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
    rw [hd]
    exact hT

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen

namespace BinomialPowerSums.BoundaryResolution
open CategoryTheory AlgebraicGeometry ParameterCotangent PeriodSubquotient RelativePeriodAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false

/-- The proper realization and its bound are unconditional for every
smooth integral finite-type affine coordinate algebra. -/
theorem smooth_affine_simple_proper_degree_le (A : Type) [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] [Algebra.FiniteType K A] [IsDomain A]
    {M : Type} [AddCommGroup M] [Module K M] {G : Connection K M}
    (q : ℕ) (hG : G.Simple)
    (hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    (hf : G.IsSubquotientOf (@gaussManinConnection _
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) hs (q : ℤ))) :
    ∃ n : ℕ, n ≤ q ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hY : Smooth p),
      IsProper p ∧ G.IsSubquotientOf (@gaussManinConnection Y p hY (n : ℤ)) := by
  let C := affineCompactification (k := K) A
  exact ResolvedOpen.simple_affine_proper_degree_le A C.resolution C.over_base q hG hf

end
end BinomialPowerSums.BoundaryResolution

/-! ## Horizontal invariance under an affine scheme presentation

An isomorphic affine chart identifies the actual sheaf de Rham groups and
Katz–Oda connections. The empty boundary is an SNC boundary on every
smooth scheme, so the required adapted cover is constructed from smoothness.
-/

namespace BinomialPowerSums.SmoothAffineIso
open CategoryTheory AlgebraicGeometry Scheme TopologicalSpace UniversalExterior SchemeForms
open RelativePeriodAlgebra PeriodSubquotient ParameterCotangent VectorSheafScalars
open DivisorialLog BoundaryResolution
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- A smooth scheme has adapted affine charts for its empty boundary. -/
theorem smooth_top_cover {X : Scheme} (p : X ⟶ Spec (.of K)) [Smooth p] (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p ⊤ V) := by
  let E := DivisorFamily.empty X
  obtain ⟨C⟩ := exists_sncChartAt p E (isSnc_empty_of_smooth p) x
  let η : E.ι → X := fun i => i.elim
  have he : E.component = reducedComponent η := by
    funext i
    exact i.elim
  rw [he] at C
  exact ⟨C.ambient.1.ι ''ᵁ C.U.1,⟨⟨x,C.mem_ambient⟩,C.mem,rfl⟩,
    ⟨(C.labeled ⊤ (fun _ => by
      constructor
      · intro _ i; exact i.elim
      · intro _; trivial)).toAdapted⟩⟩

private theorem regularHom_isIso_of_top {X : TopCat.{0}}
    (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X) (hU : U=⊤) (b : Option ℕ) :
    IsIso (RingComplex.regularHom R U b) := by
  have hi (n : ℕ) : IsIso (RingComplex.regular R U b n) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro V
    exact RingComplex.regular_isIso_app R U b (hU ▸ le_top) n
  have hn (n : ℕ) : IsIso ((RingComplex.regularHom R U b).f n) := by
    change IsIso (GeneratedFormSheaf.sheafify.map (RingComplex.regular R U b n))
    have := hi n
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

variable (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A]
  {X : Scheme} (p : X ⟶ Spec (.of K)) [Smooth p] [IsSeparated p]
  (i : Spec (.of A) ⟶ X) [IsIso i]
  (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)))

omit [Algebra K A] [Algebra.Smooth K A] [IsSeparated p] in
private theorem cover (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p i.opensRange V) := by
  rw [i.opensRange_of_isIso]
  exact smooth_top_cover p x

/-- Intrinsic cohomology of an isomorphic affine presentation. -/
def hyperIso (q : ℤ) :
    hypercohomology (sheafDeRhamComplex p) q ≅
      hypercohomology (sheafDeRhamComplex (i ≫ p)) q := by
  have := SmoothAffineLogComparison.isIso_structure_directImage A p i hi
  have := regularHom_isIso_of_top (regularAlgebras p) i.opensRange i.opensRange_of_isIso none
  exact ((hyperFunctor K X q).mapIso
    (asIso (RingComplex.regularHom (regularAlgebras p) i.opensRange none))) ≪≫
      RingComplex.adjointHyperIso i p q (cover A p i)

/-- The scheme-presentation isomorphism respects the genuine parameter
connection, in every integer cohomological degree. -/
theorem hyperIso_horizontal (q : ℤ) :
    (gaussManinConnection p q).Horizontal (gaussManinConnection (i ≫ p) q)
      (hyperIso A p i hi q).hom.hom := by
  have h₀ := RingComplex.regular_horizontal (regularAlgebras p) i.opensRange none
    (katzOdaSequence_shortExact p) (RingComplex.sequence_shortExact p i.opensRange none (cover A p i)) q
  have h₁ := RingComplex.open_horizontal i p (cover A p i) q none
    (SmoothAffineKatzOda.direct_shortExact A p i hi)
  intro x
  exact (congrArg _ (h₀ x)).trans (h₁ _)

include hi in
/-- A Serre property passes from the affine coordinates to the isomorphic
scheme presentation. -/
theorem property (q : ℤ) {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (gaussManinConnection (i ≫ p) q)) : P (gaussManinConnection p q) := by
  let e := (hyperIso A p i hi q).toLinearEquiv
  apply hP.equiv _ _ e.symm _ h
  intro y
  apply e.injective
  change e (e.symm ((gaussManinConnection (i ≫ p) q).deriv y)) =
    e ((gaussManinConnection p q).deriv (e.symm y))
  rw [e.apply_symm_apply]
  exact ((hyperIso_horizontal A p i hi q (e.symm y)).trans
    (congrArg _ (e.apply_symm_apply y))).symm

include hi in
/-- Simple differential constituents survive passage to actual affine
coordinate rings, with the same degree and parameter connection. -/
theorem simple_constituent (q : ℤ) {M : Type} [AddCommGroup M] [Module K M]
    {G : Connection K M} (hG : G.Simple)
    (hf : G.IsSubquotientOf (gaussManinConnection p q)) :
    G.IsSubquotientOf (gaussManinConnection (i ≫ p) q) := by
  by_contra hn
  exact (property A p i hi q hG.exclusion_serreClosed hn) hf

end
end BinomialPowerSums.SmoothAffineIso
