import BinomialPowerSums.ProjectivePolynomialSpace
import Hironaka.Scheme.ProjectiveBundle.Proper
import Hironaka.Algebra.Proj.BaseChange
import Mathlib.RingTheory.Localization.Finiteness

/-! # Finite projective embeddings over an affine base

The projective bundle of a finitely generated module has a closed immersion
in a finite polynomial projective space. We construct the graded polynomial
surjection and keep its structural-map identity explicit.
-/

namespace BinomialPowerSums.ProjectiveEmbedding

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial ProjectivePolynomialChart
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {R M σ : Type} [CommRing R] [AddCommGroup M] [Module R M]

private def polynomialMap (s : σ → M) :
    Grading σ R →+*ᵍ SymmetricAlgebra.grading R M where
  toRingHom := (aeval (fun i => SymmetricAlgebra.ι R M (s i))).toRingHom
  map_mem {n p} hp := by
    let f := aeval (R := R) (fun i => SymmetricAlgebra.ι R M (s i))
    have h : (Grading σ R 1).map f.toLinearMap ≤ SymmetricAlgebra.grading R M 1 := by
      change (homogeneousSubmodule σ R 1).map f.toLinearMap ≤ _
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i,rfl⟩, rfl⟩
      simp only [f, AlgHom.toLinearMap_apply, aeval_X]
      rw [SymmetricAlgebra.grading, pow_one]
      exact LinearMap.mem_range_self _ _
    have hp' : f p ∈ (Grading σ R n).map f.toLinearMap := ⟨p,hp,rfl⟩
    change f p ∈ (homogeneousSubmodule σ R n).map f.toLinearMap at hp'
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow] at hp'
    change f p ∈ SymmetricAlgebra.grading R M n
    simpa only [SymmetricAlgebra.grading, pow_one] using (pow_le_pow_left' h n) hp'

private theorem polynomialMap_surjective (s : σ → M)
    (hs : Submodule.span R (Set.range s) = ⊤) :
    Function.Surjective (polynomialMap (R := R) s) := by
  let f := aeval (R := R) (fun i => SymmetricAlgebra.ι R M (s i))
  have hι : ∀ m : M, SymmetricAlgebra.ι R M m ∈ f.range := by
    intro m
    have hm : m ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i,rfl⟩ := hm
      exact ⟨X i, aeval_X _ i⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [LinearMap.map_smul]; exact Subalgebra.smul_mem _ hx a
  intro a
  have ha : a ∈ f.range := by
    induction a using SymmetricAlgebra.induction (R := R) (M := M) with
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | ι m => exact hι m
    | mul a b ha hb => exact mul_mem ha hb
    | add a b ha hb => exact add_mem ha hb
  exact ha

private theorem polynomialMap_relevant (s : σ → M)
    (hs : Submodule.span R (Set.range s) = ⊤) :
    HomogeneousIdeal.irrelevant (SymmetricAlgebra.grading R M) ≤
      (HomogeneousIdeal.irrelevant (Grading σ R)).map (polynomialMap s) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine SymmetricAlgebra.irrelevant_le_span_ι.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨m,rfl⟩
  have hm : m ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i,rfl⟩ := hm
    have he : polynomialMap s (X i) = SymmetricAlgebra.ι R M (s i) := aeval_X _ i
    rw [← he]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (isHomogeneous_X R i))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hx

/-- The closed immersion defined by a generating family of a module. -/
def moduleEmbedding (s : σ → M) (hs : Submodule.span R (Set.range s) = ⊤) :
    affineProjectiveBundle R M ⟶ projectiveSpace σ R :=
  Proj.map (polynomialMap s) (polynomialMap_relevant s hs)

instance (s : σ → M) (hs : Submodule.span R (Set.range s) = ⊤) :
    IsClosedImmersion (moduleEmbedding s hs) :=
  Proj.isClosedImmersion_map_of_surjective _ _ (polynomialMap_surjective s hs)

@[reassoc]
theorem moduleEmbedding_over (s : σ → M) (hs : Submodule.span R (Set.range s) = ⊤) :
    moduleEmbedding s hs ≫ structureMap σ R = affineProjectiveBundle.π R M := by
  rw [moduleEmbedding, structureMap, affineProjectiveBundle.π, Proj.map_toSpecZero_assoc,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => Subtype.ext (aeval_C _ r)

/-- A finitely generated module has an actual closed projective embedding
over its original coefficient ring. The extra coordinate handles the zero
module uniformly. -/
theorem finite_module_embedding [Module.Finite R M] :
    ∃ (n : ℕ) (i : affineProjectiveBundle R M ⟶ projectiveSpace (Option (Fin n)) R),
      IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) R =
        affineProjectiveBundle.π R M := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let t : Option (Fin n) → M := fun i => i.elim 0 s
  have ht : Submodule.span R (Set.range t) = ⊤ := by
    apply top_le_iff.mp
    rw [← hs]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨some i,rfl⟩
  exact ⟨n,moduleEmbedding t ht,inferInstance,moduleEmbedding_over t ht⟩

/-- Finite generation of sections of a quasi-coherent sheaf persists on
smaller affine opens. -/
theorem finite_sections_restrict {X : Scheme} (F : X.Modules) [F.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ V)
    [Module.Finite Γ(X, V) Γ(F, V)] : Module.Finite Γ(X, U) Γ(F, U) := by
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  let := Module.compHom Γ(F, U) (X.presheaf.map (homOfLE h).op).hom
  let : IsScalarTower Γ(X, V) Γ(X, U) Γ(F, U) := IsScalarTower.of_compHom _ _ _
  exact Module.Finite.equiv (F.isBaseChange_resₗ hU hV h).equiv

/-- A finite-type quasi-coherent sheaf has a finitely generated module of
sections on every affine open. The proof descends finite generation from
principal-open localizations whose defining sections generate the unit ideal. -/
theorem affine_finite_sections {X : Scheme} (F : X.Modules) [F.IsQuasicoherent]
    [SheafOfModules.IsFiniteType F] {V : X.Opens} (hV : IsAffineOpen V) :
    Module.Finite Γ(X, V) Γ(F, V) := by
  let s : Set Γ(X, V) :=
    {r | Module.Finite Γ(X, X.basicOpen r) Γ(F, X.basicOpen r)}
  have hspan : Ideal.span s = ⊤ := by
    apply hV.iSup_basicOpen_eq_self_iff.mp
    apply le_antisymm (iSup_le fun r => X.basicOpen_le _)
    intro x hxV
    obtain ⟨U,hU,hxU,hfin⟩ := F.exists_isAffineOpen_finite_sections x
    obtain ⟨r,hr,hxr⟩ := hV.exists_basicOpen_le ⟨x,hxU⟩ hxV
    have hrfin : Module.Finite Γ(X, X.basicOpen r) Γ(F, X.basicOpen r) :=
      finite_sections_restrict F (hV.basicOpen r) hU hr
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r,hrfin⟩,hxr⟩
  let P : s → Type := fun r => Γ(F, X.basicOpen (r : Γ(X, V)))
  let S : s → Type := fun r => Γ(X, X.basicOpen (r : Γ(X, V)))
  let (r : s) : CommRing (S r) := inferInstanceAs (CommRing Γ(X, X.basicOpen (r : Γ(X, V))))
  let (r : s) : Algebra Γ(X, V) (S r) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (r : Γ(X, V)))).op).hom.toAlgebra
  let (r : s) : Module Γ(X, V) (P r) :=
    Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le (r : Γ(X, V)))).op).hom
  let (r : s) : Module (S r) (P r) := inferInstanceAs
    (Module Γ(X, X.basicOpen (r : Γ(X, V))) Γ(F, X.basicOpen (r : Γ(X, V))))
  let (r : s) : IsScalarTower Γ(X, V) (S r) (P r) := IsScalarTower.of_compHom _ _ _
  let g (r : s) : Γ(F, V) →ₗ[Γ(X, V)] P r := F.resₗ (X.basicOpen_le (r : Γ(X, V)))
  have (r : s) : IsLocalization.Away r.val (S r) := hV.isLocalization_basicOpen r
  have (r : s) : IsLocalizedModule.Away r.val (g r) := F.isLocalizedModule_resₗ_basicOpen hV r
  exact Module.Finite.of_localizationSpan' s hspan (Rₚ := S) g (fun r => r.2)

/-- A quasi-coherent projective bundle over an affine base has an actual
finite projective-space embedding whenever its module of global sections is
finitely generated. -/
theorem affine_bundle_embedding (F : (Spec (.of R)).Modules) [F.IsQuasicoherent]
    [Module.Finite Γ(Spec (.of R), ⊤) Γ(F, ⊤)] :
    ∃ (n : ℕ) (i : F.projectiveBundle ⟶ projectiveSpace (Option (Fin n)) R),
      IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) R = F.projectiveBundleπ := by
  let U : (Spec (.of R)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let c : affineProjectiveBundle Γ(Spec (.of R), ⊤) Γ(F, ⊤) ⟶ F.projectiveBundle :=
    colimit.ι (projectiveBundleGluingData F).functor U
  have : IsIso ((Spec (.of R)).directedAffineCover.f U) := by
    change IsIso (Spec (.of R)).topIso.hom
    infer_instance
  have hciso : IsIso c :=
    ((projectiveBundleGluingData F).isPullback_natTrans_ι_toBase U).isIso_snd_of_isIso
  have hc : c ≫ F.projectiveBundleπ =
      affineProjectiveBundle.π Γ(Spec (.of R), ⊤) Γ(F, ⊤) ≫
        Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    rw [Scheme.Modules.projectiveBundleπ, Scheme.Cover.RelativeGluingData.ι_toBase]
    change (affineProjectiveBundle.π _ _ ≫ (isAffineOpen_top _).isoSpec.inv) ≫
      (⊤ : (Spec (.of R)).Opens).ι = _
    rw [Category.assoc]
    change affineProjectiveBundle.π _ _ ≫ (isAffineOpen_top _).fromSpec = _
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  obtain ⟨n,j,hj,hjover⟩ := finite_module_embedding (R := Γ(Spec (.of R), ⊤)) (M := Γ(F, ⊤))
  let : Algebra R Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom.toAlgebra
  let b := Proj.projMap (Option (Fin n)) R Γ(Spec (.of R), ⊤)
  have hb : IsClosedImmersion b := by
    dsimp only [b, Proj.projMap]
    apply Proj.isClosedImmersion_map_of_surjective
    exact MvPolynomial.map_surjective _
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.surjective
  refine ⟨n,inv c ≫ j ≫ b,inferInstance,?_⟩
  change (inv c ≫ j ≫ b) ≫ Proj.projToSpec (Option (Fin n)) R = _
  dsimp only [b]
  rw [Category.assoc, Category.assoc, Proj.projMap_projToSpec]
  change inv c ≫ j ≫ structureMap (Option (Fin n)) Γ(Spec (.of R), ⊤) ≫
    Spec.map (Scheme.ΓSpecIso (.of R)).inv = _
  rw [← Category.assoc j, hjover, ← hc, IsIso.inv_hom_id_assoc]

/-- On the spectrum of a field, the finite-type condition on a
quasi-coherent sheaf gives finite generation of its global sections. -/
theorem field_finite_sections (k : Type) [Field k] (F : (Spec (.of k)).Modules)
    [F.IsQuasicoherent] [SheafOfModules.IsFiniteType F] :
    Module.Finite Γ(Spec (.of k), ⊤) Γ(F, ⊤) := by
  let x : Spec (.of k) := ⟨⊥,Ideal.isPrime_bot⟩
  obtain ⟨U,hU,hx,hfin⟩ := F.exists_isAffineOpen_finite_sections x
  have he : U = ⊤ := by
    apply top_unique
    intro y _
    rwa [Subsingleton.elim y x]
  subst U
  exact hfin

/-- Over a field, Grothendieck projectivity supplies the actual closed
immersion into a finite polynomial projective space. -/
theorem projective_field_embedding (k : Type) [Field k]
    {X : Scheme} (p : X ⟶ Spec (.of k)) [hp : IsProjective p] :
    ∃ (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) k),
      IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) k = p := by
  obtain ⟨F,hF,hfin,i,hi,hp⟩ := hp.exists_isClosedImmersion
  have := field_finite_sections k F
  obtain ⟨n,j,hj,hjover⟩ := affine_bundle_embedding F
  exact ⟨n,i ≫ j,inferInstance,by rw [Category.assoc,hjover,hp]⟩

/-- Over an arbitrary affine base, Grothendieck projectivity gives a
closed immersion into finite-dimensional projective space over that same
ring, not merely local projective embeddings. -/
theorem projective_affine_embedding {X : Scheme} (p : X ⟶ Spec (.of R)) [hp : IsProjective p] :
    ∃ (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) R),
      IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) R = p := by
  obtain ⟨F,hF,hfin,i,hi,hp⟩ := hp.exists_isClosedImmersion
  have := affine_finite_sections F (isAffineOpen_top _)
  obtain ⟨n,j,hj,hjover⟩ := affine_bundle_embedding F
  exact ⟨n,i ≫ j,inferInstance,by rw [Category.assoc,hjover,hp]⟩

/-- A closed subscheme of a projective morphism is projective over the
same base. This uses the actual projective-bundle factorization. -/
theorem projective_closed_comp {X Y Z : Scheme} (i : X ⟶ Y) [IsClosedImmersion i]
    (p : Y ⟶ Z) [hp : IsProjective p] : IsProjective (i ≫ p) := by
  obtain ⟨F,hF,hfin,j,hj,hp⟩ := hp.exists_isClosedImmersion
  exact ⟨⟨F,hF,hfin,i ≫ j,inferInstance,by rw [Category.assoc,hp]⟩⟩

end
end BinomialPowerSums.ProjectiveEmbedding
