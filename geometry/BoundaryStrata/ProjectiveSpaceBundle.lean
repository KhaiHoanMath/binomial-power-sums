import BoundaryStrata.ProjectiveEmbedding
import Hironaka.Algebra.SymmetricAlgebra.Lift

/-! # Polynomial projective spaces are projective bundles

The affine embedding bridge works in both directions. A finite polynomial
projective space is projective in the finite quasi-coherent bundle sense,
so an actual finite projective embedding gives `IsProjective`. Together with
`projective_affine_embedding`, this identifies the two notions over an
arbitrary affine base.

This supplies the affine case of the projective-space comparison in
Stacks Project, Section 29.44, https://stacks.math.columbia.edu/tag/01W7.
-/

namespace BinomialPowerSums.ProjectiveEmbedding

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open MvPolynomial ProjectivePolynomialChart
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {R M σ : Type} [CommRing R] [AddCommGroup M] [Module R M]

private theorem basisConCoordinates_degree (b : Basis σ R M) (m : M) :
    b.constr R (X : σ → MvPolynomial σ R) m ∈ Grading σ R 1 := by
  induction b.mem_span m using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i,rfl⟩ := hm
    simpa using isHomogeneous_X R i
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

private def basisPolynomialMap (b : Basis σ R M) :
    SymmetricAlgebra.grading R M →+*ᵍ Grading σ R :=
  SymmetricAlgebra.gradedLift (Grading σ R) (b.constr R X) (basisConCoordinates_degree b)

private theorem basisPolynomialMap_relevant (b : Basis σ R M) :
    HomogeneousIdeal.irrelevant (Grading σ R) ≤
      (HomogeneousIdeal.irrelevant (SymmetricAlgebra.grading R M)).map
        (basisPolynomialMap b) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine (Proj.irrelevant_le_span_range_X σ R).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  have he : basisPolynomialMap b (SymmetricAlgebra.ι R M (b i)) = X i := by
    simp [basisPolynomialMap, SymmetricAlgebra.gradedLift_apply]
  rw [← he]
  apply Ideal.mem_map_of_mem
  apply HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
  simpa only [SymmetricAlgebra.grading, pow_one] using LinearMap.mem_range_self
    (SymmetricAlgebra.ι R M) (b i)

/-- A chosen basis gives a closed immersion of polynomial projective
space into the corresponding symmetric-algebra projective bundle. -/
def basisBundleEmbedding (b : Basis σ R M) :
    projectiveSpace σ R ⟶ affineProjectiveBundle R M :=
  Proj.map (basisPolynomialMap b) (basisPolynomialMap_relevant b)

instance (b : Basis σ R M) : IsClosedImmersion (basisBundleEmbedding b) := by
  apply Proj.isClosedImmersion_map_of_surjective
  let f := SymmetricAlgebra.lift (b.constr R (X : σ → MvPolynomial σ R))
  intro p
  have hp : p ∈ f.range := by
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      apply mul_mem hp
      exact ⟨SymmetricAlgebra.ι R M (b i),by simp [f]⟩
  exact hp

@[reassoc]
theorem basisBundleEmbedding_over (b : Basis σ R M) :
    basisBundleEmbedding b ≫ affineProjectiveBundle.π R M = structureMap σ R := by
  rw [basisBundleEmbedding, affineProjectiveBundle.π, structureMap,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => Subtype.ext ((SymmetricAlgebra.lift (b.constr R X)).commutes r)

/-- Every finite polynomial projective space over a ring is projective
in the finite quasi-coherent projective-bundle sense. -/
theorem polynomial_projective [Finite σ] : IsProjective (structureMap σ R) := by
  let F : (Spec (.of R)).Modules := SheafOfModules.free σ
  let G : F.GeneratingSections := {
    I := σ
    s := F.freeHomEquiv (𝟙 F)
    epi := by simp only [Equiv.symm_apply_apply]; infer_instance }
  have : G.IsFiniteType := ⟨inferInstanceAs (Finite σ)⟩
  have : G.localGeneratorsData.IsFiniteType :=
    ⟨fun _ => ⟨inferInstanceAs (Finite σ)⟩⟩
  have hfin : SheafOfModules.IsFiniteType F := ⟨⟨G.localGeneratorsData,inferInstance⟩⟩
  have hF : F.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).prop_of_iso
      (tildeFinsupp (R := .of R) σ) (by dsimp; infer_instance)
  let e : ModuleCat.of R (σ →₀ R) ≅ (moduleSpecΓFunctor (R := .of R)).obj F :=
    (tilde.toTildeΓNatIso (R := .of R)).app (ModuleCat.of R (σ →₀ R)) ≪≫
      (moduleSpecΓFunctor (R := .of R)).mapIso (tildeFinsupp (R := .of R) σ)
  let : Module R Γ(F, ⊤) :=
    inferInstanceAs (Module R ((moduleSpecΓFunctor (R := .of R)).obj F))
  let bR : Basis σ R Γ(F, ⊤) :=
    (Finsupp.basisSingleOne : Basis σ R (σ →₀ R)).map e.toLinearEquiv
  let b : Basis σ Γ(Spec (.of R), ⊤) Γ(F, ⊤) :=
    bR.mapCoeffs (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
      (fun _ _ => rfl)
  let U : (Spec (.of R)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let c : affineProjectiveBundle Γ(Spec (.of R), ⊤) Γ(F, ⊤) ⟶ F.projectiveBundle :=
    colimit.ι (projectiveBundleGluingData F).functor U
  have : IsIso ((Spec (.of R)).directedAffineCover.f U) := by
    change IsIso (Spec (.of R)).topIso.hom
    infer_instance
  have : IsIso c :=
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
  let : Algebra Γ(Spec (.of R), ⊤) R := (Scheme.ΓSpecIso (.of R)).hom.hom.toAlgebra
  let d := Proj.projMap σ Γ(Spec (.of R), ⊤) R
  have : IsClosedImmersion d := by
    dsimp only [d,Proj.projMap]
    apply Proj.isClosedImmersion_map_of_surjective
    exact MvPolynomial.map_surjective _
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.surjective
  refine ⟨⟨F,hF,hfin,d ≫ basisBundleEmbedding b ≫ c,inferInstance,?_⟩⟩
  rw [Category.assoc, Category.assoc, hc, basisBundleEmbedding_over_assoc]
  change d ≫ Proj.projToSpec σ Γ(Spec (.of R), ⊤) ≫
    Spec.map (Scheme.ΓSpecIso (.of R)).inv = _
  rw [← Category.assoc, Proj.projMap_projToSpec, Category.assoc, ← Spec.map_comp]
  change structureMap σ R ≫
    Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) = _
  rw [Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- A closed finite projective-space embedding over an affine base
supplies projectivity over that original base. -/
theorem projective_of_embedding {X : Scheme} (p : X ⟶ Spec (.of R))
    (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) R) [IsClosedImmersion i]
    (hi : i ≫ structureMap (Option (Fin n)) R = p) : IsProjective p := by
  have : IsProjective (structureMap (Option (Fin n)) R) := polynomial_projective
  rw [← hi]
  exact projective_closed_comp i _

/-- Over any affine base, projectivity is equivalent to the existence
of a single finite polynomial projective-space embedding over that base. -/
theorem projective_affine_iff {X : Scheme} (p : X ⟶ Spec (.of R)) :
    IsProjective p ↔ ∃ (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) R),
      IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) R = p := by
  constructor
  · intro hp
    exact projective_affine_embedding p
  · rintro ⟨n,i,hi,hover⟩
    exact projective_of_embedding p n i hover

end
end BinomialPowerSums.ProjectiveEmbedding
