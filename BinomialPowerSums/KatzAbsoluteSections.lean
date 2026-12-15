import BinomialPowerSums.ComparisonDescentSequence
import BinomialPowerSums.ComparisonPositiveCech
import BinomialPowerSums.DerivedSheafConnection
import BinomialPowerSums.AffineDirectImageCharts
import BinomialPowerSums.SmoothParameterLift

/-!
# Exactness of the Katz–Oda sequence on the cells of an affine cover

The open on which sections are taken can be any open subset of an affine
chart. The lift of the parameter derivation on the chart gives a graded
splitting on its sheaves, which suffices even on non-affine subopens.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open UniversalExterior ParameterCotangent RelativePeriodAlgebra
open AffineRegular AffineCechLifting AffineComparison DivisorialLog.RingComplex
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] HasDerivedCategory.standard rationalParameter relative_iso absolute_iso
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

abbrev KO {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) :=
  katzOdaSequence (SchemeForms.regularAlgebras p)

private abbrev emb := ComplexShape.embeddingUpNat

/-- The underlying sequence, with negative degrees extended by zero. -/
abbrev sequence {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) :=
  (KO p).map (emb.extendFunctor _)

private abbrev ev {X : TopCat.{0}} (V : Opens X) := AffineDirectImage.eval («K» := ℚ) V
private instance {X : TopCat.{0}} (V : Opens X) : (ev V).Additive := ⟨rfl⟩
private instance {X : TopCat.{0}} (V : Opens X) : PreservesFiniteLimits (ev V) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ (ModuleCat ℚ) ⋙
    (evaluation _ _).obj (Opposite.op V)))

variable {A : CommRingCat.{0}}

private theorem affine_exact (g : Spec A ⟶ Spec (.of K)) [Smooth g]
    (V : Opens (PrimeSpectrum.Top A)) (n : ℕ) : Epi ((ev V).map ((KO g).g.f n)) := by
  let φ := Spec.preimage g
  let _ : Algebra K A := φ.hom.toAlgebra
  have : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp <| by
    change φ.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [show Spec.map φ = g from Spec.map_preimage _]
    infer_instance
  have hg : g = Spec.map (CommRingCat.ofHom (algebraMap K A)) := (Spec.map_preimage g).symm
  rw [hg]
  let S := katzOdaSequence (affineAlgebras K A)
  let e := katzOdaSequenceIso (affineAlgebrasIso K A)
  have hS := ShortComplex.shortExact_of_iso e (hg ▸ katzOdaSequence_shortExact g :
    (KO (Spec.map (CommRingCat.ofHom (algebraMap K A)))).ShortExact)
  have hs := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n
  obtain ⟨P,hP⟩ := SmoothParameterLift.exists_derivation K A
  let t : (S.map (HomologicalComplex.eval _ _ n)).Splitting :=
    ShortComplex.Splitting.ofExactOfSection _ hs.exact (sectionLift P hP n)
      (sectionLift_proj P hP n) hs.mono_f
  let L := HomologicalComplex.eval _ (.up ℕ) n ⋙ ev V
  exact (ShortComplex.shortExact_of_iso (L.mapShortComplex.mapIso e.symm)
    (t.map (ev V)).shortExact).epi_g

private theorem affine_principal (g : Spec A ⟶ Spec (.of K)) (n : ℕ) :
    AcyclicOnPrincipalCovers ((KO g).X₃.X n) := by
  let φ := Spec.preimage g
  let _ : Algebra K A := φ.hom.toAlgebra
  have hg : g = Spec.map (CommRingCat.ofHom (algebraMap K A)) := (Spec.map_preimage g).symm
  rw [hg]
  let i := affineAlgebrasIso K A
  let e := relativeOverBaseIso (k := ℚ) (SchemeForms.regularAlgebras
    (Spec.map (CommRingCat.ofHom (algebraMap K A))))
  let a := (HomologicalComplex.eval _ _ n).mapIso e
  let b := (rationalSheaves K A).mapIso
    ((HomologicalComplex.eval _ _ n).mapIso (algebraPresheafComplexIso i))
  apply acyclicOnPrincipalCovers_of_iso (a ≪≫ b).symm
  exact principal_acyclic_restrictRational _ (acyclicOnPrincipalCovers_of_iso
    (sheafExteriorTildeIso n).symm (tilde_acyclic n))

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : Spec A ⟶ X) [IsOpenImmersion j]

/-- No smoothness hypothesis is needed for Čech exactness of the relative
terms on affine charts. -/
theorem principal (n : ℕ) :
    AffineDirectImage.AcyclicOnChart j.base j.isOpenEmbedding ((KO p).X₃.X n) := by
  let e := (HomologicalComplex.eval _ _ n).mapIso (asIso (openRelative j p))
  exact acyclicOnPrincipalCovers_of_iso e.symm (affine_principal (j ≫ p) n)

variable [Smooth p]

private theorem epi_chart (V : Opens (PrimeSpectrum.Top A)) (n : ℕ) :
    Epi ((ev (j ''ᵁ V)).map ((KO p).g.f n)) := by
  let F := ev V
  let f := (j.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℚ)).map ((KO p).g.f n)
  let a := (openAbsolute j p).f n
  let b := (openRelative j p).f n
  let g := (KO (j ≫ p)).g.f n
  have h : a ≫ g = f ≫ b := openAbsolute_proj j p n
  have : IsIso a := (HomologicalComplex.eval _ _ n).map_isIso (openAbsolute j p)
  have : IsIso b := (HomologicalComplex.eval _ _ n).map_isIso (openRelative j p)
  have : Epi (F.map g) := affine_exact (j ≫ p) V n
  have h' : F.map f = F.map a ≫ F.map g ≫ inv (F.map b) := by
    rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  change Epi (F.map f)
  rw [h']
  infer_instance

/-- The exact sequence on the open intersection of an arbitrary open
with an affine chart, for the actual sheaf complexes in integer degrees. -/
theorem sections_exact {U : X.Opens} (hU : IsAffineOpen U) (V : X.Opens) (n : ℤ) :
    (((sequence p).map (HomologicalComplex.eval _ _ n)).map
      (AffineDirectImage.eval («K» := ℚ) (V ⊓ U))).ShortExact := by
  let F := ev (V ⊓ U)
  let S := (sequence p).map (HomologicalComplex.eval _ _ n)
  have hS := (HomologicalComplex.shortExact_iff_degreewise_shortExact (sequence p)).mp
    (HypercohomologyExact.extend_shortExact (katzOdaSequence_shortExact p)) n
  have : Mono S.f := hS.mono_f
  refine ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance)
    (F.map_mono S.f) ?_
  change Epi (F.map ((HomologicalComplex.extendMap (KO p).g emb).f n))
  cases n with
  | negSucc n =>
    have hz := (KO p).X₃.isZero_extend_X emb (Int.negSucc n)
      (fun i => by change (i : ℤ) ≠ _; omega)
    exact ⟨fun _ _ _ => (F.map_isZero hz).eq_of_src _ _⟩
  | ofNat n =>
    let j := hU.fromSpec
    have h := epi_chart p j (j ⁻¹ᵁ V) n
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_comm] at h
    change Epi (F.map ((HomologicalComplex.extendMap (KO p).g emb).f (emb.f n)))
    rw [HomologicalComplex.extendMap_f (KO p).g emb (i := n) rfl, F.map_comp,
      F.map_comp]
    have : Epi (F.map ((KO p).g.f n)) := h
    infer_instance

end
end BinomialPowerSums.KatzAbsolute
