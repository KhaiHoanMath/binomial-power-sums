import BinomialPowerSums.VectorSheafLinear

/-! # Hypercohomology and restriction before sheafification

For a complex of presheaves of vector spaces over K, one can restrict
the scalar field before sheafification. The comparison with restriction
of the K-hypercohomology commutes with every morphism of presheaf
complexes, in particular with multiplication by elements of K.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory CategoryTheory.Functor UniversalExterior TopologicalSpace
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (T : TopCat.{u})

abbrev presheafComplex := CochainComplex ((Opens T)ᵒᵖ ⥤ ModuleCat.{u} K) ℕ
private abbrev J := Opens.grothendieckTopology T
private abbrev res := ModuleCat.restrictScalars.{u} (algebraMap k K)
private abbrev restrictP :=
  (whiskeringRight (Opens T)ᵒᵖ (ModuleCat.{u} K) (ModuleCat.{u} k)).obj (res k K)
private abbrev sh := presheafToSheaf (J T) (ModuleCat.{u} K)

/-- Sheafification of nonnegative complexes over K. -/
abbrev sheafifyComplex := (sh K T).mapHomologicalComplex (.up ℕ)

/-- Restrict the scalar field on every presheaf term, then sheafify. -/
abbrev restrictSheafifyComplex :=
  (restrictP k K T ⋙ sh k T).mapHomologicalComplex (.up ℕ)

/-- Restriction of scalars preserves sheafification, term by term. -/
def restrictSheafifyIso :
    restrictSheafifyComplex k K T ≅ sheafifyComplex K T ⋙
      (restrictVectorSheaves.{u,u} k K T).mapHomologicalComplex (.up ℕ) := by
  have : (J T).PreservesSheafification (res k K) := by
    constructor
    intro P Q f h
    change (J T).W (Functor.whiskerRight f (res k K))
    rw [(J T).W_iff_isLocallyBijective] at h ⊢
    exact ⟨⟨fun x y hxy => h.1.equalizerSieve_mem x y hxy⟩,
      ⟨fun y => h.2.imageSieve_mem y⟩⟩
  let e := sheafComposeNatIso (J T) (res k K) (sheafificationAdjunction (J T) (ModuleCat K))
    (sheafificationAdjunction (J T) (ModuleCat k))
  exact NatIso.mapHomologicalComplex e (.up ℕ)

private theorem sheafification_linear : (sh K T).Linear K := by
  apply (Functor.linear_iff _ _).mpr
  intro P a
  apply Sheaf.hom_ext
  change sheafifyMap (J T) (a • 𝟙 P) = a • 𝟙 (sheafify (J T) P)
  apply sheafify_hom_ext (J T) _ _ ((sh K T).obj P).property
  rw [← toSheafify_naturality, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Category.comp_id]

variable (q : ℤ)

/-- Hypercohomology commutes with restriction before sheafification. -/
def presheafHyperRestriction :
    (sheafifyComplex K T ⋙ hyperFunctor K T q) ⋙ res k K ≅
      restrictSheafifyComplex k K T ⋙ hyperFunctor k T q :=
  isoWhiskerLeft (sheafifyComplex K T) (hypercohomologyRestriction k K T q) ≪≫
    isoWhiskerRight (restrictSheafifyIso k K T).symm (hyperFunctor k T q)

/-- Identifying the cohomology groups for a single presheaf complex. -/
abbrev presheafHyperIso (A : presheafComplex K T) :=
  (presheafHyperRestriction k K T q).app A

/-- Multiplication on presheaves induces the actual scalar on K-cohomology. -/
theorem presheafHyperIso_scalar (A : presheafComplex K T) (a : K) :
    (res k K).map (a • 𝟙 ((sheafifyComplex K T ⋙ hyperFunctor K T q).obj A)) ≫
      (presheafHyperIso k K T q A).hom =
    (presheafHyperIso k K T q A).hom ≫
      (hyperFunctor k T q).map ((restrictSheafifyComplex k K T).map (a • 𝟙 A)) := by
  have := sheafification_linear K T
  have hs : (sheafifyComplex K T).map (a • 𝟙 A) =
      a • 𝟙 ((sheafifyComplex K T).obj A) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ((Functor.linear_iff K (sh K T)).mp this) (A.X n) a
  have hm : (sheafifyComplex K T ⋙ hyperFunctor K T q).map (a • 𝟙 A) =
      a • 𝟙 ((sheafifyComplex K T ⋙ hyperFunctor K T q).obj A) := by
    change (hyperFunctor K T q).map ((sheafifyComplex K T).map (a • 𝟙 A)) = _
    erw [hs]
    exact hyperFunctor_map_smul_id K T q ((sheafifyComplex K T).obj A) a
  have hn : (res k K).map ((sheafifyComplex K T ⋙ hyperFunctor K T q).map (a • 𝟙 A)) ≫
      (presheafHyperIso k K T q A).hom =
      (presheafHyperIso k K T q A).hom ≫
        (hyperFunctor k T q).map ((restrictSheafifyComplex k K T).map (a • 𝟙 A)) :=
    (presheafHyperRestriction k K T q).hom.naturality (a • 𝟙 A)
  erw [hm] at hn
  exact hn

end
end BinomialPowerSums.VectorSheafScalars
