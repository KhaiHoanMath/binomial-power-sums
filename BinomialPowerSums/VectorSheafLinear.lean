import BinomialPowerSums.VectorSheafHypercohomology
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Linearity of hypercohomology

On complexes of injectives, linearity follows by comparison with
the ordinary cohomology of sections. Naturality of multiplication by
a scalar then transports the identity along a quasi-isomorphism into
an injective resolution.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory DerivedOpenDirectImage
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Extend
variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [Abelian C] [Linear R C]
private abbrev emb := ComplexShape.embeddingUpNat

/-- Extension by zero in negative degrees is linear. -/
theorem extendNonnegative_linear : (extendNonnegative C).Linear R where
  map_smul {A B} φ r := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | negSucc n =>
      apply (A.isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega)).eq_of_src
    | ofNat n =>
      change (HomologicalComplex.extendMap (r • φ) emb).f (emb.f n) =
        r • (HomologicalComplex.extendMap φ emb).f (emb.f n)
      rw [HomologicalComplex.extendMap_f (r • φ) emb (i := n) rfl,
        HomologicalComplex.extendMap_f φ emb (i := n) rfl,
        HomologicalComplex.smul_f_apply, Linear.smul_comp, Linear.comp_smul]
end Extend

variable (K : Type u) [Field K] (T : TopCat.{u}) (q : ℤ)

/-- The linear structure on vector sheaves induced from presheaves. -/
instance vectorSheafLinear : Linear K (Sh K T) := Linear.fullSubcategory _

private theorem ordinary_linear : (ordinary K T q).Linear K where
  map_smul φ a :=
    ShortComplex.homologyMap_smul ((HomologicalComplex.shortComplexFunctor _ _ q).map
      (((sections K T).mapHomologicalComplex (.up ℤ)).map φ.hom)) a

private theorem derived_map_smul_id_injective (I : CochainComplex.Plus (Sh K T))
    [∀ n, Injective (I.obj.X n)] (a : K) :
    (derived K T q).map (a • 𝟙 I) = a • 𝟙 _ := by
  have := ordinary_linear K T q
  have := comparison_isIso K T q I
  apply (cancel_epi ((comparison K T q).app I)).mp
  rw [← (comparison K T q).naturality, Functor.map_smul, CategoryTheory.Functor.map_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

/-- Derived sections followed by cohomology are linear in every degree. -/
theorem derived_linear : (derived K T q).Linear K := by
  apply (Functor.linear_iff _ _).mpr
  intro X a
  obtain ⟨n, hn⟩ := X.property
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective X n
  let J := (InjectiveObject.ι (Sh K T)).mapCochainComplexPlus.obj I
  have (n : ℤ) : Injective (J.obj.X n) := (I.obj.X n).property
  have := derived_inverts K T q i hi
  have hc : (a • 𝟙 X) ≫ i = i ≫ (a • 𝟙 J) := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  apply (cancel_mono ((derived K T q).map i)).mp
  rw [← Functor.map_comp, hc, Functor.map_comp, derived_map_smul_id_injective K T q J,
    Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]

/-- Hypercohomology is a linear functor on nonnegative complexes of
sheaves of vector spaces. -/
instance hyperFunctor_linear : (hyperFunctor K T q).Linear K := by
  have := derived_linear K T q
  have := extendNonnegative_linear K (Sh K T)
  exact inferInstanceAs ((extendNonnegative (Sh K T) ⋙ derived K T q).Linear K)

/-- Multiplication by a scalar on a complex induces the same scalar on
its hypercohomology. -/
theorem hyperFunctor_map_smul_id (A : CochainComplex (Sh K T) ℕ) (a : K) :
    (hyperFunctor K T q).map (a • 𝟙 A) = a • 𝟙 _ := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

end
end BinomialPowerSums.VectorSheafScalars
