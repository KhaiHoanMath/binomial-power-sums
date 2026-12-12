import BinomialPowerSums.VectorSheafFamily
import BinomialPowerSums.DivisorialHypercohomology
import BinomialPowerSums.HypercohomologyExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Hypercohomology of a finite family of vector sheaf complexes

The projection maps induce the finite product decomposition of
hypercohomology. This uses additivity of each cohomological degree
of the total right derived functor.
-/

namespace BinomialPowerSums.VectorSheafFamily
open CategoryTheory CategoryTheory.Limits DivisorialLog
open HypercohomologyExact
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u}
variable [Finite ι] (F : ι → CochainComplex (AffineDirectImage.Sh K X) ℕ) (q : ℤ)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private abbrev H (K : Type u) [Field K] (X : TopCat.{u}) (q : ℤ) :=
  derivedGroup (DerivedOpenDirectImage.sections K X) q

private instance : (H K X q).Additive := by
  have := isHomological (DerivedOpenDirectImage.sections K X) q
  have : (nonnegativeQ (DerivedOpenDirectImage.Sh K X)).Additive := by
    let C := DerivedOpenDirectImage.Sh K X
    constructor
    intro A B f g
    apply (DerivedCategory.Plus.ι (C := C)).map_injective
    rw [(DerivedCategory.Plus.ι (C := C)).map_add]
    exact (ComplexShape.embeddingUpNat.extendFunctor C ⋙
      HomotopyCategory.quotient C (.up ℤ) ⋙ DerivedCategory.Qh).map_add (f := f) (g := g)
  unfold H derivedGroup
  infer_instance

private def piLimit (V : ι → ModuleCat.{u} K) :
    IsLimit (Fan.mk (ModuleCat.of K (∀ i, V i)) (fun i =>
      ModuleCat.ofHom (LinearMap.proj i : (∀ i, V i) →ₗ[K] V i))) := by
  refine Fan.IsLimit.mk _
    (fun s => ModuleCat.ofHom (LinearMap.pi fun i => (s.proj i).hom : s.pt →ₗ[K] ∀ i, V i))
    (fun _ _ => rfl) ?_
  intro s m h
  ext x
  funext i
  exact ConcreteCategory.congr_hom (h i) x

/-- Finite products commute with hypercohomology. -/
def hypercohomologyPiIso :
    hypercohomology (complex F) q ≅ ModuleCat.of K (∀ i, hypercohomology (F i) q) :=
  (isLimitFanMkObjOfIsLimit (H K X q) F (projection F) (productLimit F)).conePointUniqueUpToIso
    (piLimit (fun i => hypercohomology (F i) q))

/-- The isomorphism is induced by the actual projections of complexes. -/
theorem hypercohomologyPiIso_proj (i : ι) :
    (hypercohomologyPiIso F q).hom ≫ ModuleCat.ofHom
      (LinearMap.proj i : (∀ i, hypercohomology (F i) q) →ₗ[K] hypercohomology (F i) q) =
        (derivedGroup (DerivedOpenDirectImage.sections K X) q).map (projection F i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk i)

end
end BinomialPowerSums.VectorSheafFamily
