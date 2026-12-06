import BinomialPowerSums.UniversalDeRhamSheaf

/-! # Projection from absolute to relative de Rham forms

For a tower of fields k → K and a K-algebra A, the canonical projection
from k-differentials to K-differentials is functorial in A. It commutes
with the universal de Rham differentials and is onto in every degree.
No smoothness or choice of lift is needed for this map. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace KaehlerDifferential
open ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {k K A B : Type u} [Field k] [Field K] [Algebra k K]
variable [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
variable [CommRing B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
set_option backward.isDefEq.respectTransparency false

/-- The surjection obtained by imposing the equations dc = 0 for c in K. -/
def baseProjection (k K A : Type u) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A] (q : ℕ) :
    (⋀[A]^q Ω[A⁄k]) →ₗ[A] (⋀[A]^q Ω[A⁄K]) :=
  exteriorPower.map q (KaehlerDifferential.map k K A A)

theorem baseProjection_surjective (q : ℕ) :
    Function.Surjective (baseProjection k K A q) :=
  exteriorPower.map_surjective (n := q) (KaehlerDifferential.map_surjective k K A)

/-- The projection on degree-zero exterior powers is bijective. -/
theorem baseProjection_zero_bijective : Function.Bijective (baseProjection k K A 0) := by
  refine ⟨?_, baseProjection_surjective 0⟩
  intro x y h
  apply (exteriorPower.zeroEquiv A Ω[A⁄k]).injective
  have hz := exteriorPower.zeroEquiv_naturality (KaehlerDifferential.map k K A A)
  exact (LinearMap.congr_fun hz x).symm.trans
    ((congrArg (exteriorPower.zeroEquiv A Ω[A⁄K]) h).trans (LinearMap.congr_fun hz y))

/-- A wedge of exact one-forms. -/
abbrev exactWedge (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    {q : ℕ} (v : Fin q → A) := exteriorPower.ιMulti A q (fun i => D k A (v i))

private theorem baseProjection_wedge {q : ℕ} (v : Fin q → A) :
    baseProjection k K A q (exactWedge k v) = exactWedge K v := by
  simp only [baseProjection, exactWedge, exteriorPower.map_apply_ιMulti, Function.comp_def, map_D, Algebra.algebraMap_self_apply]

theorem d_exactWedge (F : Type u) [Field F] {T : Type u} [CommRing T] [Algebra F T]
    {q : ℕ} (a : T) (v : Fin q → T) :
    deRhamDifferential (A := F) q (a • exactWedge F v) = exactWedge F (Fin.cons a v) := by
  simpa only [Fin.cons_zero, Fin.cons_succ] using
    deRhamDifferential_smul_ιMulti_D (A := F) q (Fin.cons a v)

/-- Base projection is a morphism of de Rham complexes over the smaller field. -/
theorem baseProjection_d (q : ℕ) :
    ((baseProjection k K A (q+1)).restrictScalars k).comp (deRhamDifferential (A := k) q) =
      ((deRhamDifferential (A := K) q).restrictScalars k).comp ((baseProjection k K A q).restrictScalars k) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  intro a v
  change baseProjection k K A (q+1) (deRhamDifferential q (a • exactWedge k v)) =
    deRhamDifferential q (baseProjection k K A q (a • exactWedge k v))
  rw [d_exactWedge, baseProjection_wedge, map_smul, baseProjection_wedge, d_exactWedge]

theorem pull_exactWedge (F : Type u) [Field F] {T U : Type u} [CommRing T] [CommRing U]
    [Algebra F T] [Algebra F U] (f : T →ₐ[F] U) {q : ℕ} (a : T) (v : Fin q → T) :
    pullForm f q (a • exactWedge F v) = f a • exactWedge F (f ∘ v) := by
  let : Algebra T U := f.toRingHom.toAlgebra
  let : IsScalarTower F T U := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  change exteriorPullback F T U q (a • exteriorPower.ιMulti T q _) = _
  rw [map_smul, exteriorPullback_wedge, ← IsScalarTower.algebraMap_smul U a]
  simp only [map_D]
  rfl

/-- Base projection commutes with arbitrary maps of K-algebras. -/
theorem baseProjection_natural (f : A →ₐ[K] B) (q : ℕ) :
    ((baseProjection k K B q).restrictScalars k).comp (pullForm (f.restrictScalars k) q) =
      ((pullForm f q).restrictScalars k).comp ((baseProjection k K A q).restrictScalars k) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators
  intro a v
  change baseProjection k K B q (pullForm (f.restrictScalars k) q (a • exactWedge k v)) =
    pullForm f q (baseProjection k K A q (a • exactWedge k v))
  rw [pull_exactWedge, map_smul, baseProjection_wedge, map_smul, baseProjection_wedge, pull_exactWedge]
  rfl

end
end BinomialPowerSums.UniversalExterior
