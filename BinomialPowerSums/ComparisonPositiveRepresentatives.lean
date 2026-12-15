import BinomialPowerSums.ComparisonPositiveForms
import BinomialPowerSums.ComparisonPositiveExclusion

/-! # Integral representatives for the Taylor coefficients of de Rham classes

This applies to the intrinsic Gauss–Manin connection on an actual affine
scheme. In particular, no lattice in cohomology or finiteness theorem on
de Rham cohomology is needed for the representative bound.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra AffineRegular ParameterCotangent
open PeriodSubquotient VectorSheafScalars FaceStratumCech
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open GeometricObstruction.Ramified.Arithmetic

theorem taylor_horizontal {V W : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {D : Connection K V} {G : Connection K W}
    {g : V →ₗ[K] W} (hg : D.Horizontal G g) (x : V) (n : ℕ) :
    g (taylor D x n) = taylor G (g x) n := by
  have h : Function.Semiconj g D.deriv G.deriv := hg
  rw [taylor,taylor,map_smul,h.iterate_right n x]

abbrev cycles (A : Type) [CommRing A] [Algebra K A] (k : ℕ) := LinearMap.ker (d A (k+1))

abbrev H (A : Type) [CommRing A] [Algebra K A] (k : ℕ) :=
  DivisorialLog.hypercohomology (sheafDeRhamComplex (structureMap A)) (k+1 : ℕ)

private def quotientMap {U V W : Type}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (i : U →ₗ[K] V) (j : V →ₗ[K] W) :
    LinearMap.ker j →ₗ[K] LinearCohom i j := (boundariesInCycles i j).mkQ

/-- A global closed form determines a class in hypercohomology. -/
def classOf (A : Type) [CommRing A] [Algebra K A] (k : ℕ) : cycles A k →ₗ[K] H A k :=
  (affineEquiv A k).toLinearMap.comp (quotientMap (d A k) (d A (k+1)))

theorem classOf_surjective (A : Type) [CommRing A] [Algebra K A] (k : ℕ) :
    Function.Surjective (classOf A k) :=
  fun x => by
    obtain ⟨v,rfl⟩ := (affineEquiv A k).surjective x
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨u,rfl⟩

variable [Smooth (structureMap A)]

/-- The growth bound for closed representatives holds uniformly over
all orders of divided differentiation. -/
theorem representative_growth (h : GrowthLift P hP) (k : ℕ) (x : H A k) :
    ∃ (s : Finset A) (c : ℕ), ∀ n, ∃ y : cycles A k,
      y.val ∈ formsAt s (c*(n+1)) (k+1) ∧
      classOf A k y = taylor (gaussManinConnection (structureMap A) (k+1 : ℕ)) x n := by
  let : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  let Z := cycles A k
  let L := lie P hP (k+1)
  let D := L.restrict Z (lie_d P hP (k+1)).ker_stable
  have hz : D.Horizontal L Z.subtype := fun _ => rfl
  have hc : D.Horizontal (gaussManinConnection (structureMap A) (k+1 : ℕ)) (classOf A k) :=
    fun x => affineEquiv_horizontal P hP k (Submodule.Quotient.mk x)
  obtain ⟨u,rfl⟩ := classOf_surjective A k x
  obtain ⟨s,c,ht⟩ := taylor_growth P hP h u.val
  refine ⟨s,c,fun n => ⟨taylor D u n,?_,taylor_horizontal hc u n⟩⟩
  change Z.subtype (taylor D u n) ∈ _
  rw [taylor_horizontal hz]
  exact ht n

end
end BinomialPowerSums.AffineComparison
