import BinomialPowerSums.ComparisonPositiveAffine
import BinomialPowerSums.ComparisonPositiveProducts
import BinomialPowerSums.SeedPropagationSeeds
import BinomialPowerSums.MiddleDescentOrder

/-! # Rank-one constituents on affine schemes with a triangular lift

It suffices that each generator of the coordinate algebra be killed by
a product of monic first-order differential operators for one lift of
d/dz. This includes triangular systems with arbitrary rational diagonal
coefficients and does not require a simultaneous ordering of all forms.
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
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open DifferentialBound DifferentialEquation HarmonicPeriods SeedSharp SeedPropagation

abbrev structureMap (A : Type) [CommRing A] [Algebra K A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

/-- A generatorwise condition on the coordinate ring alone. -/
def TriangularLift (A : Type) [CommRing A] [Algebra K A] : Prop :=
  ∃ (P : Derivation ℤ A A) (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
    (s : Set A), Algebra.adjoin K s = ⊤ ∧ ∀ x ∈ s, Split (functions P hP) x

include hP in
theorem triangular_of_eigenvectors (s : Set A) (hs : Algebra.adjoin K s = ⊤)
    (hp : ∀ x ∈ s, ∃ c : K, P x = c • x) : TriangularLift A := by
  refine ⟨P,hP,s,hs,fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := hp x hx
  apply Split.step _ c
  change Split _ (P x - _)
  rw [hc,sub_self]
  exact .zero

private theorem quotient_occurs {U V W : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (B : Connection K U) (D : Connection K V) (E : Connection K W)
    (i : U →ₗ[K] V) (j : V →ₗ[K] W) (hi : B.Horizontal D i) (hj : D.Horizontal E j) :
    (cohomologyConnection B D E i j hi hj).IsSubquotientOf D :=
  ⟨LinearMap.ker j,hj.ker_stable,(boundariesInCycles i j).mkQ,fun _ => rfl,Submodule.mkQ_surjective _⟩

variable [Smooth (structureMap A)]

/-- Every class of the intrinsic Gauss–Manin module is killed by a
product of first-order operators. No finiteness of cohomology is assumed. -/
theorem TriangularLift.cohomology (h : TriangularLift A) (n : ℕ) :
    ∀ x, Split (gaussManinConnection (structureMap A) (n+1 : ℕ)) x := by
  obtain ⟨P,hP,s,hs,hg⟩ := h
  let : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  apply split_subquotient (D := lie P hP (n+1))
  · have he := affineEquiv_horizontal P hP n
    apply (Connection.IsSubquotientOf.of_surjective (affineEquiv A n).toLinearMap
      he (affineEquiv A n).surjective).trans
    exact quotient_occurs (lie P hP n) (lie P hP (n+1)) (lie P hP (n+2)) (d A n)
      (d A (n+1)) (lie_d P hP n) (lie_d P hP (n+1))
  · exact split_forms P hP (split_algebra P hP s hs hg) _

theorem TriangularLift.rank {W : Type} [AddCommGroup W] [Module K W] {G : Connection K W}
    (h : TriangularLift A) (n : ℕ) (hs : G.Simple)
    (hg : G.IsSubquotientOf (gaussManinConnection (structureMap A) (n+1 : ℕ))) :
    Module.finrank K W = 1 := by
  let := hs.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  exact rank_one hs (split_subquotient hg (h.cohomology n) x) hx

variable {r μ j : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 3 ≤ r)
  (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl in
/-- For either seed and any exponent at least three, no degree of the
intrinsic de Rham cohomology of such a smooth affine scheme can realize
its minimal differential module as a subquotient. -/
theorem TriangularLift.excludes (h : TriangularLift A) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (j : ℤ)) := by
  intro hg
  have hr' : 2 ≤ r := by omega
  have hpos := MiddleDescent.positive_degree (r := r) hr hu hμ hM hl
    (j := j) ⟨_,structureMap A,inferInstance,inferInstance,inferInstance,hg⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hs : (scalarOperatorConnection (differentialCoefficients M)).Simple := by
    apply minimal_operator_simple hμ _ hM hl
    rcases Set.mem_insert_iff.mp hu with rfl|h
    · exact ordinary_simple r hr'
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact alternating_simple r hr'
  have h1 : μ = 1 := (finrank_minimalOperatorQuotient hμ hM hl).symm.trans (h.rank n hs hg)
  rcases Set.mem_insert_iff.mp hu with rfl|h
  · have he := hμ.unique (ordinary_least r hr')
    have : 16 ≤ (r+1)^2 := by nlinarith
    omega
  · obtain rfl := Set.mem_singleton_iff.mp h
    have he := hμ.unique (alternating_least r hr')
    have : 8 ≤ r^2 := by nlinarith
    omega

end
end BinomialPowerSums.AffineComparison
