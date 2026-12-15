import BinomialPowerSums.ComparisonPositiveDegree
import BinomialPowerSums.ComparisonPositiveStandard
import BinomialPowerSums.ComparisonPositiveTorus

/-! # The pole estimate in a prescribed affine embedding

A single choice of generators over ℚ(z) suffices for the upper estimate.
Conversely, the obstruction from either seed gives a lower estimate for
every affine embedding. This includes the actual ordinary and alternating
polar complements, unconditionally.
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

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius
open DifferentialBound DifferentialEquation HarmonicPeriods SeedSharp SeedPropagation Filter
open scoped Classical
attribute [local instance] baseAlgebra

/-- The size of a form is its degree in the affine coordinates, allowing
rational scalars with p-integral Laurent expansions. -/
def CoordinateBound (t : Finset A) (k : ℕ) : Prop :=
  ∀ (f : Module.Dual K (H A k)) (c N : ℕ),
    ∃ p ≥ N, Nat.Prime p ∧ ∀ y : cycles A k, y.val ∈ coordinateForms p t (c*p) (k+1) →
      Good p (baseMap (f (p^(k+1) • classOf A k y)))

def CoordinateGrowth (t : Finset A) (k q : ℕ) : Prop :=
  ∃ (f : Module.Dual K (H A k)) (c : ℕ),
    ∀ᶠ p in atTop, Nat.Prime p → ∀ b < q, ∃ y : cycles A k,
      y.val ∈ coordinateForms p t (c*p) (k+1) ∧
      ¬ Good p (baseMap (f (p^b • classOf A k y)))

variable {t : Finset A} {k q : ℕ}

theorem eventual_coordinates (ht : Algebra.adjoin K (t : Set A) = ⊤)
    (s : Finset A) (k c : ℕ) :
    ∃ e : ℕ, ∀ᶠ p in atTop, Nat.Prime p → formsAt s (c*p) k ≤ coordinateForms p t (e*p) k := by
  obtain ⟨d,hd⟩ := PolynomialAt.uniform ht s
  refine ⟨d*c+k*d,?_⟩
  filter_upwards [hd] with p hd hp
  let : Fact p.Prime := ⟨hp⟩
  apply coordinateForms_le (hd hp)
  rw [add_mul,Nat.mul_assoc d c]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp.pos) _

theorem CoordinateBound.pole_bound (ht : Algebra.adjoin K (t : Set A) = ⊤)
    (h : CoordinateBound t k) : PoleBound A k := by
  intro f s c N
  obtain ⟨e,he⟩ := eventual_coordinates ht s (k+1) c
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  obtain ⟨p,hp,hpr,hg⟩ := h f e (max m N)
  exact ⟨p,(le_max_right ..).trans hp,hpr,fun y hy =>
    hg y (hm p ((le_max_left ..).trans hp) hpr hy)⟩

theorem PoleGrowth.coordinates (ht : Algebra.adjoin K (t : Set A) = ⊤)
    (h : PoleGrowth A k q) : CoordinateGrowth t k q := by
  obtain ⟨f,s,c,h⟩ := h
  obtain ⟨e,he⟩ := eventual_coordinates ht s (k+1) c
  refine ⟨f,e,?_⟩
  filter_upwards [h,he] with p h he hp b hb
  obtain ⟨y,hy,hg⟩ := h hp b hb
  exact ⟨y,he hp hy,hg⟩

open TorusSeedCohomology

theorem ordinary_coordinate_growth (n : ℕ) {t : Finset (OrdinaryRing (n+1))}
    (ht : Algebra.adjoin K (t : Set (OrdinaryRing (n+1))) = ⊤) :
    CoordinateGrowth t n n :=
  (ordinary_pole_growth n).coordinates ht

theorem alternating_coordinate_growth (n : ℕ) {t : Finset (AlternatingRing (n+1))}
    (ht : Algebra.adjoin K (t : Set (AlternatingRing (n+1))) = ⊤) :
    CoordinateGrowth t n n :=
  (alternating_pole_growth n).coordinates ht

attribute [local instance] standard_smooth

/-- The obstruction for an arbitrary standard smooth chart, in every
fixed affine embedding and without a rank assumption on cohomology. -/
theorem standard_coordinate_growth [Algebra.IsStandardSmooth K A]
    {r μ : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
    (hr : 2 ≤ r)
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
    (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ)))
    (ht : Algebra.adjoin K (t : Set A) = ⊤) : CoordinateGrowth t k (r-2) :=
  (standard_pole_growth hr hu hμ hM hl hsub).coordinates ht

end
end BinomialPowerSums.AffineComparison
