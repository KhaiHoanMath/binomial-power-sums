import BinomialPowerSums.ComparisonPositiveDetection

/-! # Denominator growth of classes of forms of linearly growing degree

A smooth affine scheme with a growth lift carrying either seed
has a fixed linear functional on de Rham cohomology whose values on
integral forms of degree O(p) have a p-denominator at least p^(r−2)
for all sufficiently large primes p. This statement on the coordinate
algebra and closed forms makes no reference to the connection, to its
Taylor coefficients or to any choice of lattice in cohomology.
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

/-- A lower bound on the p-denominators of classes in degree k+1.
The same functional, generators and slope work for all large primes. -/
def PoleGrowth (A : Type) [CommRing A] [Algebra K A] (k q : ℕ) : Prop :=
  ∃ (f : Module.Dual K (H A k)) (s : Finset A) (c : ℕ),
    ∀ᶠ p in atTop, Nat.Prime p → ∀ b < q, ∃ y : cycles A k,
      y.val ∈ formsAt s (c*p) (k+1) ∧
      ¬ Good p (baseMap (f (p^b • classOf A k y)))

/-- The geometric estimate one would need to bound the degree.
Each functional and each filtration bound can use different primes. -/
def PoleBound (A : Type) [CommRing A] [Algebra K A] (k : ℕ) : Prop :=
  ∀ (f : Module.Dual K (H A k)) (s : Finset A) (c N : ℕ),
    ∃ p ≥ N, Nat.Prime p ∧ ∀ y : cycles A k, y.val ∈ formsAt s (c*p) (k+1) →
      Good p (baseMap (f (p^(k+1) • classOf A k y)))

theorem PoleGrowth.le {k q : ℕ} (hg : PoleGrowth A k q) (h : PoleBound A k) : q ≤ k+1 := by
  by_contra! hlt
  obtain ⟨f,s,c,hg⟩ := hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  obtain ⟨p,hp,hpr,ht⟩ := h f s c N
  obtain ⟨y,hy,hbad⟩ := hN p hp hpr (k+1) hlt
  exact hbad (ht y hy)

variable [Smooth (structureMap A)]

theorem pole_growth_of_detects (h : GrowthLift P hP) {k q : ℕ}
    {f : Module.Dual K (H A k)}
    (hf : Detects (gaussManinConnection (structureMap A) (k+1 : ℕ)) f q) :
    PoleGrowth A k q := by
  obtain ⟨s,ht⟩ := hf
  choose t c hc using fun x : s => representative_growth P hP h k x.val
  let C := Finset.univ.sup c
  refine ⟨f,Finset.univ.biUnion t,C*(q+1),?_⟩
  filter_upwards [ht] with p ht hp b hb
  obtain ⟨x,hx,hbad⟩ := ht hp b hb
  let i : s := ⟨x,hx⟩
  obtain ⟨y,hy,he⟩ := hc i ((b+1)*p)
  have hle : c i * ((b+1)*p+1) ≤ C*(q+1)*p := by
    rw [Nat.mul_assoc C]
    exact Nat.mul_le_mul (Finset.le_sup (f := c) (Finset.mem_univ i))
      (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hp.pos))
  have hsub : t i ⊆ Finset.univ.biUnion t := fun _ hy =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hy⟩
  refine ⟨y,formsAt_mono hsub hle hy,?_⟩
  rw [he]
  exact hbad

variable {r μ k : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 2 ≤ r)
  (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

theorem seed_pole_growth (h : GrowthLift P hP)
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ))) :
    PoleGrowth A k (r-2) := by
  obtain ⟨_,hf⟩ := seed_detects hr hu hμ hM hl hsub
  exact pole_growth_of_detects P hP h hf

theorem seed_degree_of_pole_bound (h : GrowthLift P hP) (hb : PoleBound A k)
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ))) : r-2 ≤ k+1 :=
  (seed_pole_growth P hP hr hu hμ hM hl h hsub).le hb

end
end BinomialPowerSums.AffineComparison
