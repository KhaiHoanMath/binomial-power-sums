import BinomialPowerSums.GeometricDegreeModel
import BinomialPowerSums.GeometricDegreePrimes

/-! # Comparison on a single free model

One free lattice in one rational basis and reductions for an unbounded
set of primes suffice. Existence of the free integral Euler model is
unconditional. Injective geometric reduction of its cohomology classes,
compatible with the filtered complexes and connection, is the remaining
input.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

open AlgebraicGeometry CategoryTheory ParameterCotangent
open DifferentialBound DifferentialEquation HarmonicPeriods
attribute [local instance] HasDerivedCategory.standard

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {B : Module.Basis ι QK V} {j p r : ℕ}

/-- A comparison modulo a single prime. -/
def Model.Comparison (R : Model D B) (p j : ℕ) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (K : Filtered p j C), Nonempty (Reduction R.action K)

theorem Model.matrixBound (R : Model D B) (hp : p.Prime)
    (hg : ∀ a ∈ orderRing R.generators, Good p (baseMap a))
    (h : R.Comparison p j) :
    letI : Fact p.Prime := ⟨hp⟩
    MatrixBound D B p (j+1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,_,K,⟨S⟩⟩ := h
  have hU : Function.Semiconj (fun x : R.lattice => (x : V)) R.action (euler D) :=
    fun _ => rfl
  have hψ : Function.Semiconj (fun x : R.lattice => (x : V)) (curvature R.action p)
      (curvature (euler D) p) := by
    intro x
    exact congrArg₂ (· - ·) (hU x) (hU.iterate_right p x)
  intro i
  obtain ⟨y,hy⟩ := S.divisible hp ⟨B i,R.basis i⟩
  refine ⟨y,fun k => hg _ (y.prop k),?_⟩
  exact (hψ.iterate_right (j+1) ⟨B i,R.basis i⟩).symm.trans
    (congrArg (fun x : R.lattice => (x : V)) hy)

/-- Unboundedly many comparisons on a single model imply the weak
coefficient bound on the whole rational connection. -/
theorem Model.curvatureBound (R : Model D B)
    (h : ∀ n : ℕ, ∃ p ≥ n, p.Prime ∧ R.Comparison p j) : CurvatureBound D (j+1) := by
  choose P hP hprime hcomp using h
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  apply matrix_curvature_bound hp B
  filter_upwards [hp.adjoin R.generators] with i hi
  exact R.matrixBound (hp.prime i) hi (hcomp i)

/-- A single-basis comparison for the positive smaller degrees. -/
def FreeComparisonBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK))
    [Smooth p] [IsSeparated p] [QuasiCompact p],
    (fun {V : Type} [AddCommGroup V] [Module QK V] (D : Connection QK V) =>
      ∃ (d : ℕ) (B : Module.Basis (Fin d) QK V) (R : Model D B),
        ∀ n : ℕ, ∃ l ≥ n, l.Prime ∧ R.Comparison l j) (gaussManinConnection p j)

theorem FreeComparisonBelow.curvature {q : ℕ} (h : FreeComparisonBelow q) :
    CurvatureBelow q := by
  intro j hj hjq X p hs hsep hqc
  obtain ⟨_,_,R,hr⟩ := h j hj hjq X p
  exact R.curvatureBound hr

/-- Sharp minimality assuming just the comparison on free models in
the positive smaller degrees. -/
theorem seed_sharp_of_free_comparison (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → QK} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hp : ProjectiveDegreeAtMost (r-2) (scalarOperatorConnection (differentialCoefficients M)))
    (hb : FreeComparisonBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) :=
  seed_sharp_of_curvature hr hu hμ hM hl hp hb.curvature

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
