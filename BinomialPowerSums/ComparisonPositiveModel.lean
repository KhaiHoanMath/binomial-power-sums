import BinomialPowerSums.ComparisonPositiveImage
import BinomialPowerSums.ComparisonPositiveStandard

/-! # Integral logarithmic comparison as a sufficient geometric input

The input is local Laurent expansion data together with boundedness
of the initial forms and a finite type image for logarithmic cocycles.
No denominator bound for the nonlogarithmic classes is assumed.
The number of powers needed is exactly the number of positive vertical
degrees in the total complex.
-/

namespace BinomialPowerSums.AffineComparison.Logarithmic

open ProductLogResidue ProductLogResidue.Laurent
noncomputable section
local notation "QK" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra
open Filter AlgebraicGeometry CategoryTheory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard rationalParameter baseAlgebra

variable {p k : ℕ} {A : Type} [CommRing A] [Algebra QK A]

/-- An integral comparison in cohomological degree k+1 at one prime.
The input cutoff is c p. Local Laurent pole cutoffs may be larger, as
long as they remain strictly below p². -/
structure Model (A : Type) [CommRing A] [Algebra QK A] (k : ℕ)
    (s : Finset A) (c p : ℕ) (t : Finset QK) (u : Finset (H A k)) where
  V : Type
  [add : AddCommGroup V]
  I : AddSubgroup V
  B : AddSubgroup V
  G : AddSubgroup V
  N : ℕ
  cutoff : N < p^2
  rows : Rows V p N (k+1) I B G
  compare : V →+ H A k
  boundary : ∀ x ∈ B, compare x = 0
  bounded : ∀ x : cycles A k, x.val ∈ formsAt s (c*p) (k+1) →
    ∃ y ∈ I, compare y = classOf A k x
  logarithmic : ∀ y ∈ I, y ∈ G → LocalSpan t u p (compare y)

attribute [local instance] Model.add

theorem Model.pole_reduction {s : Finset A} {c : ℕ} {t : Finset QK} {u : Finset (H A k)}
    (M : Model A k s c p t u) (hp : p.Prime)
    (x : cycles A k) (hx : x.val ∈ formsAt s (c*p) (k+1)) :
    LocalSpan t u p (p^(k+1) • classOf A k x) := by
  obtain ⟨y,hi,hy⟩ := M.bounded x hx
  obtain ⟨z,hz,hg,hb⟩ := M.rows.reduce hp M.cutoff hi
  have he := M.boundary _ hb
  rw [map_sub,map_nsmul,hy,sub_eq_zero] at he
  rw [he]
  exact M.logarithmic _ hz hg

/-- A fixed finite lattice of logarithmic classes along an unbounded
sequence. The local charts can depend on the prime. -/
def HasModels (A : Type) [CommRing A] [Algebra QK A] (k : ℕ) : Prop :=
  ∀ s : Finset A, ∀ c : ℕ, ∃ (t : Finset QK) (u : Finset (H A k)) (P : ℕ → ℕ),
    Primes P ∧ ∀ᶠ i in atTop, Nonempty (Model A k s c (P i) t u)

theorem HasModels.pole_bound (h : HasModels A k) : PoleBound A k := by
  intro f s c n
  obtain ⟨t,u,P,hp,hm⟩ := h s c
  obtain ⟨i,⟨⟨M⟩,hi⟩,hg⟩ :=
    ((hm.and (hp.tends.eventually (eventually_ge_atTop n))).and (LocalSpan.good t u f hp)).exists
  exact ⟨P i,hi,hp.prime i,fun x hx => hg _ (M.pole_reduction (hp.prime i) x hx)⟩

open DifferentialBound DifferentialEquation HarmonicPeriods

attribute [local instance] standard_smooth

/-- The positive-degree lower bound on a standard smooth affine chart
assuming the indicated integral logarithmic comparison. -/
theorem HasModels.seed_degree [Algebra.IsStandardSmooth QK A]
    {r μ : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → QK}
    (hr : 2 ≤ r)
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
    (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)
    (h : HasModels A k)
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ))) : r-2 ≤ k+1 :=
  standard_degree_of_pole_bound hr hu hμ hM hl h.pole_bound hsub

end
end BinomialPowerSums.AffineComparison.Logarithmic
