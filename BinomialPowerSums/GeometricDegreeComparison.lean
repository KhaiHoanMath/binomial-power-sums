import BinomialPowerSums.GeometricDegreeFiltered
import BinomialPowerSums.GeometricDegreeIntegral
import BinomialPowerSums.GeometricDegreeResidue
import BinomialPowerSums.SeedSharpMiddle

/-! # An arithmetic route to sharp cohomological degree

A comparison with filtered Čech complexes in positive characteristic
suffices. It can be made separately on integral groups containing each
test vector. It does not require a single choice of reductions for every
smooth model, a regular singularity theorem, or a simultaneous solution
field.

Constructing these comparisons for arbitrary smooth varieties over ℚ(z)
is a separate geometric problem.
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

open DifferentialBound DifferentialEquation HarmonicPeriods
open AlgebraicGeometry CategoryTheory ParameterCotangent
attribute [local instance] HasDerivedCategory.standard

variable {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V} {j r : ℕ}

/-- For a fixed vector and a fixed functional, spread out the Euler
action over a finite type ring. A comparison modulo p with a filtered
complex is needed only on this integral group. -/
def HasSpread (D : Connection QK V) (j : ℕ) : Prop :=
  ∃ P : ℕ → ℕ, Primes P ∧ ∀ (v : V) (f : V →ₗ[QK] QK),
    ∃ (s : Finset QK) (M : AddSubgroup V) (U : M →+ M),
      v ∈ M ∧ (∀ x : M, f x ∈ Algebra.adjoin ℤ (s : Set QK)) ∧
      Function.Semiconj (fun x : M => (x : V)) U (shift D 0) ∧
      ∀ᶠ i in atTop, ∃ (C : Type) (_ : AddCommGroup C) (K : Filtered (P i) j C),
        Nonempty (Reduction U K)

/-- Divisibility on integral groups implies the weak coefficient test. -/
theorem HasSpread.curvatureBound (h : HasSpread D j) : CurvatureBound D (j+1) := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P,hp,?_⟩
  intro v f m
  obtain ⟨s,M,U,hv,hf,hU,hr⟩ := h v f
  apply small_of_adjoin hp s _ m
  filter_upwards [hr] with i hi
  obtain ⟨C,_,K,⟨R⟩⟩ := hi
  have hψ : Function.Semiconj (fun x : M => (x : V)) (curvature U (P i)) (psi D (P i)) := by
    intro x
    exact congrArg₂ (· - ·) (hU x) (hU.iterate_right (P i) x)
  obtain ⟨z,hz⟩ := R.divisible (hp.prime i) ⟨v,hv⟩
  refine ⟨_,hf z,?_⟩
  have hh : (psi D (P i))^[j+1] v = P i • (z : V) :=
    (hψ.iterate_right (j+1) ⟨v,hv⟩).symm.trans (congrArg (fun x : M => (x : V)) hz)
  rw [hh,map_nsmul]

/-- A positive-degree geometric input expressed via characteristic-p
models and comparison of cochains, with no curvature bound assumed. -/
def SpreadBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK))
    [Smooth p] [IsSeparated p] [QuasiCompact p],
    HasSpread (gaussManinConnection p j) j

/-- The weaker input of a coefficientwise curvature bound. -/
def CurvatureBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK))
    [Smooth p] [IsSeparated p] [QuasiCompact p],
    CurvatureBound (gaussManinConnection p j) (j+1)

theorem SpreadBelow.curvature {q : ℕ} (h : SpreadBelow q) : CurvatureBelow q := by
  intro j hj hjq X p hs hsep hqc
  exact (h j hj hjq X p).curvatureBound

/-- No seed can occur at too small a degree on a smooth variety admitting
the indicated arithmetic comparison. -/
theorem seed_smooth_lower (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → QK} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    {X : Scheme.{0}} {p : X ⟶ Spec (.of QK)} [Smooth p]
    (hs : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p j))
    (hc : CurvatureBound (gaussManinConnection p j) (j+1)) : r-2 ≤ j := by
  have hsize : r-1 ≤ j+1 := by
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact ordinary_curvature_lower hr hμ hM hl hc hs
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact alternating_curvature_lower hr hμ hM hl hc hs
  omega

/-- Either sign, assuming only the arithmetic curvature theorem for the
positive smaller degrees. Degree zero is handled unconditionally. -/
theorem seed_sharp_of_curvature (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → QK} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hp : ProjectiveDegreeAtMost (r-2) (scalarOperatorConnection (differentialCoefficients M)))
    (hb : CurvatureBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) := by
  have lower (i : ℕ) (hi : SmoothDegree i
      (scalarOperatorConnection (differentialCoefficients M))) : r-2 ≤ i := by
    by_contra! hlt
    have hpos := MiddleDescent.positive_degree (r := r) (by omega) hu hμ hM hl hi
    obtain ⟨X,p,hs,hsep,hqc,hsub⟩ := hi
    exact (not_le.mpr hlt) (seed_smooth_lower hr hu hμ hM hl hsub (hb i hpos hlt X p))
  obtain ⟨m,hm,hreal⟩ := hp.projective
  have heq := le_antisymm hm (lower m hreal.smooth)
  subst m
  exact ⟨hreal,hreal.smooth,fun i hi => lower i hi⟩

/-- The final minimality assertion under the cochain comparison. -/
theorem seed_sharp_of_spread (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → QK} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hp : ProjectiveDegreeAtMost (r-2) (scalarOperatorConnection (differentialCoefficients M)))
    (hb : SpreadBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) :=
  seed_sharp_of_curvature hr hu hμ hM hl hp hb.curvature

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
