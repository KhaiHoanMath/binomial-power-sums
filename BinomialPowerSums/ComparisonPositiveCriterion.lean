import BinomialPowerSums.ComparisonPositiveDenominator

/-! # The lower-degree comparison as a denominator estimate

An ambient connection carrying a seed has maximal Taylor denominators
at orders b p for each 0 < b < r−1 and every sufficiently large prime.
To exclude a proposed lower degree it suffices to save one power of p
at one such b for arbitrarily large primes. The choice of b and of a
rational basis may depend on the smooth variety and the degree.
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
local notation "z" => (RatFunc.X : QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b j r n : ℕ} {P : ℕ → ℕ}

open AlgebraicGeometry CategoryTheory ParameterCotangent
open DifferentialBound DifferentialEquation HarmonicPeriods
attribute [local instance] HasDerivedCategory.standard

/-- Saving a power of p at a single order along unboundedly many primes. -/
def TaylorSaving (D : Connection QK V) (q : ℕ) : Prop :=
  ∃ (b d : ℕ) (B : Module.Basis (Fin d) QK V), b < q ∧
    ∀ N : ℕ, ∃ p ≥ N, ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩; TaylorTest D B p b

/-- The remaining arithmetic comparison on smaller positive degrees. -/
def TaylorSavingBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (π : X ⟶ Spec (.of QK))
    [Smooth π] [IsSeparated π] [QuasiCompact π], TaylorSaving (gaussManinConnection π j) q

theorem TaylorSaving.curvature {q : ℕ} (h : TaylorSaving D q) :
    ∃ b ≤ q, CurvatureBound D b := by
  obtain ⟨b,_,B,hb,hs⟩ := h
  exact ⟨b+1,hb,curvature_of_taylor B hs⟩

variable {u : ℕ → ℚ} {M : Fin (n+1) → QK}
    (hr : 2 ≤ r)
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} n)
    (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last n) ≠ 0)

include hr hu hμ hM hl

private theorem seed_curvature_lower
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D)
    (hc : CurvatureBound D b) : r-1 ≤ b := by
  rcases Set.mem_insert_iff.mp hu with rfl|h
  · exact ordinary_curvature_lower hr hμ hM hl hc hsub
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact alternating_curvature_lower hr hμ hM hl hc hsub

/-- In every fixed basis of any ambient rational connection, the exact
p-denominator is p^b at each order b p in the range of the obstruction. -/
theorem seed_taylor_cost
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D)
    (B : Module.Basis ι QK V) (hb : 0 < b) (hlt : b < r-1) :
    ∀ᶠ p in atTop, ∀ hp : Nat.Prime p, letI : Fact p.Prime := ⟨hp⟩; TaylorCost D B p b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  apply eventual_cost B
  exact fun h => hlt.not_ge (seed_curvature_lower hr hu hμ hM hl hsub h)

/-- For a fixed ambient realization the cost is maximal simultaneously
over the entire finite range of positive smaller multiples of p. -/
theorem seed_taylor_cost_all
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D)
    (B : Module.Basis ι QK V) :
    ∀ᶠ p in atTop, ∀ hp : Nat.Prime p, letI : Fact p.Prime := ⟨hp⟩;
      ∀ b : ℕ, 0 < b → b < r-1 → TaylorCost D B p b := by
  have h := eventually_all.mpr fun i : Fin (r-2) =>
    seed_taylor_cost hr hu hμ hM hl hsub B (Nat.succ_pos i.val) (by omega)
  filter_upwards [h] with p hp hprime b hb hlt
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  exact hp ⟨c,by omega⟩ hprime

/-- Minimality via a single Taylor test in each positive smaller degree.
No geometric comparison is asserted by this implication itself. -/
theorem seed_sharp_of_taylor_saving
    (hp : ProjectiveDegreeAtMost (r-2) (scalarOperatorConnection (differentialCoefficients M)))
    (hs : TaylorSavingBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {i | SmoothDegree i (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) := by
  have lower (i : ℕ) (h : SmoothDegree i
      (scalarOperatorConnection (differentialCoefficients M))) : r-2 ≤ i := by
    by_contra! hlt
    have hpos := MiddleDescent.positive_degree (r := r) (by omega) hu hμ hM hl h
    obtain ⟨X,π,hsmooth,hsep,hqc,hsub⟩ := h
    obtain ⟨b,hb,hc⟩ := (hs i hpos hlt X π).curvature
    have := seed_curvature_lower hr hu hμ hM hl hsub hc
    omega
  obtain ⟨k,hk,hreal⟩ := hp.projective
  obtain rfl := le_antisymm hk (lower k hreal.smooth)
  exact ⟨hreal,hreal.smooth,fun i hi => lower i hi⟩

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
