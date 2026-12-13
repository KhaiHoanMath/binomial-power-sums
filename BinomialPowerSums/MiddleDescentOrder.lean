import BinomialPowerSums.MiddleDescentSeeds

/-! # Cohomological lower bounds for the least seed operators

A least monic differential equation exists for either seed. A horizontal
realization of its scalar module in smooth de Rham cohomology has positive
degree at every exponent at least three. Combined with the quadratic
cover, degree zero is thus possible precisely at exponent two.
-/

namespace BinomialPowerSums.MiddleDescent
open PeriodSubquotient RelativePeriodAlgebra CentralBinomialGeometry DifferentialBound
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Every smooth realization in a nonnegative degree has degree at
least one for the higher seeds. -/
theorem positive_degree {r : ℕ} (hr : 3 ≤ r)
    {u : ℕ → ℚ} (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) {j : ℕ}
    (h : SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))) : 1 ≤ j := by
  by_contra! hj
  obtain rfl : j = 0 := by omega
  obtain ⟨X,p,hs,_,hc,h⟩ := h
  exact higher_seeds_exclude_degree_zero p hr hu hμ hM hl h

/-- An order bound together with exclusion of degree zero for a least
monic operator. -/
def PositiveDegreeSeed (u : ℕ → ℚ) (bound : ℕ) : Prop :=
  ∃ μ ≤ bound, IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ ∧
    ∃ M : Fin (μ+1) → K, M (Fin.last μ) = 1 ∧ RationalOperatorAnnihilates M (PowerSeries.mk u) ∧
      ∀ j, SmoothDegree j (scalarOperatorConnection (differentialCoefficients M)) → 1 ≤ j

/-- Both seed families have a least monic annihilator whose scalar
module cannot occur in smooth cohomology of degree zero. -/
theorem higher_seeds_positive_degree {r : ℕ} (hr : 3 ≤ r) :
    PositiveDegreeSeed (fun n => (ordinary r n : ℚ)) ((r+1)^2/8) ∧
    PositiveDegreeSeed (fun n => (alternating r n : ℚ)) (r^2/4) := by
  obtain ⟨⟨μ,hb,hμ,M,hl,hM,_⟩,⟨ν,hc,hν,N,hn,hN,_⟩⟩ :=
    higher_seeds_exclude_finite_spectra hr
  exact ⟨⟨μ,hb,hμ,M,hl,hM,fun _ => positive_degree hr (by simp) hμ hM (by rw [hl]; exact one_ne_zero)⟩,
    ⟨ν,hc,hν,N,hn,hN,fun _ => positive_degree hr (by simp) hν hN (by rw [hn]; exact one_ne_zero)⟩⟩

/-- Existence of a least monic equation realized in smooth degree zero. -/
def SmoothZeroSeed (u : ℕ → ℚ) : Prop :=
  ∃ μ : ℕ, IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ ∧
    ∃ M : Fin (μ+1) → K, M (Fin.last μ) = 1 ∧ RationalOperatorAnnihilates M (PowerSeries.mk u) ∧
      SmoothDegree 0 (scalarOperatorConnection (differentialCoefficients M))

theorem smooth_zero_iff {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ} (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ))) :
    SmoothZeroSeed u ↔ r = 2 := by
  constructor
  · rintro ⟨μ,hμ,M,hl,hM,hs⟩
    by_contra h
    have : 1 ≤ 0 := positive_degree (r := r) (by omega) hu hμ hM
      (by rw [hl]; exact one_ne_zero) hs
    omega
  · rintro rfl
    obtain ⟨M,hl,hm,_,hp,_⟩ := two_projective_minimal
    have hf : PowerSeries.mk u ∈ ({PowerSeries.mk (fun i => (ordinary 2 i : ℚ)),
        PowerSeries.mk (fun i => (alternating 2 i : ℚ))} : Set (PowerSeries ℚ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      exact hu.imp (congrArg PowerSeries.mk) (congrArg PowerSeries.mk)
    exact ⟨1,(hm _ hf).1,M,hl,(hm _ hf).2,hp.smooth⟩

/-- In exponent three this gives the lower bound of Proposition 11.3
for all realizations, not just projective realizations. -/
theorem cubic_lower_bound {u : ℕ → ℚ}
    (hu : u ∈ ({fun n => (ordinary 3 n : ℚ), fun n => (alternating 3 n : ℚ)} : Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ BelowDegree (3-2) (scalarOperatorConnection (differentialCoefficients M)) := by
  rintro ⟨j,hj,h⟩
  have := positive_degree le_rfl hu hμ hM hl h
  omega

end
end BinomialPowerSums.MiddleDescent
