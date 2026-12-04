import BinomialPowerSums.MinimalDifferentialOrder

/-! # Existence of the least order over the rational function field -/

namespace BinomialPowerSums.DifferentialBound

open Polynomial Finset DifferentialEquation
open scoped LaurentSeries RatFunc HahnSeries PowerSeries

private theorem group_terms (μ : ℕ) (T : List (ℚ[X] × ℕ)) (hT : ∀ t ∈ T, t.2 ≤ μ) :
    ∃ P : Fin (μ+1) → ℚ[X], ∀ f, applyTerms T f =
      ∑ i, (P i : Series) * ((PowerSeries.derivative ℚ)^[i.val]) f := by
  classical
  induction T with
  | nil => exact ⟨0, by simp [applyTerms]⟩
  | cons t T ih =>
    obtain ⟨A,k⟩ := t
    obtain ⟨P,hP⟩ := ih (fun t ht => hT t (List.mem_cons_of_mem _ ht))
    let a : Fin (μ+1) := ⟨k,Nat.lt_succ_of_le (hT (A,k) List.mem_cons_self)⟩
    refine ⟨fun i => (if i=a then A else 0) + P i,fun f => ?_⟩
    rw [applyTerms,hP]
    simp only [Polynomial.coe_add, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single a]
    · simp [a]
    · intro b _ hb; simp [hb]
    · simp

/-- Polynomial and rational differential equations give identical order bounds. -/
theorem HasOrderAtMost.to_rational {μ : ℕ} {f : Series} (h : HasOrderAtMost μ f) :
    HasRationalOrderAtMost μ f := by
  classical
  obtain ⟨T,hT,⟨g,hg⟩,hf⟩ := h
  obtain ⟨P,hP⟩ := group_terms μ T hT
  have hne : ∃ i,P i ≠ 0 := by
    by_contra! hz
    exact hg (by simp [hP,hz])
  obtain ⟨i,hi⟩ := hne
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  refine ⟨fun j => φ (P j),⟨i,(map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr hi⟩,?_⟩
  have hh := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hf
  rw [hP,map_sum,map_zero] at hh
  let ψ := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
  have hcast j : (HahnSeries.ofPowerSeries ℤ ℚ) (P j : Series) = ψ (φ (P j)) :=
    RatFunc.coe_coe (P j)
  simpa only [map_mul,hcast] using hh

/-- A D-finite series has an attained least annihilating order over ℚ(z). -/
theorem least_rational_differential_order {f : Series} (hf : DFinite f) :
    ∃ μ, IsLeast {k | HasRationalOrderAtMost k f} μ := by
  classical
  obtain ⟨T,hT,hf⟩ := hf
  let μ := T.toFinset.sup Prod.snd
  have h : HasOrderAtMost μ f := ⟨T,fun t ht => Finset.le_sup (List.mem_toFinset.mpr ht),hT,hf⟩
  have h' : ∃ k, HasRationalOrderAtMost k f := ⟨μ,h.to_rational⟩
  exact ⟨Nat.find h',Nat.find_spec h',fun _ hk => Nat.find_min' h' hk⟩

end BinomialPowerSums.DifferentialBound

namespace BinomialPowerSums.AperySpace

open Filter Polynomial FactorCriterion DifferentialBound
open scoped Topology

/-- Every rational representative of a nonzero ordinary solution has an attained
least differential order over ℚ(z), at least one more than twice the degree
of its unique Apéry polynomial. -/
theorem ordinary_least_rational_differential_order {s d : ℕ}
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n => (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    ∃ (P : ℚ[X]) (μ : ℕ), P ≠ 0 ∧
      (∀ R : ℚ[X], Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
        (𝓝 (aeval (Real.pi^2) R)) ↔ R = P) ∧
      IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} μ ∧ 2*P.natDegree+1 ≤ μ := by
  obtain ⟨P,hP,_,hlim,hG,_⟩ := ordinary_minimal_degree_growth Q hl hm hf u hu hn
  obtain ⟨μ,hμ⟩ := least_rational_differential_order hG.1
  exact ⟨P,μ,hP,hlim,hμ,ordinary_minimal_rational_differential_order Q hl hm hf u hu hn P
    ((hlim P).mpr rfl) hμ.1⟩

/-- The attained least differential order over ℚ(z) satisfies the same bound
for every rational representative of a nonzero alternating solution. -/
theorem alternating_least_rational_differential_order {s d : ℕ}
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating (s+2) n : ℂ)) d)
    (hf : Ann Q (fun n => (alternating (s+2) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    ∃ (P : ℚ[X]) (μ : ℕ), P ≠ 0 ∧
      (∀ R : ℚ[X], Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
        (𝓝 (aeval (Real.pi^2) R)) ↔ R = P) ∧
      IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} μ ∧ 2*P.natDegree+1 ≤ μ := by
  obtain ⟨P,hP,_,hlim,hG,_⟩ := alternating_minimal_degree_growth Q hl hm hf u hu hn
  obtain ⟨μ,hμ⟩ := least_rational_differential_order hG.1
  exact ⟨P,μ,hP,hlim,hμ,alternating_minimal_rational_differential_order Q hl hm hf u hu hn P
    ((hlim P).mpr rfl) hμ.1⟩

end BinomialPowerSums.AperySpace
