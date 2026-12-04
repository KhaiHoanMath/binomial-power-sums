import BinomialPowerSums.AlternatingPeriodSpace
import BinomialPowerSums.PrimeAndPowerOrders
import BinomialPowerSums.MinimalSolutionTransfer

/-! # Apéry limits for rational germs of the minimal alternating operator -/

namespace BinomialPowerSums.AperySpace

open Filter Finset Polynomial Companions FactorCriterion MinimalAnnihilator
open scoped Topology

/-- The ratio-limit map exists and is injective on the rational minimal
solution germs at every exponent, with values in the stated period space. -/
theorem alternating_minimal_mem {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+2) n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+2) n:ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    (u : Germ (atTop : Filter ℕ) ℚ) ∈ (alternatingGerm s ((s+2)/2)).range := by
  obtain ⟨M,hM,h⟩ := MinimalSolutionTransfer.clear_operator Q
  have hs := MinimalSolutionTransfer.alternating_mem_span (s:=s+1) (by omega)
    M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨c,hc,_⟩ := CompanionBasis.rational_coordinates _ u (alternatingCompanion_linearIndependent (s+1)) hs
  exact ⟨c,Germ.coe_eq.mpr (hc.mono fun _ he ↦ he.symm)⟩

theorem alternating_minimal_ratio_limit {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+2) n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+2) n:ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    Tendsto (fun n ↦ (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
      (𝓝 ((alternatingLimitEquiv s ((s+2)/2) le_rfl ⟨u,alternating_minimal_mem Q hl hm hf u hu⟩ : periodSpace _):ℝ)) :=
  alternatingLimitEquiv_tendsto _ _ _ _ _

private theorem backward_to_complex {d : ℕ} (p : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ)
    (hu : CommonBasis.SolvesBackward p u) :
    Vanishes d (forward d (fun i ↦ if h:i<d+1 then (p ⟨i,h⟩).map (Rat.castHom ℂ) else 0))
      (fun n ↦ (u n:ℂ)) := by
  apply (backward_iff_forward _ _ _).mp
  filter_upwards [CompanionSolutionSpaces.solves_cast hu] with n hn
  rw [backwardAction,←Fin.sum_univ_eq_sum_range]
  simpa only [dif_pos (Fin.isLt _)] using hn

/-- Whenever the alternating least width equals the number of companions,
the ratio-limit isomorphism has the entire minimal solution space as domain.
The premise holds in particular for every prime and every power of two. -/
theorem alternating_minimal_solution_iff (s : ℕ) (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+2) n:ℂ)) ((s+2)/2))
    (hf : Ann Q (fun n ↦ (alternating (s+2) n:ℂ))) (u : ℕ → ℚ) :
    Ann Q (fun n ↦ (u n:ℂ)) ↔
      (u : Germ (atTop : Filter ℕ) ℚ) ∈ (alternatingGerm s ((s+2)/2)).range := by
  refine ⟨alternating_minimal_mem Q hl hm hf u,?_⟩
  intro hu
  let q := (s+2)/2
  obtain ⟨P,hP,hcol,hs⟩ := CompanionSolutionSpaces.alternating_common_basis (s+1)
  let j0 : Fin q := ⟨0,by dsimp [q]; omega⟩
  have hseed : CommonBasis.SolvesBackward P (fun n ↦ (alternating (s+2) n:ℚ)) := by
    have he : alternatingCompanion (s+2) 0 = (fun n ↦ (alternating (s+2) n:ℚ)) := funext (alternatingCompanion_zero _)
    simpa only [j0,he] using hcol j0
  obtain ⟨c,hc⟩ := hu
  have hsol := DifferentialEquation.solves_combination P _ hcol c u (Germ.coe_eq.mp hc.symm)
  have hh := CommonBasis.common_endpoints (fun i ↦ (P i).map (Rat.castHom ℂ))
    (by obtain ⟨i,hi⟩ := hP; exact ⟨i,Polynomial.map_ne_zero hi⟩) _ (fun j ↦ CompanionSolutionSpaces.solves_cast (hcol j)) (alternatingCompanion_linearIndependent (s+1))
  let M := forward q (fun i ↦ if h:i<q+1 then (P ⟨i,h⟩).map (Rat.castHom ℂ) else 0)
  have hlast : M q ≠ 0 := by simpa [M,forward] using (comp_X_add_C_ne_zero_iff (t:=(q:ℂ))).mpr hh.1
  exact MinimalSolutionTransfer.inherited M hlast hm (backward_to_complex P _ hseed) (backward_to_complex P _ hsol) Q hf

end BinomialPowerSums.AperySpace
