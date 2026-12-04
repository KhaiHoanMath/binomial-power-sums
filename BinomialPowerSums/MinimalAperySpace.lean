import BinomialPowerSums.OrdinaryOrders
import BinomialPowerSums.CanonicalAperySpace
import BinomialPowerSums.MinimalSolutionTransfer

/-! # The ordinary Apéry isomorphism on the full rational solution space -/

namespace BinomialPowerSums.AperySpace

open Filter Finset Polynomial Companions FactorCriterion MinimalAnnihilator
open scoped Topology

private theorem project_sum {m : ℕ} (P : ℕ → ℂ[X]) (φ : Module.Dual ℚ ℂ)
    (u : ℕ → ℚ) (n : ℕ) :
    ∑ i : Fin (m+1), (projectPoly φ (P i.val)).eval (n:ℚ) * u (n+i.val) =
      φ (action m P (fun k ↦ (u k:ℂ)) n) := by
  rw [action, ← Fin.sum_univ_eq_sum_range, map_sum]
  apply sum_congr rfl
  intro i _
  rw [projectPoly_eval]
  simpa [Algebra.smul_def,mul_comm] using (φ.map_smul (u (n+i.val)) ((P i.val).eval (n:ℂ))).symm

/-- Every complex polynomial relation of the seed annihilates each admissible
rational companion. Rational linear functionals separate the coefficients. -/
theorem vanishes_companion {r m : ℕ} (hr : 0<r) (P : Coefficients)
    (hf : Vanishes m P (fun n ↦ (ordinary r n:ℂ))) (j : ℕ) (hj : 2*j<r) :
    ∀ n, action m P (fun k ↦ (ordinaryCompanion r j k:ℂ)) n = 0 := by
  intro n
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  have hh : ∀ᶠ k : ℕ in atTop, ∑ i : Fin (m+1), (projectPoly φ (P i.val)).eval (k:ℚ)
      *(ordinary r (k+i.val):ℚ) = 0 := by
    filter_upwards [hf] with k hk
    rw [project_sum (u:=fun a ↦ (ordinary r a:ℚ))]
    simpa using congrArg φ hk
  have hz := ordinary_reverse_transfer hr (fun i : Fin (m+1) ↦ projectPoly φ (P i.val)) hh j hj n
  rw [project_sum] at hz
  exact hφ hz

/-- A rational sequence represents a solution of a least ordinary recurrence
if and only if its germ is in the domain of the Apéry isomorphism. -/
theorem ordinary_minimal_solution_iff {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n:ℂ))) (u : ℕ → ℚ) :
    Ann Q (fun n ↦ (u n:ℂ)) ↔
      (u : Germ (atTop : Filter ℕ) ℚ) ∈ (companionGerm s ((s+2)/2)).range := by
  obtain ⟨M,hM,h⟩ := MinimalSolutionTransfer.clear_operator Q
  constructor
  · intro hu
    have hs := MinimalSolutionTransfer.ordinary_mem_span M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
    obtain ⟨c,hc,_⟩ := CompanionBasis.rational_coordinates _ u (ordinaryCompanion_linearIndependent s _) hs
    exact ⟨c,Germ.coe_eq.mpr (hc.mono fun _ he ↦ he.symm)⟩
  · rintro ⟨c,hc⟩
    let v (k : ℕ) : ℚ := ∑ j, c j * ordinaryCompanion (s+1) j.val k
    have he : (fun k ↦ (v k:ℂ)) =ᶠ[atTop] (fun k ↦ (u k:ℂ)) := by
      have hh : v =ᶠ[atTop] u := Germ.coe_eq.mp hc
      filter_upwards [hh] with k hk
      exact congrArg (fun t : ℚ ↦ (t:ℂ)) hk
    apply ann_of_eventuallyEq Q he
    apply (h _).mp
    filter_upwards with n
    have hz (j : Fin ((s+2)/2)) := vanishes_companion (r:=s+1) (by omega) M ((h _).mpr hf) j.val
      (by have := j.isLt; omega) n
    change ∑ i ∈ range (d+1), (M i).eval (n:ℂ)*(v (n+i):ℂ)=0
    simp only [v, Rat.cast_sum,Rat.cast_mul,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm ((M _).eval (n:ℂ)) (c j:ℂ)]
    rw [←mul_sum]
    exact mul_eq_zero_of_right _ (hz j)

/-- The range in this isomorphism consists of the actual ratio limits for
all rational solutions of the given minimal recurrence. -/
theorem ordinary_minimal_ratio_limit {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n:ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    Tendsto (fun n ↦ (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 ((ordinaryLimitEquiv s ((s+2)/2) ⟨u,(ordinary_minimal_solution_iff Q hl hm hf u).mp hu⟩ : periodSpace _):ℝ)) :=
  ordinaryLimitEquiv_tendsto _ _ _ _

end BinomialPowerSums.AperySpace
