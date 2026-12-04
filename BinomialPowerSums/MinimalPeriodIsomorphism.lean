import BinomialPowerSums.MinimalAperySpace
import BinomialPowerSums.MinimalAlternatingPeriods
import BinomialPowerSums.AlternatingOrders

/-! # The Apéry maps on the actual rational solution germs -/

namespace BinomialPowerSums.AperySpace

open Filter Finset FactorCriterion
open scoped Topology

noncomputable section

/-- Rational-valued solution germs of a complex rational-function recurrence. -/
def rationalSolutions {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ) : Submodule ℚ (Germ (atTop : Filter ℕ) ℚ) where
  carrier := {g | ∃ u : ℕ → ℚ, (u : Germ (atTop : Filter ℕ) ℚ) = g ∧ Ann Q (fun k ↦ (u k:ℂ))}
  zero_mem' := ⟨0,rfl,by filter_upwards with n; simp [applyOp]⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    refine ⟨u+v,rfl,?_⟩
    filter_upwards [hu,hv] with n h₁ h₂
    change ∑ i : Fin (d+1), (RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i)) * ((((u+v) (n+i.val)):ℚ):ℂ) = 0
    simp only [Pi.add_apply,Rat.cast_add,mul_add,sum_add_distrib]
    exact (congrArg₂ (·+·) h₁ h₂).trans (add_zero 0)
  smul_mem' := by
    intro c g hg
    obtain ⟨u,hg,hu⟩ := hg
    refine ⟨fun k ↦ c*u k,?_,?_⟩
    · rw [←hg]; rfl
    · filter_upwards [hu] with n hn
      unfold applyOp
      simp only [Rat.cast_mul]
      simp_rw [mul_left_comm _ (c:ℂ)]
      rw [←mul_sum]
      exact mul_eq_zero_of_right _ hn

theorem mem_rationalSolutions {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ) (u : ℕ → ℚ) :
    (u : Germ (atTop : Filter ℕ) ℚ) ∈ rationalSolutions Q ↔ Ann Q (fun k ↦ (u k:ℂ)) := by
  refine ⟨?_,fun h ↦ ⟨u,rfl,h⟩⟩
  rintro ⟨v,h,hv⟩
  apply ann_of_eventuallyEq Q _ hv
  filter_upwards [Germ.coe_eq.mp h] with k hk
  exact congrArg (fun q : ℚ ↦ (q:ℂ)) hk

private theorem ordinary_domain {s : ℕ} (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _)≠0) (hf : Ann Q (fun n ↦ (ordinary (s+1) n:ℂ))) :
    rationalSolutions Q = (companionGerm s ((s+2)/2)).range := by
  ext g
  induction g using Germ.inductionOn with
  | _ u => exact (mem_rationalSolutions Q u).trans (ordinary_minimal_solution_iff Q hl (ordinary_least_order _ (by omega)) hf u)

private theorem alternating_domain {s : ℕ} (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _)≠0) (hf : Ann Q (fun n ↦ (alternating (s+2) n:ℂ))) :
    rationalSolutions Q = (alternatingGerm s ((s+2)/2)).range := by
  ext g
  induction g using Germ.inductionOn with
  | _ u => exact (mem_rationalSolutions Q u).trans (alternating_minimal_solution_iff s Q hl (alternating_least_order (by omega)) hf u)

/-- Theorem 1.2.1 for every ordinary exponent. -/
def ordinaryPeriodIsomorphism (s : ℕ) (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _)≠0) (hf : Ann Q (fun n ↦ (ordinary (s+1) n:ℂ))) :
    rationalSolutions Q ≃ₗ[ℚ] periodSpace ((s+2)/2) :=
  (LinearEquiv.ofEq _ _ (ordinary_domain Q hl hf)).trans (ordinaryLimitEquiv s _)

/-- Theorem 1.2.1 for every alternating exponent r=s+2. -/
def alternatingPeriodIsomorphism (s : ℕ) (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _)≠0) (hf : Ann Q (fun n ↦ (alternating (s+2) n:ℂ))) :
    rationalSolutions Q ≃ₗ[ℚ] periodSpace ((s+2)/2) :=
  (LinearEquiv.ofEq _ _ (alternating_domain Q hl hf)).trans (alternatingLimitEquiv s _ le_rfl)

theorem ordinaryPeriodIsomorphism_tendsto (s : ℕ) (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _)≠0) (hf : Ann Q (fun n ↦ (ordinary (s+1) n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun k ↦ (u k:ℂ))) :
    Tendsto (fun n ↦ (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 ((ordinaryPeriodIsomorphism s Q hl hf ⟨u,(mem_rationalSolutions Q u).mpr hu⟩ : periodSpace _):ℝ)) :=
  ordinaryLimitEquiv_tendsto _ _ _ _

theorem alternatingPeriodIsomorphism_tendsto (s : ℕ) (Q : Fin ((s+2)/2+1) → RatFunc ℂ)
    (hl : Q (Fin.last _)≠0) (hf : Ann Q (fun n ↦ (alternating (s+2) n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun k ↦ (u k:ℂ))) :
    Tendsto (fun n ↦ (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
      (𝓝 ((alternatingPeriodIsomorphism s Q hl hf ⟨u,(mem_rationalSolutions Q u).mpr hu⟩ : periodSpace _):ℝ)) :=
  alternatingLimitEquiv_tendsto _ _ le_rfl _ _

end
end BinomialPowerSums.AperySpace
