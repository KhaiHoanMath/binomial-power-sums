import BinomialPowerSums.PrimeAndPowerOrders
import BinomialPowerSums.MinimalSolutionTransfer
import BinomialPowerSums.EvenOrders

/-! # Exclusion of hypergeometric solution germs

A hypergeometric sequence satisfies `v(n+1) = a(n)v(n)` on a tail for a
single rational function `a ∈ ℂ(n)`. Applying annihilator transfer would
give the base binomial sum a recurrence of width one. This excludes every
nonzero hypergeometric germ in the full companion space, and in particular
every such germ for a minimal operator, in both exponent ranges.
-/

namespace BinomialPowerSums

open Finset Filter Polynomial FactorCriterion Companions MinimalAnnihilator

/-- A rational consecutive quotient on an eventual tail. -/
def Hypergeometric (v : ℕ → ℂ) : Prop :=
  ∃ a : RatFunc ℂ, ∀ᶠ n in atTop, v (n+1) = RatFunc.eval (RingHom.id ℂ) (n:ℂ) a * v n

private theorem no_hypergeometric_of_transfer {f v : ℕ → ℂ}
    (hf : ¬ HasPolynomialRecurrence f 1) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0)
    (ht : ∀ Q : Fin 2 → RatFunc ℂ, Ann Q v → Ann Q f) : ¬ Hypergeometric v := by
  rintro ⟨a,ha⟩
  have hne : a ≠ 0 := by
    intro he
    obtain ⟨N,hN⟩ := eventually_atTop.mp ha
    apply hn
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_ge_atTop (N+1)] with n hh
    have h := hN (n-1) (by omega)
    simpa [he, show n-1+1 = n by omega] using h
  let P : ℕ → ℂ[X] := fun j ↦ if j=0 then -a.num else a.denom
  let Q : Fin 2 → RatFunc ℂ := fun j ↦ algebraMap ℂ[X] (RatFunc ℂ) (P j.val)
  have happ (w : ℕ → ℂ) (n : ℕ) : applyOp Q w n =
      -a.num.eval (n:ℂ) * w n + a.denom.eval (n:ℂ) * w (n+1) := by
    simp [applyOp, Q, P, Fin.sum_univ_two]
  have hv : Ann Q v := by
    filter_upwards [ha, ArithmeticTransfer.eventually_eval_ne_zero a.denom_ne_zero] with n hv hd
    rw [happ,hv]
    dsimp [RatFunc.eval]
    field_simp
    ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht Q hv)
  apply hf
  refine ⟨P, (by simpa [P] using hne), (by simpa [P] using a.denom_ne_zero), N, fun n h ↦ ?_⟩
  simpa [happ, P, sum_range_succ] using hN n h

/-- No nonzero germ in any finite ordinary companion span is hypergeometric for `r ≥ 3`. -/
theorem ordinary_span_not_hypergeometric {s q : ℕ} (hs : 2 ≤ s) {v : ℕ → ℂ}
    (hv : (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ (Set.range
      (fun j : Fin q ↦ ((fun n ↦ (ordinaryCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))))
    (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) : ¬ Hypergeometric v := by
  apply no_hypergeometric_of_transfer (ordinary_no_order_one (by omega : 3 ≤ s+1)) hn
  intro Q hQ
  exact MinimalSolutionTransfer.transfer_from_span _ _ Q hv hn hQ
    (fun c hc ↦ ordinaryCompanion_annihilator_transfer s q c hc Q Fin.val)

/-- No nonzero germ in the admissible alternating companion span is hypergeometric for `r ≥ 4`. -/
theorem alternating_span_not_hypergeometric {s : ℕ} (hs : 3 ≤ s) {v : ℕ → ℂ}
    (hv : (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ (Set.range
      (fun j : Fin ((s+1)/2) ↦ ((fun n ↦ (alternatingCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))))
    (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) : ¬ Hypergeometric v := by
  have hbase : ¬ HasPolynomialRecurrence (fun n ↦ (alternating (s+1) n : ℂ)) 1 := by
    intro h
    have := alternating_order_at_least_two (by omega : 4 ≤ s+1) h
    omega
  apply no_hypergeometric_of_transfer hbase hn
  intro Q hQ
  exact MinimalSolutionTransfer.transfer_from_span _ _ Q hv hn hQ
    (fun c hc ↦ alternatingCompanion_annihilator_transfer s c hc Q Fin.val)

/-- The ordinary minimal operator has no nonzero hypergeometric solution germ from exponent three. -/
theorem ordinary_minimal_not_hypergeometric {s d : ℕ} (hs : 2 ≤ s) (M : Coefficients)
    (hl : M d ≠ 0) (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Vanishes d M (fun n ↦ (ordinary (s+1) n : ℂ))) {v : ℕ → ℂ}
    (hv : Vanishes d M v) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) : ¬ Hypergeometric v :=
  ordinary_span_not_hypergeometric hs (MinimalSolutionTransfer.ordinary_mem_span M hl hm hf hv) hn

/-- The alternating minimal operator has no nonzero hypergeometric germ from exponent four. -/
theorem alternating_minimal_not_hypergeometric {s d : ℕ} (hs : 3 ≤ s) (M : Coefficients)
    (hl : M d ≠ 0) (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Vanishes d M (fun n ↦ (alternating (s+1) n : ℂ))) {v : ℕ → ℂ}
    (hv : Vanishes d M v) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) : ¬ Hypergeometric v :=
  alternating_span_not_hypergeometric hs
    (MinimalSolutionTransfer.alternating_mem_span (by omega) M hl hm hf hv) hn

end BinomialPowerSums
