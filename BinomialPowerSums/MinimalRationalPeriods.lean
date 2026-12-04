import BinomialPowerSums.CompanionRationalPeriods
import BinomialPowerSums.MinimalArithmetic

/-! # Rational generating periods for every representative of a minimal solution -/

namespace BinomialPowerSums.HarmonicPeriods

open Finset Filter Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology

noncomputable section

/-- Any two rational coefficient sequences that agree on a tail have generating
functions differing by a single rational polynomial, uniformly in the variable. -/
theorem polynomial_correction {u v : ℕ → ℚ} (h : u =ᶠ[atTop] v) :
    ∃ p : Polynomial ℚ, ∀ z L : ℂ, HasSum (fun n : ℕ ↦ (v n:ℂ)*z^n) L →
      HasSum (fun n : ℕ ↦ (u n:ℂ)*z^n) (Polynomial.aeval z p + L) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let p : Polynomial ℚ := ∑ n ∈ range N, Polynomial.C (u n-v n)*Polynomial.X^n
  refine ⟨p,fun z L hL ↦ ?_⟩
  have hp : HasSum (fun n : ℕ ↦ ((u n-v n:ℚ):ℂ)*z^n) (Polynomial.aeval z p) := by
    simp only [p,map_sum,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp [hN n (by simpa using hn)]
  apply (hp.add hL).congr_fun
  intro n
  simp only [Rat.cast_sub]
  ring

/-- Uniform finite sum of rational torus/cube periods, with a rational
polynomial accounting for any modification to the representative's prefix.
For the signed family the standard quadratic parameter is `−z²`. -/
def HasRationalPeriods (signed : Bool) (s q : ℕ) (u : ℕ → ℚ) : Prop :=
  ∃ (a : Fin q → ℚ) (P : Fin q → MvPolynomial (Bool×ℕ) ℚ) (p : Polynomial ℚ),
    (∀ j, MvPolynomial.IsWeightedHomogeneous (fun v : Bool×ℕ ↦ v.2+1) (P j) (2*j.val)) ∧
    (∀ j, ∀ e ∈ (P j).support, (∑ i : Block e, (i.1.val.2+1))=2*j.val) ∧
    ∀ z : ℂ, (2:ℝ)^(s+1)*‖z‖ < 1 →
      let w : ℂ := if signed then -z^2 else z
      HasSum (fun n : ℕ ↦ (u n:ℂ)*w^n)
        (Polynomial.aeval w p + ∑ j, (a j:ℂ)*∑ e ∈ (P j).support,
          (((P j).coeff e:ℚ):ℂ)*rationalBlockPeriod s e (if signed then -z else z) z)

/-- Periods are closed under rational linear combinations and rational finite changes. -/
theorem periods_of_eventual_combination (signed : Bool) (s q : ℕ) (a : Fin q → ℚ) (u : ℕ → ℚ)
    (h : ∀ᶠ n in atTop, u n = ∑ j, a j * (if signed then alternatingCompanion else ordinaryCompanion) (s+1) j.val n) :
    HasRationalPeriods signed s q u := by
  choose P hP hDim hsum using fun j : Fin q ↦ companion_rational_periods s j.val
  obtain ⟨p,hp⟩ := polynomial_correction h
  refine ⟨a,P,p,hP,hDim,fun z hz ↦ ?_⟩
  dsimp only
  apply hp
  cases signed <;> simp only [Bool.false_eq_true,if_false,if_true] at *
  · have hs := hasSum_sum (s := (Finset.univ : Finset (Fin q))) (fun j _ ↦ ((hsum j z hz).1).mul_left (a j:ℂ))
    apply hs.congr_fun
    intro n
    simp only [Rat.cast_sum,Rat.cast_mul,sum_mul,mul_assoc]
  · have hs := hasSum_sum (s := (Finset.univ : Finset (Fin q))) (fun j _ ↦ ((hsum j z hz).2).mul_left (a j:ℂ))
    apply hs.congr_fun
    intro n
    simp only [Rat.cast_sum,Rat.cast_mul,sum_mul,mul_assoc]

/-- Period realization of every rational representative of an ordinary least-recurrence solution. -/
theorem ordinary_minimal_rational_periods {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    HasRationalPeriods false s (((s+1)+1)/2) u := by
  obtain ⟨M,hM,h⟩ := clear_operator Q
  have hspan := ordinary_mem_span M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨a,ha,_⟩ := rational_coordinates _ u (ordinaryCompanion_linearIndependent s _) hspan
  exact periods_of_eventual_combination false _ _ a u ha

/-- Period realization of every rational representative of a signed least-recurrence solution. -/
theorem alternating_minimal_rational_periods {s d : ℕ} (hs : 0 < s) (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    HasRationalPeriods true s ((s+1)/2) u := by
  obtain ⟨M,hM,h⟩ := clear_operator Q
  have hspan := alternating_mem_span hs M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨a,ha,_⟩ := rational_coordinates _ u (alternatingCompanion_linearIndependent s) hspan
  exact periods_of_eventual_combination true _ _ a u ha

end
end BinomialPowerSums.HarmonicPeriods
