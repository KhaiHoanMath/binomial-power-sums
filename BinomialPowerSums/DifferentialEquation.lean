import BinomialPowerSums.CompanionSolutionSpaces
import BinomialPowerSums.AperyConstants

/-!
# Polynomial recurrences and differential equations of generating series

An eventual backward polynomial recurrence yields a nonzero homogeneous
polynomial-coefficient differential equation. Multiplication of its recurrence
coefficients by a falling-factorial polynomial removes the finitely many
exceptional indices. Powers of the Euler derivative then translate index
polynomials into a genuine differential operator on formal series.
-/

namespace BinomialPowerSums.DifferentialEquation

open Filter Finset
open scoped PowerSeries

noncomputable section

abbrev Series := PowerSeries ℚ

/-- Each pair consists of a polynomial coefficient and an order of
differentiation. The list represents their finite sum as an operator. -/
def applyTerms : List (Polynomial ℚ × ℕ) → Series → Series
  | [], _ => 0
  | (P,k) :: tail, f =>
      (P : Series) * ((PowerSeries.derivative ℚ)^[k]) f + applyTerms tail f

/-- A formal generating series satisfies a homogeneous polynomial-coefficient
linear differential equation whose differential operator is nonzero. -/
def DFinite (f : Series) : Prop :=
  ∃ T : List (Polynomial ℚ × ℕ), (∃ g : Series, applyTerms T g ≠ 0) ∧ applyTerms T f = 0

private def represented (D : Series → Series) : Prop := ∃ T, ∀ f, applyTerms T f = D f

private theorem terms_append (A B : List (Polynomial ℚ × ℕ)) (f : Series) :
    applyTerms (A++B) f = applyTerms A f + applyTerms B f := by
  induction A with
  | nil => simp [applyTerms]
  | cons t A h => rcases t with ⟨p,k⟩; simp [applyTerms,h,add_assoc]

private theorem represented_sum {ι : Type*} (I : Finset ι) (D : ι → Series → Series)
    (hD : ∀ i ∈ I, represented (D i)) : represented (fun f => ∑ i ∈ I, D i f) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simp [applyTerms]⟩
  | @insert i T hi ih =>
    obtain ⟨a,ha⟩ := hD i (mem_insert_self ..)
    obtain ⟨b,hb⟩ := ih (fun j hj => hD j (mem_insert_of_mem hj))
    exact ⟨a++b,fun f => by simp [terms_append,ha,hb,hi]⟩

private theorem represented_mul (P : Polynomial ℚ) {D : Series → Series} (hd : represented D) :
    represented (fun f => (P : Series) * D f) := by
  obtain ⟨T,hT⟩ := hd
  refine ⟨T.map (fun t => (P*t.1,t.2)), fun f => ?_⟩
  dsimp only
  rw [← hT]
  clear hT
  induction T with
  | nil => simp [applyTerms]
  | cons t T h =>
    rcases t with ⟨B,k⟩
    simp only [List.map_cons,applyTerms,Polynomial.coe_mul]
    rw [h, mul_add, mul_assoc]

private def deriveTerms : List (Polynomial ℚ × ℕ) → List (Polynomial ℚ × ℕ)
  | [] => []
  | (P,k)::T => (P.derivative,k)::(P,k+1)::deriveTerms T

private theorem represented_derivative {D : Series → Series} (hd : represented D) :
    represented (fun f => PowerSeries.derivative ℚ (D f)) := by
  obtain ⟨T,hT⟩ := hd
  refine ⟨deriveTerms T, fun f => ?_⟩
  dsimp only
  rw [← hT]
  clear hT
  induction T with
  | nil => simp [applyTerms,deriveTerms]
  | cons t T h =>
    rcases t with ⟨P,k⟩
    simp only [deriveTerms,applyTerms,h,map_add,Derivation.leibniz,smul_eq_mul,
      PowerSeries.derivative_coe,Function.iterate_succ_apply']
    ring

private theorem represented_euler {D : Series → Series} (hd : represented D) (k : ℕ) :
    represented (fun f => (AperyConstants.euler^[k]) (D f)) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    simpa [Function.iterate_succ_apply', AperyConstants.euler] using
      represented_mul Polynomial.X (represented_derivative ih)

private theorem coeff_euler_iter (k n : ℕ) (f : Series) :
    PowerSeries.coeff n ((AperyConstants.euler^[k]) f) = (n:ℚ)^k * PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', AperyConstants.coeff_euler, ih, pow_succ]; ring

private def polyEuler (P : Polynomial ℚ) (f : Series) : Series :=
  ∑ k ∈ P.support, PowerSeries.C (P.coeff k) * (AperyConstants.euler^[k]) f

private theorem coeff_polyEuler (n : ℕ) (P : Polynomial ℚ) (f : Series) :
    PowerSeries.coeff n (polyEuler P f) = P.eval (n:ℚ) * PowerSeries.coeff n f := by
  simp only [polyEuler,map_sum,PowerSeries.coeff_C_mul,coeff_euler_iter,Polynomial.eval_eq_sum,
    Polynomial.sum_def,Finset.sum_mul,mul_assoc]

private theorem represented_polyEuler (P : Polynomial ℚ) {D : Series → Series} (hd : represented D) :
    represented (fun f => polyEuler P (D f)) := by
  apply represented_sum
  intro k _
  simpa using represented_mul (Polynomial.C (P.coeff k)) (represented_euler hd k)

private def applyRec {m : ℕ} (Q : Fin (m+1) → Polynomial ℚ) (f : Series) : Series :=
  ∑ i, polyEuler (Q i) (PowerSeries.X^i.val * f)

private theorem represented_applyRec {m : ℕ} (Q : Fin (m+1) → Polynomial ℚ) :
    represented (applyRec Q) := by
  apply represented_sum
  intro i _
  apply represented_polyEuler
  refine ⟨[(Polynomial.X^i.val,0)], fun f => ?_⟩
  simp [applyTerms]

private theorem coeff_applyRec {m n : ℕ} (Q : Fin (m+1) → Polynomial ℚ) (f : Series) :
    PowerSeries.coeff n (applyRec Q f) = ∑ i, (Q i).eval (n:ℚ) *
      (if i.val ≤ n then PowerSeries.coeff (n-i.val) f else 0) := by
  simp [applyRec,coeff_polyEuler,PowerSeries.coeff_X_pow_mul']

private theorem applyRec_nonzero {m : ℕ} (Q : Fin (m+1) → Polynomial ℚ) (hQ : ∃ i, Q i ≠ 0) :
    ∃ g : Series, applyRec Q g ≠ 0 := by
  obtain ⟨i,hi⟩ := hQ
  have hreg : ∀ᶠ n : ℕ in atTop, (Q i).eval (n:ℚ) ≠ 0 :=
    atTop_le_cofinite ((Polynomial.finite_setOfPred_isRoot hi).preimage Nat.cast_injective.injOn).compl_mem_cofinite
  obtain ⟨n,hn,hN⟩ := (hreg.and (eventually_ge_atTop m)).exists
  refine ⟨PowerSeries.X^(n-i.val), fun hh => hn ?_⟩
  have h := congrArg (PowerSeries.coeff n) hh
  rw [coeff_applyRec, map_zero, sum_eq_single i] at h
  · simpa [PowerSeries.coeff_X_pow, show i.val ≤ n by have := i.isLt; omega] using h
  · intro j _ hj
    have hjn : j.val ≤ n := by have := j.isLt; omega
    have hne : n-j.val ≠ n-i.val := by
      have hij := i.isLt
      intro he
      apply hj
      apply Fin.ext
      omega
    simp [hjn,PowerSeries.coeff_X_pow,hne]
  · simp

/-- Every eventual rational polynomial recurrence yields a nonzero
homogeneous linear differential equation for the actual generating series,
including all its initial terms. -/
theorem dFinite_of_recurrence {m : ℕ} (P : Fin (m+1) → Polynomial ℚ)
    (hP : ∃ i, P i ≠ 0) (u : ℕ → ℚ) (hu : CommonBasis.SolvesBackward P u) :
    DFinite (PowerSeries.mk u) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp hu
  let N := max m A
  let B : Polynomial ℚ := ∏ k ∈ range N, (Polynomial.X - Polynomial.C (k:ℚ))
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun k _ => Polynomial.X_sub_C_ne_zero _)
  let Q (i : Fin (m+1)) := B * P i
  obtain ⟨T,hT⟩ := represented_applyRec Q
  obtain ⟨i,hi⟩ := hP
  obtain ⟨g,hg⟩ := applyRec_nonzero Q ⟨i, mul_ne_zero hB hi⟩
  refine ⟨T, ⟨g, by rwa [hT]⟩, ?_⟩
  rw [hT]
  ext n
  rw [coeff_applyRec, map_zero]
  simp only [Q,Polynomial.eval_mul,mul_assoc,← Finset.mul_sum]
  apply mul_eq_zero.mpr
  by_cases hn : n < N
  · left
    simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (mem_range.mpr hn) (sub_self _)
  · right
    have hm : m ≤ n := (le_max_left _ _).trans (le_of_not_gt hn)
    convert hA n ((le_max_right _ _).trans (le_of_not_gt hn)) using 1
    apply sum_congr rfl
    intro j _
    simp [show j.val ≤ n by have := j.isLt; omega]

/-- Eventual linear combinations of finitely many solutions of the same
recurrence are again solutions, with arbitrary rational initial terms. -/
theorem solves_combination {m q : ℕ} (P : Fin (m+1) → Polynomial ℚ) (V : Fin q → ℕ → ℚ)
    (hV : ∀ j, CommonBasis.SolvesBackward P (V j)) (c : Fin q → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j, c j * V j n) : CommonBasis.SolvesBackward P u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_all.mpr hV, eventually_ge_atTop (N+m)] with n hrec hn
  calc
    ∑ i, (P i).eval (n:ℚ) * u (n-i.val) =
        ∑ i, ∑ j, c j * ((P i).eval (n:ℚ) * V j (n-i.val)) := by
      apply sum_congr rfl
      intro i _
      rw [hN _ (by have := i.isLt; omega), Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,hrec,mul_zero,Finset.sum_const_zero]

/-- D-finiteness of all ordinary companion combinations in the recurrence
range and all rational sequences differing from them on a finite prefix. -/
theorem ordinary_dFinite (s : ℕ) (c : Fin (((s+1)+1)/2) → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j, c j * Companions.ordinaryCompanion (s+1) j.val n) :
    DFinite (PowerSeries.mk u) := by
  obtain ⟨P,hP,h,_⟩ := CompanionSolutionSpaces.ordinary_common_basis s
  exact dFinite_of_recurrence P hP u (solves_combination P _ h c u hu)

/-- D-finiteness of all normalized alternating companion combinations in
the recurrence range, allowing arbitrary rational finite changes. -/
theorem alternating_dFinite (s : ℕ) (c : Fin ((s+1)/2) → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j, c j * Companions.alternatingCompanion (s+1) j.val n) :
    DFinite (PowerSeries.mk u) := by
  obtain ⟨P,hP,h,_⟩ := CompanionSolutionSpaces.alternating_common_basis s
  exact dFinite_of_recurrence P hP u (solves_combination P _ h c u hu)

end
end BinomialPowerSums.DifferentialEquation
