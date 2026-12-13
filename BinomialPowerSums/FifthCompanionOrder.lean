import BinomialPowerSums.FifthSeedOrder
import BinomialPowerSums.FifthExplicitRecurrence
import BinomialPowerSums.InhomogeneousConsequences

/-! # Exact differential orders of all ordinary fifth-power companions

The explicit fifth-power operator annihilates the seed but has a nonzero
first coefficient on the first companion. Rational-output transfer then
forces homogeneous order five. Together with the denominator obstruction
for the second companion, this determines all three linear orders.
-/

namespace BinomialPowerSums.FifthCompanionOrder

open PowerSeries Filter Finset DifferentialEquation DifferentialBound FactorCriterion OreProduct
open AperySpace Companions CompanionJets
open scoped LaurentSeries RatFunc PowerSeries
open scoped Classical
noncomputable section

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

private noncomputable def deriveTerms : List (Polynomial ℚ × ℕ) → List (Polynomial ℚ × ℕ)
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

private theorem group_terms (μ : ℕ) (T : List (Polynomial ℚ × ℕ)) (hT : ∀ t ∈ T, t.2 ≤ μ) :
    ∃ P : Fin (μ+1) → Polynomial ℚ, ∀ f, applyTerms T f =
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


private theorem operator_of_rows {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) :
    ∃ k, ∃ R : Fin (k+1) → RatFunc ℚ, ∀ u : ℕ → ℚ,
      RationalOperatorAnnihilates R (mk u) ↔ EulerEquation P u := by
  obtain ⟨T,hT⟩ := represented_applyRec P
  let k := T.toFinset.sup Prod.snd
  obtain ⟨Q,hQ⟩ := group_terms k T (fun t ht ↦ Finset.le_sup (List.mem_toFinset.mpr ht))
  let R : Fin (k+1) → RatFunc ℚ := fun i ↦ algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i)
  refine ⟨k,R,fun u ↦ ?_⟩
  have hv : (HahnSeries.ofPowerSeries ℤ ℚ) (applyRec P (mk u)) = operatorValue R (mk u) := by
    rw [← hT, hQ, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, RatFunc.coe_coe]
    rfl
  change operatorValue R (mk u) = 0 ↔ _
  rw [← hv, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  constructor
  · intro h n
    have hh := congrArg (PowerSeries.coeff n) h
    simpa only [coeff_applyRec,PowerSeries.coeff_mk,map_zero,mul_ite,mul_zero] using hh
  · intro h
    ext n
    simpa only [coeff_applyRec,PowerSeries.coeff_mk,map_zero,mul_ite,mul_zero] using h n

private def thetaPolynomial : Fin 6 → Polynomial ℚ :=
  ![49*Polynomial.X^4,
    -1085*Polynomial.X^4 - 2002*Polynomial.X^3 - 1638*Polynomial.X^2 - 637*Polynomial.X - 98,
    -16105*Polynomial.X^4 - 68044*Polynomial.X^3 - 102261*Polynomial.X^2 - 66094*Polynomial.X - 15736,
    21000*Polynomial.X^4 + 68712*Polynomial.X^3 + 72568*Polynomial.X^2 + 30072*Polynomial.X + 3808,
    -7440*Polynomial.X^4 - 20256*Polynomial.X^3 - 23024*Polynomial.X^2 - 12896*Polynomial.X - 2944,
    512*(Polynomial.X+1)^4]

private def eulerPolynomial (j : Fin 6) : Polynomial ℚ :=
  (thetaPolynomial j).comp (Polynomial.X - Polynomial.C (j.val : ℚ))

private theorem eulerPolynomial_eval (j : Fin 6) (a : ℚ) :
    (eulerPolynomial j).eval a = FifthExplicit.thetaCoeff j (a-j.val) := by
  fin_cases j <;> simp [eulerPolynomial,thetaPolynomial,FifthExplicit.thetaCoeff]

private theorem seed_rows :
    EulerEquation eulerPolynomial (fun n ↦ (ordinary 5 n : ℚ)) := by
  apply ordinary_eulerEquation_of_tail (by decide : 2 ≤ 5)
  filter_upwards [eventually_ge_atTop 5] with n hn
  obtain ⟨n,rfl⟩ : ∃ a, n = a+5 := ⟨n-5,by omega⟩
  have hh := FifthExplicit.recurrence 0 (by decide) n
  simp only [ordinaryCompanion_zero] at hh
  convert hh using 1
  simp [Fin.sum_univ_succ,eulerPolynomial_eval,FifthExplicit.thetaCoeff,Nat.cast_add]
  ring

private theorem first_companion_not_rows :
    ¬ EulerEquation eulerPolynomial (ordinaryCompanion 5 1) := by
  intro h
  have h0 := ordinaryCompanion_one_harmonic 5 0
  have h1 := ordinaryCompanion_one_harmonic 5 1
  norm_num [harmonic,harmonicSquare,reciprocalWeight,Finset.sum_range_succ] at h0 h1
  have hh := h 1
  norm_num [EulerEquation,Fin.sum_univ_succ,eulerPolynomial_eval,
    FifthExplicit.thetaCoeff] at hh
  linarith

private theorem rows_scalar (u : ℕ → ℚ) (hu : EulerEquation eulerPolynomial u) :
    ∀ n, u n = u 0 * (ordinary 5 n : ℚ) := by
  have hp (n : ℕ) (hn : 0 < n) : (eulerPolynomial 0).eval (n : ℚ) ≠ 0 := by
    simp [eulerPolynomial_eval,FifthExplicit.thetaCoeff,Nat.ne_of_gt hn]
  simpa using unique_from_constant eulerPolynomial u (fun n ↦ (ordinary 5 n : ℚ))
    hu seed_rows hp (by simp)

private theorem scalar_operator {m : ℕ} (P : Fin (m+1) → RatFunc ℚ)
    (a : ℚ) (f : Series) :
    operatorValue P (C a * f) =
      (HahnSeries.ofPowerSeries ℤ ℚ (C a)) * operatorValue P f := by
  have hd (k : ℕ) : ((derivative ℚ)^[k]) (C a * f) = C a * ((derivative ℚ)^[k]) f := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply',ih,Derivation.leibniz,
        derivative_C,smul_eq_mul,mul_zero,add_zero]
  simp only [operatorValue,hd,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem zero_iff_scalar {u : ℕ → ℚ} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula (mk fun n ↦ (ordinary 5 n : ℚ)) (mk u) μ L z) :
    z = 0 ↔ ∀ n, u n = u 0 * (ordinary 5 n : ℚ) := by
  constructor
  · intro hz
    obtain ⟨k,P,hP⟩ := operator_of_rows eulerPolynomial
    apply rows_scalar
    exact (hP u).mp ((h.annihilates_iff_of_zero hz P).mpr ((hP _).mpr seed_rows))
  · intro hs
    have hu : mk u = C (u 0) * (mk fun n ↦ (ordinary 5 n : ℚ)) := by
      ext n
      simpa using hs n
    have he : operatorValue L (mk u) = 0 := by
      rw [hu,scalar_operator,show operatorValue L (mk fun n ↦ (ordinary 5 n : ℚ)) = 0
        from h.seedEquation,mul_zero]
    apply (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
    simpa only [map_zero] using h.residual.symm.trans he

private theorem representative_formula (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    ∃ μ L z, InhomogeneousFormula (mk fun n ↦ (ordinary 5 n : ℚ)) (mk u) μ L z := by
  let f := Label.ordinary 2
  have hm : HasLeastRecurrenceOrder f.source f.width := ordinary_least_order 5 (by decide)
  obtain ⟨P, _, hd, N, h⟩ := hm.1
  let Q := ofPolynomial f.width P
  have hl : Q (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q f.source :=
    (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N, h⟩)
  have ha : Ann Q (fun n ↦ (u n : ℂ)) :=
    (mem_rationalSolutions Q u).mp (by rw [f.solution_space Q hl hf]; exact hu)
  exact ordinary_inhomogeneous_formula (r := 5) (by decide) Q hl hm hf u ha hn

private theorem first_formula :
    ∃ μ L z, InhomogeneousFormula (mk fun n ↦ (ordinary 5 n : ℚ))
      (mk (ordinaryCompanion 5 1)) μ L z := by
  let f := Label.ordinary 2
  let j : Fin f.width := ⟨1, by decide⟩
  have hm : HasLeastRecurrenceOrder f.source f.width :=
    ordinary_least_order 5 (by decide)
  obtain ⟨P, _, hd, N, h⟩ := hm.1
  let Q := ofPolynomial f.width P
  have hl : Q (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q f.source :=
    (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N, h⟩)
  have ha : Ann Q (fun n ↦ (f.companion j n : ℂ)) :=
    (mem_rationalSolutions Q (f.companion j)).mp
      (by rw [f.solution_space Q hl hf]; exact f.companion_mem j)
  exact ordinary_inhomogeneous_formula (r := 5) (by decide) Q hl hm hf
    (f.companion j) ha (companion_not_eventually_zero f j)

private theorem first_order_of_separation {k : ℕ} (P : Fin (k+1) → RatFunc ℚ)
    (hp : RationalOperatorAnnihilates P (mk fun n ↦ (ordinary 5 n : ℚ)))
    (hn : ¬ RationalOperatorAnnihilates P (mk (ordinaryCompanion 5 1))) :
    IsLeast {m | HasRationalOrderAtMost m (mk (ordinaryCompanion 5 1))} 5 := by
  obtain ⟨μ, L, z, h⟩ := first_formula
  have hμ : μ = 4 := h.seedOrder.unique FifthSeedOrder.least_rational
  have hz : z ≠ 0 := by
    intro hz
    exact hn ((h.annihilates_iff_of_zero hz P).mpr hp)
  simpa [hμ] using (h.inhomogeneous hz).1


/-- The first positive companion at exponent five has exact homogeneous order five over ℚ(z). -/
theorem first_least_rational :
    IsLeast {k | HasRationalOrderAtMost k (mk (ordinaryCompanion 5 1))} 5 := by
  obtain ⟨k,P,hP⟩ := operator_of_rows eulerPolynomial
  exact first_order_of_separation P ((hP _).mpr seed_rows)
    (fun h ↦ first_companion_not_rows ((hP _).mp h))

/-- Constant extension preserves the first fifth-power companion's exact order. -/
theorem first_least_complex :
    IsLeast {k | HasComplexOrderAtMost k (mk (ordinaryCompanion 5 1))} 5 :=
  (least_complex_order_iff _ _).mpr first_least_rational

/-- The exact homogeneous differential orders of all three fifth-power companions. -/
theorem canonical_orders (j : ℕ) (hj : j < 3) :
    IsLeast {k | HasRationalOrderAtMost k (mk (ordinaryCompanion 5 j))}
      (if j=0 then 4 else 5) := by
  interval_cases j
  · have hs : ordinaryCompanion 5 0 = (fun n ↦ (ordinary 5 n : ℚ)) :=
      funext (ordinaryCompanion_zero 5)
    change IsLeast {k | HasRationalOrderAtMost k (mk (ordinaryCompanion 5 0))} 4
    rw [hs]
    exact FifthSeedOrder.least_rational
  · simpa using first_least_rational
  · simpa using FifthSeedOrder.top_companion_least_rational

/-- The same complete order table over ℂ(z). -/
theorem canonical_complex_orders (j : ℕ) (hj : j < 3) :
    IsLeast {k | HasComplexOrderAtMost k (mk (ordinaryCompanion 5 j))}
      (if j=0 then 4 else 5) :=
  (least_complex_order_iff _ _).mpr (canonical_orders j hj)

/-- Every representative of a nonzero fifth-power recurrence germ has order
four precisely when it is an exact scalar seed; otherwise its order is five.
Arbitrary changes to its finite initial segment are included. -/
theorem representative_least_rational (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    IsLeast {k | HasRationalOrderAtMost k (mk u)}
      (if ∀ n, u n = u 0 * (ordinary 5 n : ℚ) then 4 else 5) := by
  obtain ⟨μ,L,z,h⟩ := representative_formula u hu hn
  have hμ : μ = 4 := h.seedOrder.unique FifthSeedOrder.least_rational
  by_cases hs : ∀ n, u n = u 0 * (ordinary 5 n : ℚ)
  · rw [if_pos hs]
    simpa only [hμ] using (h.homogeneous ((zero_iff_scalar h).mpr hs)).1
  · rw [if_neg hs]
    simpa only [hμ] using (h.inhomogeneous (fun hz ↦ hs ((zero_iff_scalar h).mp hz))).1

/-- The same complete classification after extending constants to ℂ. -/
theorem representative_least_complex (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    IsLeast {k | HasComplexOrderAtMost k (mk u)}
      (if ∀ n, u n = u 0 * (ordinary 5 n : ℚ) then 4 else 5) :=
  (least_complex_order_iff _ _).mpr (representative_least_rational u hu hn)

end
end BinomialPowerSums.FifthCompanionOrder
