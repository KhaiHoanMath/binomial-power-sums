import BinomialPowerSums.GeometricObstructionExpansion
import BinomialPowerSums.GeometricObstructionDescent

/-! # Uniform transfer to every rational differential operator

One finite Euler operator represents a given rational differential
operator on every logarithmic Taylor input, after clearing the same
denominators. Thus formal logarithmic solutions from the tensor chains
give actual solutions on the cyclic operator quotient.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods Polynomial
open SeedFactorialContinuation SeedJetEvaluation SeedPropagation
open SeedBesselProductContinuation SeedSharp SeedRestoredTaylorContinuation
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "incQ" => (algebraMap ℚ[X] QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective


variable {d m : ℕ}

private theorem as_row (P q : ℚ[X]) (hd : P.natDegree < d+1) (f : LogSeries ℚ) :
    act P (eulerAction q f) = ∑ i : Fin (d+1),
      SeedFactorialContinuation.shift i.val (eulerAction (C (P.coeff i.val)*q) f) := by
  have he : P = ∑ i : Fin (d+1), C (P.coeff i.val)*X^i.val :=
    (P.as_sum_range_C_mul_X_pow' hd).trans
      (Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i)*X^i) _).symm
  conv_lhs => rw [he]
  rw [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,Module.End.mul_apply,act_C,act_X_pow]
  funext n
  by_cases hi : i.val ≤ n <;> simp [SeedFactorialContinuation.shift,hi,eulerAction]

private theorem euler_form (P q : Fin (m+1) → ℚ[X]) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), ∀ f : LogSeries ℚ,
      applyOperator Q f = ∑ i, act (P i) (eulerAction (q i) f) := by
  let d := Finset.univ.sup fun i => (P i).natDegree
  refine ⟨d,fun j => ∑ i, C ((P i).coeff j.val)*q i,fun f => ?_⟩
  rw [as_sum]
  simp only [row_sum,SeedPropagation.shift_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Eq.symm (as_row (P i) (q i) ?_ f)
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i))

/-- Clear the denominators and derivative poles uniformly on all
logarithmic Taylor solutions of one scalar differential operator. -/
theorem logarithmic_transfer (R : Fin (m+1) → QK) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]),
    ∀ (p : L[X]) (f : LogSeries ℚ), Expansion p f →
      ((∑ i, R i • (polynomialConnection.deriv^[i.val]) p) = 0 ↔ applyOperator Q f = 0) := by
  obtain ⟨A,P,hA,hP,_⟩ := exists_polynomial_operator R
  obtain ⟨d,Q,hQ⟩ := euler_form (fun i => P i * X^(m-i.val))
    (fun i => descPochhammer ℚ i.val)
  refine ⟨d,Q,fun p f h => ?_⟩
  have hn : incQ A * z^m ≠ 0 := mul_ne_zero
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hA) (pow_ne_zero _ RatFunc.X_ne_zero)
  rw [← smul_eq_zero_iff_right hn,Finset.smul_sum,hQ]
  apply Expansion.zero_iff
  refine Expansion.sum _ fun i => ?_
  have he := (h.falling i.val).polynomial (P i * X^(m-i.val))
  rw [map_mul,map_pow,RatFunc.algebraMap_X,hP,smul_smul,
    mul_assoc _ (z^(m-i.val)),← pow_add,Nat.sub_add_cancel (by omega : i.val ≤ m)] at he
  rw [smul_smul,mul_right_comm]
  exact he

private theorem constant_solution {R : Fin (m+1) → QK} {u : ℕ → ℚ}
    (h : RationalOperatorAnnihilates R (PowerSeries.mk u)) :
    ∃ p : L[X], Expansion p (constantSeries u) ∧ (∑ i, R i • (polynomialConnection.deriv^[i.val]) p) = 0 := by
  let g := PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk u)
  let p : L[X] := C (emb g)
  refine ⟨p,?_,?_⟩
  · intro n i
    by_cases hi : i = 0
    · subst i
      rw [show p.coeff 0 = (g:L) from (by simp [p] : p.coeff 0 = emb g),PowerSeries.coeff_coe]
      by_cases hn : n < 0
      · simp [hn]
      · simp [g,constantSeries_apply,hn,show n.natAbs = n.toNat by omega]
    · simp [p,constantSeries_apply,coeff_C,hi]
  · have hd (j : ℕ) : (polynomialConnection.deriv^[j]) p = C (emb ((PowerSeries.derivative ℂ)^[j] g)) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
        change Differential.implicitDeriv (C x⁻¹) (C _) = _
        rw [Differential.implicitDeriv_C]
        exact congrArg C (deriv_emb _)
    have hc := operatorValue_complex (R := R) (f := PowerSeries.mk u) («z» := 0)
      (by rw [map_zero]; exact h)
    rw [map_zero,map_zero] at hc
    simp only [hd,Algebra.smul_def,Polynomial.algebraMap_apply,← map_mul,← map_sum]
    exact (congrArg C hc).trans (map_zero C)

local notation "realization" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {V : Type} [AddCommGroup V] [Module QK V] {E : Connection QK V} {b : ℕ}

theorem residue_bound_transfer (h : ResidueBound E b) {R : Fin (m+1) → QK}
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf E)
    (p : L[X]) (hp : (∑ i, R i • (polynomialConnection.deriv^[i.val]) p) = 0) (i : ℕ) (hi : b ≤ i) :
    p.coeff i = 0 := by
  have hd (j : ℕ) : realization ((polynomialConnection.deriv^[j]) p) =
      (QuarticJet.Frobenius.logDerivative^[j]) (realization p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact realization_derivative _
  have hv := congrArg realization hp
  simp only [map_sum,Algebra.smul_def,map_mul,realization_scalar,hd,map_zero] at hv
  obtain ⟨f,hf,he⟩ := scalar_log_solution (P := R) p hv
  rw [← he]
  exact (h.subquotient hsub).coeff_eq_zero hf _ i hi

/-- A logarithmic Taylor solution of length s gives a solution of
the original scalar equation with exact logarithmic degree s−1. -/
theorem polynomial_of_long_solution {s : ℕ} {u : ℕ → ℚ} {R : Fin (m+1) → QK}
    (hR : RationalOperatorAnnihilates R (PowerSeries.mk u))
    (hlong : ∀ {d : ℕ} {Q : Fin (d+1) → ℚ[X]}, applyOperator Q (constantSeries u) = 0 →
      ∃ f, applyOperator Q f = 0 ∧ derivative^[s-1] (f 0) ≠ 0 ∧
        ∀ n, derivative^[s] (f n) = 0) :
    ∃ q : L[X], (∑ i, R i • (polynomialConnection.deriv^[i.val]) q) = 0 ∧
      q.natDegree ≤ s-1 ∧ q.coeff (s-1) ≠ 0 := by
  obtain ⟨p,hp,he⟩ := constant_solution hR
  obtain ⟨d,Q,hQ⟩ := logarithmic_transfer R
  obtain ⟨f,hf,hf0,hs⟩ := hlong ((hQ _ _ hp).mp he)
  have hdeg (n : ℕ) : f n = 0 ∨ (f n).natDegree < s :=
    (iterate_derivative_zero_iff _ _).mp (hs n)
  have hbound (n i : ℕ) (hi : s ≤ i) : (f n).coeff i = 0 := by
    rcases hdeg n with hn|hn
    · rw [hn,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨q,hq⟩ := Expansion.exists_of_bound hbound
  have hdeg' : q.natDegree ≤ s-1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    ext n
    simp [hq n i,hbound _ i (by omega)]
  refine ⟨q,(hQ _ _ hq).mpr hf,hdeg',?_⟩
  intro heq
  apply hf0
  ext i
  have hv := hq.nat 0 (i+(s-1))
  have hv0 : q.coeff (i+(s-1)) = 0 := by
    by_cases hi : i = 0
    · simpa [hi] using heq
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hv0,HahnSeries.coeff_zero] at hv
  have hv' : (f 0).coeff (i+(s-1)) = 0 := by exact_mod_cast hv.symm
  rw [coeff_iterate_derivative,hv',coeff_zero,smul_zero]

/-- A common logarithmic solution of length s for every Euler
equation on a Taylor input gives a lower bound on every ambient
normalized lattice containing any rational equation of the input. -/
theorem residue_bound_of_long_solution {s : ℕ} {u : ℕ → ℚ}
    (h : ResidueBound E b) {R : Fin (m+1) → QK}
    (hR : RationalOperatorAnnihilates R (PowerSeries.mk u))
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf E)
    (hlong : ∀ {d : ℕ} {Q : Fin (d+1) → ℚ[X]}, applyOperator Q (constantSeries u) = 0 →
      ∃ f, applyOperator Q f = 0 ∧ derivative^[s-1] (f 0) ≠ 0 ∧
        ∀ n, derivative^[s] (f n) = 0) : s ≤ b := by
  obtain ⟨q,hq,_,hn⟩ := polynomial_of_long_solution hR hlong
  by_contra! hlt
  exact hn (residue_bound_transfer h hsub q hq _ (by omega))

theorem ordinary_long_solution {s : ℕ} (hs : 0 < s) {Q : Fin (d+1) → ℚ[X]}
    (h0 : applyOperator Q (constantSeries (fun n => (ordinary (s+1) n : ℚ))) = 0) :
    ∃ f, applyOperator Q f = 0 ∧ derivative^[s-1] (f 0) ≠ 0 ∧
      ∀ n, derivative^[s] (f n) = 0 := by
  rw [ordinary_input] at h0
  obtain ⟨f,c,hc,hf,hc0,hs⟩ := longest_solution hs (by norm_num) h0
  refine ⟨f,hf,?_,fun n => ?_⟩
  · intro hz
    rw [← iterate_logDerivative_apply,hc0,← ordinary_input,Pi.smul_apply,constantSeries_apply] at hz
    exact hc ((smul_eq_zero.mp hz).resolve_right (by simp [ordinary]))
  · rw [← iterate_logDerivative_apply,hs]
    rfl

/-- Every ordinary seed, in any exponent at least two, forces
a normalized zero-exponent block of size at least r−1 on each
ambient connection containing its scalar equation as a subquotient. -/
theorem ordinary_residue_lower_bound {r : ℕ} (hr : 2 ≤ r) (h : ResidueBound E b)
    {R : Fin (m+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf E) :
    r-1 ≤ b := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact residue_bound_of_long_solution (s := s) (u := fun n => (ordinary (s+1) n : ℚ))
    h hR hsub (ordinary_long_solution (by omega))

/-- The same normalized lower bound for every alternating seed, over
the original variable without any extension by a square root. -/
theorem alternating_residue_lower_bound {r : ℕ} (hr : 2 ≤ r) (h : ResidueBound E b)
    {R : Fin (m+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf E) :
    r-1 ≤ b := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact residue_bound_of_long_solution (s := s) (u := fun n => (alternating (s+1) n : ℚ))
    h hR hsub (alternating_long_solution (by omega))

end
end BinomialPowerSums.GeometricObstruction
