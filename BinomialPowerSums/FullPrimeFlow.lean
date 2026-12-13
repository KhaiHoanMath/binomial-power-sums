import BinomialPowerSums.FullPrimeJacobian

/-! # Polynomial flows of the first full-prime operation

The first prime block is a partial derivation. A polynomial whose coefficient
sequence follows this derivation is determined by its constant coefficient.
This remains true for complex coefficients after every rational-linear
projection, so polynomial relations over any subalgebra of the silent
coefficient ring persist along polynomial integral curves.
-/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries PrimeJet
open scoped PowerSeries
noncomputable section

private theorem first_zero : First (0 : ℚ⟦X⟧) 0 :=
  (Both.const (zero_mem (rationalRing window 0))).toFirst

private theorem cast_succ_ne_zero (n : ℕ) : (n : ℚ⟦X⟧)+1≠0 := by
  intro h
  have e := congrArg (constantCoeff (R := ℚ)) h
  simp only [map_add,map_natCast,map_one,map_zero] at e
  have hn : (n+1 : ℚ)≠0 := by positivity
  exact hn e

/-- Rational constants belong to the silent coefficient ring. -/
theorem rational_constant_mem (c : ℚ) : PowerSeries.C c∈rationalRing window 0 := by
  intro d
  filter_upwards [Filter.eventually_gt_atTop c.den] with p hp _ hd n _
  by_cases hn : n=0
  · subst n
    simpa [PowerSeries.coeff_C,PrimeJet.allowance] using (den_zero_of_lt hp).le
  · simp [PowerSeries.coeff_C,hn,denExponent,PrimeJet.allowance]

theorem First.rational_constant (c : ℚ) : First (PowerSeries.C c) 0 :=
  (Both.const (rational_constant_mem c)).toFirst

private theorem first_sum {ι : Type*} (s : Finset ι)
    (x y : ι → ℚ⟦X⟧) (h : ∀ i ∈ s, First (x i) (y i)) :
    First (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using first_zero
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Coefficientwise graph of the first prime operation. -/
def FirstPoly (P Q : Polynomial ℚ⟦X⟧) : Prop :=
  ∀ n, First (P.coeff n) (Q.coeff n)

/-- A polynomial integral curve of the first prime operation. -/
def Flow (P : Polynomial ℚ⟦X⟧) : Prop := FirstPoly P P.derivative

/-- Complex integral curves are tested by all rational-linear projections. -/
def ComplexFlow (P : Polynomial ℂ⟦X⟧) : Prop :=
  ∀ (φ : Module.Dual ℚ ℂ) n,
    First (project φ (P.coeff n)) (project φ (P.derivative.coeff n))

theorem FirstPoly.add {P Q U V : Polynomial ℚ⟦X⟧}
    (h : FirstPoly P Q) (g : FirstPoly U V) : FirstPoly (P+U) (Q+V) := by
  intro n
  simpa using (h n).add (g n)

theorem FirstPoly.mul {P Q U V : Polynomial ℚ⟦X⟧}
    (h : FirstPoly P Q) (g : FirstPoly U V) : FirstPoly (P*U) (Q*U+P*V) := by
  intro n
  have ht := first_sum (Finset.HasAntidiagonal.antidiagonal n)
    (fun ij => P.coeff ij.1 * U.coeff ij.2)
    (fun ij => Q.coeff ij.1 * U.coeff ij.2 + P.coeff ij.1 * V.coeff ij.2)
    (fun ij _ => (h ij.1).mul (g ij.2))
  simpa only [Polynomial.coeff_mul, Polynomial.coeff_add, Finset.sum_add_distrib] using ht

theorem Flow.add {P Q : Polynomial ℚ⟦X⟧} (h : Flow P) (g : Flow Q) :
    Flow (P+Q) := by
  simpa only [Flow, Polynomial.derivative_add] using FirstPoly.add h g

theorem Flow.mul {P Q : Polynomial ℚ⟦X⟧} (h : Flow P) (g : Flow Q) :
    Flow (P*Q) := by
  simpa only [Flow, Polynomial.derivative_mul] using FirstPoly.mul h g

theorem Flow.constant {c : ℚ⟦X⟧} (h : First c 0) : Flow (Polynomial.C c) := by
  intro n
  by_cases hn : n=0
  · subst n; simpa using h
  · simpa [Polynomial.coeff_C,hn] using first_zero

/-- A polynomial integral curve vanishing at time zero vanishes identically. -/
theorem Flow.eq_zero {P : Polynomial ℚ⟦X⟧} (h : Flow P) (h₀ : P.coeff 0=0) :
    P=0 := by
  have hc (n : ℕ) : P.coeff n=0 := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have ht := h n
      rw [ih] at ht
      have hz := ht.val.zero
      rw [Polynomial.coeff_derivative] at hz
      exact (mul_eq_zero.mp hz).resolve_right (cast_succ_ne_zero n)
  apply Polynomial.ext
  intro n
  simpa using hc n

theorem ComplexFlow.add {P Q : Polynomial ℂ⟦X⟧} (h : ComplexFlow P)
    (g : ComplexFlow Q) : ComplexFlow (P+Q) := by
  intro φ n
  simpa only [Polynomial.coeff_add,Polynomial.derivative_add,map_add] using (h φ n).add (g φ n)

theorem ComplexFlow.constant {c : ℂ⟦X⟧} (h : c∈baseRing) :
    ComplexFlow (Polynomial.C c) := by
  intro φ n
  by_cases hn : n=0
  · subst n
    simpa using (Both.const (project_mem h φ)).toFirst
  · simpa [Polynomial.coeff_C,hn] using first_zero

/-- Multiplication by a rational integral curve respects projected flows. -/
theorem ComplexFlow.mul_rational {P : Polynomial ℂ⟦X⟧} {Q : Polynomial ℚ⟦X⟧}
    (h : ComplexFlow P) (g : Flow Q) :
    ComplexFlow (P * Polynomial.map liftQ Q) := by
  intro φ n
  have ht := first_sum (Finset.HasAntidiagonal.antidiagonal n)
    (fun ij => project φ (P.coeff ij.1) * Q.coeff ij.2)
    (fun ij => project φ (P.derivative.coeff ij.1) * Q.coeff ij.2 +
      project φ (P.coeff ij.1) * Q.derivative.coeff ij.2)
    (fun ij _ => (h φ ij.1).mul (g ij.2))
  simpa only [Polynomial.derivative_mul, Polynomial.derivative_map,
    Polynomial.coeff_add,Polynomial.coeff_mul,Polynomial.coeff_map,
    map_add,map_sum,proj_mul,Finset.sum_add_distrib] using ht

/-- Rational-linear projections separate complex series. -/
theorem project_separates {w : ℂ⟦X⟧}
    (h : ∀ φ : Module.Dual ℚ ℂ, project φ w=0) : w=0 := by
  by_contra hw
  have he : ∃ n, coeff n w≠0 := by
    by_contra! hn
    exact hw (by ext n; simp [hn])
  obtain ⟨n,hn⟩ := he
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  exact hφ (by rw [← coeff_project,h φ,map_zero])

theorem ComplexFlow.eq_zero {P : Polynomial ℂ⟦X⟧} (h : ComplexFlow P)
    (h₀ : P.coeff 0=0) : P=0 := by
  have hc (n : ℕ) : P.coeff n=0 := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      apply project_separates
      intro φ
      have ht := h φ n
      rw [ih,map_zero] at ht
      have hz := ht.val.zero
      rw [Polynomial.coeff_derivative] at hz
      have he : project φ (P.coeff (n+1)*(n+1)) = project φ (P.coeff (n+1))*(n+1) := by
        simpa using proj_mul φ (P.coeff (n+1)) (n+1)
      rw [he] at hz
      exact (mul_eq_zero.mp hz).resolve_right (cast_succ_ne_zero n)
  apply Polynomial.ext
  intro n
  simpa using hc n

/-- Evaluation of a polynomial with silent complex coefficients along rational flows. -/
theorem ComplexFlow.eval {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧) (hS : S≤baseRing)
    (v : ι → Polynomial ℚ⟦X⟧) (hv : ∀ i, Flow (v i)) (P : MvPolynomial ι S) :
    ComplexFlow (MvPolynomial.eval₂Hom
      (Polynomial.C.comp S.val.toRingHom) (fun i => Polynomial.map liftQ (v i)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa using ComplexFlow.constant (hS c.property)
  | add P Q hp hq => simpa using hp.add hq
  | mul_X P i hp =>
    simpa using hp.mul_rational (hv i)

/-- Every polynomial relation with silent coefficients persists along the flow. -/
theorem relation_flow {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧) (hS : S≤baseRing)
    (v : ι → Polynomial ℚ⟦X⟧) (hv : ∀ i, Flow (v i)) (P : MvPolynomial ι S)
    (hP : (MvPolynomial.eval₂Hom
      (Polynomial.C.comp S.val.toRingHom) (fun i => Polynomial.map liftQ (v i)) P).coeff 0=0) :
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp S.val.toRingHom) (fun i => Polynomial.map liftQ (v i)) P=0 :=
  (ComplexFlow.eval S hS v hv P).eq_zero hP

/-- A quadratic integral curve; `c` is half its constant acceleration. -/
def parabolic (x a c : ℚ⟦X⟧) : Polynomial ℚ⟦X⟧ :=
  Polynomial.C x + Polynomial.monomial 1 a + Polynomial.monomial 2 c

theorem parabolic_flow {x a c : ℚ⟦X⟧} (hx : First x a)
    (ha : First a (2*c)) (hc : First c 0) : Flow (parabolic x a c) := by
  intro n
  rw [Polynomial.coeff_derivative]
  rcases n with _ | _ | _ | n
  · simpa [parabolic,Polynomial.coeff_monomial] using hx
  · convert ha using 1 <;> simp [parabolic,Polynomial.coeff_monomial]; ring
  · simpa [parabolic,Polynomial.coeff_monomial] using hc
  · simpa [parabolic,Polynomial.coeff_monomial] using first_zero

/-- Linear integral curves with constant velocity. -/
theorem linear_flow {x a : ℚ⟦X⟧} (hx : First x a) (ha : First a 0) :
    Flow (Polynomial.C x + Polynomial.monomial 1 a) := by
  simpa [parabolic] using parabolic_flow hx (by simpa using ha) first_zero

/-- The normalized quadratic flow with unit acceleration. -/
theorem unit_parabolic_flow {x a : ℚ⟦X⟧} (hx : First x a) (ha : First a 1) :
    Flow (parabolic x a (PowerSeries.C (1/2))) := by
  apply parabolic_flow hx
  · convert ha using 1
    rw [two_mul,← map_add]
    norm_num
  · exact First.rational_constant _

end
end BinomialPowerSums.FullPrimeBlocks
