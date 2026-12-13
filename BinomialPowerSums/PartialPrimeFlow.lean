import BinomialPowerSums.ParabolicPolynomial

/-! # Polynomial curves of partial prime operations

The additive rule, the Leibniz rule and uniqueness of the image of zero
propagate polynomial relations along a prime operation, independently of
the arithmetic weight of its prime block.  Silence is required precisely
on the coefficient subalgebra used in the independence statement.
-/

namespace BinomialPowerSums.PartialPrimeFlow
open PowerSeries PrimeJet
open scoped PowerSeries
noncomputable section

/-- A partial derivation graph on rational power series. Totality is not assumed. -/
structure Operation where
  graph : ℚ⟦X⟧ → ℚ⟦X⟧ → Prop
  zero : graph 0 0
  add : ∀ {x a y b}, graph x a → graph y b → graph (x+y) (a+b)
  mul : ∀ {x a y b}, graph x a → graph y b → graph (x*y) (a*y+x*b)
  zero_image : ∀ {a}, graph 0 a → a=0

namespace Operation
variable (D : Operation)

private theorem cast_succ_ne_zero (n : ℕ) : (n : ℚ⟦X⟧)+1≠0 := by
  intro h
  have e := congrArg (constantCoeff (R := ℚ)) h
  simp only [map_add, map_natCast, map_one, map_zero] at e
  exact (by positivity : (n+1 : ℚ)≠0) e

private theorem graph_sum {ι : Type*} (s : Finset ι)
    (x y : ι → ℚ⟦X⟧) (h : ∀ i∈s, D.graph (x i) (y i)) :
    D.graph (∑ i∈s, x i) (∑ i∈s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      D.add (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Coefficientwise application of the partial operation. -/
def PolyGraph (P Q : Polynomial ℚ⟦X⟧) : Prop :=
  ∀ n, D.graph (P.coeff n) (Q.coeff n)

/-- A polynomial integral curve of the graph. -/
def Flow (P : Polynomial ℚ⟦X⟧) : Prop := D.PolyGraph P P.derivative

/-- Complex coefficients are tested by all rational-linear projections. -/
def ComplexFlow (P : Polynomial ℂ⟦X⟧) : Prop :=
  ∀ (φ : Module.Dual ℚ ℂ) n,
    D.graph (project φ (P.coeff n)) (project φ (P.derivative.coeff n))

/-- Silence on the precise coefficient subalgebra. -/
def Silent (S : Subalgebra ℂ ℂ⟦X⟧) : Prop :=
  ∀ c∈S, ∀ φ : Module.Dual ℚ ℂ, D.graph (project φ c) 0

theorem PolyGraph.add {P Q U V : Polynomial ℚ⟦X⟧}
    (h : D.PolyGraph P Q) (g : D.PolyGraph U V) : D.PolyGraph (P+U) (Q+V) := by
  intro n
  simpa using D.add (h n) (g n)

theorem PolyGraph.mul {P Q U V : Polynomial ℚ⟦X⟧}
    (h : D.PolyGraph P Q) (g : D.PolyGraph U V) : D.PolyGraph (P*U) (Q*U+P*V) := by
  intro n
  have ht := D.graph_sum (Finset.HasAntidiagonal.antidiagonal n)
    (fun ij => P.coeff ij.1 * U.coeff ij.2)
    (fun ij => Q.coeff ij.1 * U.coeff ij.2 + P.coeff ij.1 * V.coeff ij.2)
    (fun ij _ => D.mul (h ij.1) (g ij.2))
  simpa only [Polynomial.coeff_mul, Polynomial.coeff_add, Finset.sum_add_distrib] using ht

theorem Flow.add {P Q : Polynomial ℚ⟦X⟧} (h : D.Flow P) (g : D.Flow Q) : D.Flow (P+Q) := by
  simpa only [Flow, Polynomial.derivative_add] using PolyGraph.add D h g

theorem Flow.mul {P Q : Polynomial ℚ⟦X⟧} (h : D.Flow P) (g : D.Flow Q) : D.Flow (P*Q) := by
  simpa only [Flow, Polynomial.derivative_mul] using PolyGraph.mul D h g

theorem Flow.constant {c : ℚ⟦X⟧} (h : D.graph c 0) : D.Flow (Polynomial.C c) := by
  intro n
  by_cases hn : n=0
  · subst n; simpa using h
  · simpa [Polynomial.coeff_C, hn] using D.zero

/-- A polynomial integral curve is determined by its constant coefficient. -/
theorem Flow.eq_zero {P : Polynomial ℚ⟦X⟧} (h : D.Flow P) (h₀ : P.coeff 0=0) : P=0 := by
  have hc (n : ℕ) : P.coeff n=0 := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have ht := h n
      rw [ih] at ht
      have hz := D.zero_image ht
      rw [Polynomial.coeff_derivative] at hz
      exact (mul_eq_zero.mp hz).resolve_right (cast_succ_ne_zero n)
  apply Polynomial.ext
  intro n
  simpa using hc n

theorem ComplexFlow.add {P Q : Polynomial ℂ⟦X⟧} (h : D.ComplexFlow P)
    (g : D.ComplexFlow Q) : D.ComplexFlow (P+Q) := by
  intro φ n
  simpa only [Polynomial.coeff_add, Polynomial.derivative_add, map_add] using D.add (h φ n) (g φ n)

theorem ComplexFlow.constant {S : Subalgebra ℂ ℂ⟦X⟧} (hS : D.Silent S)
    {c : ℂ⟦X⟧} (hc : c∈S) : D.ComplexFlow (Polynomial.C c) := by
  intro φ n
  by_cases hn : n=0
  · subst n
    simpa using hS c hc φ
  · simpa [Polynomial.coeff_C, hn] using D.zero

theorem ComplexFlow.mul_rational {P : Polynomial ℂ⟦X⟧} {Q : Polynomial ℚ⟦X⟧}
    (h : D.ComplexFlow P) (g : D.Flow Q) :
    D.ComplexFlow (P * Polynomial.map liftQ Q) := by
  intro φ n
  have ht := D.graph_sum (Finset.HasAntidiagonal.antidiagonal n)
    (fun ij => project φ (P.coeff ij.1) * Q.coeff ij.2)
    (fun ij => project φ (P.derivative.coeff ij.1) * Q.coeff ij.2 +
      project φ (P.coeff ij.1) * Q.derivative.coeff ij.2)
    (fun ij _ => D.mul (h φ ij.1) (g ij.2))
  simpa only [Polynomial.derivative_mul, Polynomial.derivative_map,
    Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_map,
    map_add, map_sum, proj_mul, Finset.sum_add_distrib] using ht

theorem ComplexFlow.eq_zero {P : Polynomial ℂ⟦X⟧} (h : D.ComplexFlow P)
    (h₀ : P.coeff 0=0) : P=0 := by
  have hc (n : ℕ) : P.coeff n=0 := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      apply FullPrimeBlocks.project_separates
      intro φ
      have ht := h φ n
      rw [ih, map_zero] at ht
      have hz := D.zero_image ht
      rw [Polynomial.coeff_derivative] at hz
      have he : project φ (P.coeff (n+1)*(n+1)) = project φ (P.coeff (n+1))*(n+1) := by
        simpa using proj_mul φ (P.coeff (n+1)) (n+1)
      rw [he] at hz
      exact (mul_eq_zero.mp hz).resolve_right (cast_succ_ne_zero n)
  apply Polynomial.ext
  intro n
  simpa using hc n

/-- Polynomial evaluation with silent coefficients preserves integral curves. -/
theorem ComplexFlow.eval {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧) (hS : D.Silent S)
    (v : ι → Polynomial ℚ⟦X⟧) (hv : ∀ i, D.Flow (v i)) (P : MvPolynomial ι S) :
    D.ComplexFlow (MvPolynomial.eval₂Hom
      (Polynomial.C.comp S.val.toRingHom) (fun i => Polynomial.map liftQ (v i)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using ComplexFlow.constant D hS c.property
  | add P Q hp hq => simpa using ComplexFlow.add D hp hq
  | mul_X P i hp => simpa using ComplexFlow.mul_rational D hp (hv i)

/-- Every polynomial relation over the silent subalgebra persists along the curves. -/
theorem relation_flow {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧) (hS : D.Silent S)
    (v : ι → Polynomial ℚ⟦X⟧) (hv : ∀ i, D.Flow (v i)) (P : MvPolynomial ι S)
    (hP : (MvPolynomial.eval₂Hom
      (Polynomial.C.comp S.val.toRingHom) (fun i => Polynomial.map liftQ (v i)) P).coeff 0=0) :
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp S.val.toRingHom) (fun i => Polynomial.map liftQ (v i)) P=0 :=
  ComplexFlow.eq_zero D (ComplexFlow.eval D S hS v hv P) hP

/-- Constant velocities give linear integral curves. -/
theorem linear_flow {x a : ℚ⟦X⟧} (hx : D.graph x a) (ha : D.graph a 0) :
    D.Flow (Polynomial.C x + Polynomial.monomial 1 a) := by
  intro n
  rw [Polynomial.coeff_derivative]
  rcases n with _ | _ | n
  · simpa [Polynomial.coeff_monomial] using hx
  · simpa [Polynomial.coeff_monomial] using ha
  · simpa [Polynomial.coeff_monomial] using D.zero

private theorem linear_eval_ne_zero {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧)
    (b : ι → ℂ⟦X⟧) (hb : AlgebraicIndependent S b) (v : ι → Polynomial ℂ⟦X⟧)
    (hv : ∀ i, ParabolicPolynomial.Leading (v i) 1 (b i))
    {P : MvPolynomial ι S} (hP : P≠0) :
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap S ℂ⟦X⟧)) v P≠0 := by
  let w : Option ι → Polynomial ℂ⟦X⟧ := fun i => i.elim (Polynomial.monomial 2 1) v
  have hw : ParabolicPolynomial.Leading (w none) 2 (algebraMap S ℂ⟦X⟧ 1) := by
    exact ⟨Polynomial.natDegree_monomial_le _, by simp [w]⟩
  have hr : MvPolynomial.rename some P≠0 := by
    intro h
    apply hP
    apply MvPolynomial.rename_injective (R := S) some (Option.some_injective ι)
    simpa using h
  have h := ParabolicPolynomial.eval_ne_zero (1 : S) one_ne_zero b hb w hw (fun i => hv i) hr
  simpa only [MvPolynomial.eval₂Hom_rename, Function.comp_def, w, Option.elim_some] using h

/-- Independent invariant velocities imply independence of the initial
coordinates for any index type, including infinite families. -/
theorem linear_independent {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧) (hS : D.Silent S)
    (x b : ι → ℚ⟦X⟧) (hx : ∀ i, D.graph (x i) (b i)) (hb₀ : ∀ i, D.graph (b i) 0)
    (hb : AlgebraicIndependent S (fun i => liftQ (b i))) :
    AlgebraicIndependent S (fun i => liftQ (x i)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hn
  let v : ι → Polynomial ℚ⟦X⟧ := fun i => Polynomial.C (x i) + Polynomial.monomial 1 (b i)
  let e : MvPolynomial ι S →+* Polynomial ℂ⟦X⟧ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp S.val.toRingHom)
      (fun i => Polynomial.map liftQ (v i))
  have he : Polynomial.constantCoeff.comp e =
      (MvPolynomial.aeval (R := S) (fun i => liftQ (x i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [e]
    · intro i; simp [e, v, Polynomial.constantCoeff]
  have hz : e P=0 := by
    apply relation_flow D S hS v (fun i => D.linear_flow (hx i) (hb₀ i)) P
    change (Polynomial.constantCoeff.comp e) P=0
    rw [he]
    exact hP
  apply linear_eval_ne_zero S (fun i => liftQ (b i)) hb
    (fun i => Polynomial.map liftQ (v i)) ?_ hn hz
  intro i
  constructor
  · apply Polynomial.natDegree_map_le.trans
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp [Polynomial.natDegree_C]
    · exact Polynomial.natDegree_monomial_le _
  · simp [v]

end Operation
end
end BinomialPowerSums.PartialPrimeFlow
