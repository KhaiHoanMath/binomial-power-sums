import BinomialPowerSums.QuarticMonodromy
import BinomialPowerSums.HigherLogConstants
import BinomialPowerSums.FifthFrobeniusBlock

-- SOURCE: BinomialPowerSums/GeometricObstruction.lean

/-! # A residue obstruction on horizontal subquotients over ℚ(z)

Let θ = z∇. Suppose a bounded set spanning after powers of z satisfies
θᵇ ∏ (θ − aᵢ) M ⊆ z M, where the rational aᵢ are nonintegral.
This is the residue polynomial of a normalized logarithmic lattice, with
multiplicity b at zero. Every solution of every horizontal subquotient
in ℂ((z))[log z] then has logarithmic degree strictly below b.

The proof works in the Laurent field used for the ordinary quartic and
fifth-power seeds. It requires neither a full solution field for the
ambient connection nor a lift of an automorphism to such a field.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator Polynomial
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {V W : Type*} [AddCommGroup V] [Module QK V] [AddCommGroup W] [Module QK W]

/-- Euler derivative with a rational scalar subtracted. -/
def shift (D : Connection QK V) (a : ℚ) (v : V) : V :=
  (RatFunc.X : QK) • D.deriv v - (a : QK) • v

/-- Application of an indicial polynomial given by its list of roots. -/
def factors (D : Connection QK V) : List ℚ → V → V
  | [] => id
  | a :: s => fun v => shift D a (factors D s v)

/-- Uniform lower bound in Laurent degree under linear tests. -/
def Bounded (M : Set V) : Prop :=
  ∀ f : V →ₗ[QK] L[X], ∃ m : ℤ, ∀ v ∈ M, ∀ n : ℤ, n < m →
    ∀ i : ℕ, ((f v).coeff i).coeff n = 0

/-- The portion of a normalized residue bound needed for the obstruction.
The witnessing set need not be a free lattice or even closed under addition. -/
def ResidueBound (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ (M : Set V) (s : List ℚ), Bounded M ∧
    (∀ v : V, ∃ k : ℕ, (RatFunc.X : QK)^k • v ∈ M) ∧
    (∀ a ∈ s, ∀ n : ℤ, (n : ℚ) ≠ a) ∧
    ∀ v ∈ M, ∃ w ∈ M,
      factors D (List.replicate b 0 ++ s) v = (RatFunc.X : QK) • w

/-- A solution polynomial in the logarithm, with Laurent coefficients. -/
def LogSolution (D : Connection QK V) (f : V →ₗ[QK] L[X]) : Prop :=
  ∀ v, f (D.deriv v) = Differential.implicitDeriv (C x⁻¹) (f v)

variable {D : Connection QK V} {E : Connection QK W} {b : ℕ}

theorem factors_horizontal {π : V →ₗ[QK] W} (hπ : D.Horizontal E π)
    (s : List ℚ) (v : V) : π (factors D s v) = factors E s (π v) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [factors, shift, map_sub, map_smul, map_smul, hπ, ih]; rfl

theorem ResidueBound.restrict (h : ResidueBound D b) {S : Submodule QK V}
    (hS : D.Stable S) : ResidueBound (D.restrict S hS) b := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  refine ⟨S.subtype ⁻¹' M, s, ?_, fun v => hspan v.val, hs, ?_⟩
  · intro f
    obtain ⟨g, rfl⟩ := f.exists_extend
    obtain ⟨m,hm⟩ := hM g
    exact ⟨m,fun v hv => hm v.val hv⟩
  · intro v hv
    obtain ⟨w,hw,he⟩ := hres v.val hv
    have hsub : (D.restrict S hS).Horizontal D S.subtype := fun _ => rfl
    have ht := (factors_horizontal hsub (List.replicate b 0 ++ s) v).trans he
    have hwS : w ∈ S := by
      have hw' : (RatFunc.X : QK) • w ∈ S := ht ▸ (factors _ _ v).property
      simpa [smul_smul, RatFunc.X_ne_zero] using S.smul_mem (RatFunc.X : QK)⁻¹ hw'
    exact ⟨⟨w,hwS⟩,hw,Subtype.ext ht⟩

theorem ResidueBound.quotient (h : ResidueBound D b) (π : V →ₗ[QK] W)
    (hπ : D.Horizontal E π) (hsur : Function.Surjective π) : ResidueBound E b := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  refine ⟨π '' M,s,?_,?_,hs,?_⟩
  · intro f
    obtain ⟨m,hm⟩ := hM (f.comp π)
    refine ⟨m,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm v hv
  · intro w
    obtain ⟨v,rfl⟩ := hsur w
    obtain ⟨k,hk⟩ := hspan v
    exact ⟨k,_,hk,map_smul π _ v⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,he⟩ := hres v hv
    exact ⟨π w,⟨w,hw,rfl⟩, by rw [← factors_horizontal hπ,he,map_smul]⟩

/-- This residue bound descends to subquotients without any solution extension. -/
theorem ResidueBound.subquotient (h : ResidueBound D b) (hE : E.IsSubquotientOf D) :
    ResidueBound E b := by
  obtain ⟨S,hS,π,hπ,hsur⟩ := hE
  exact (h.restrict hS).quotient π hπ hsur

private theorem parameter : algebraMap QK L RatFunc.X = x := by
  change baseMap RatFunc.X = x
  rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
  rfl

private theorem parameter_coeff (u : L) (n : ℤ) : (x * u).coeff n = u.coeff (n-1) := by
  rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X,
    HahnSeries.coeff_single_mul,one_mul]

private theorem scalar_coeff (c : ℂ) (u : L) (n : ℤ) :
    (algebraMap ℂ L c * u).coeff n = c * u.coeff n := by
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]

variable {f : V →ₗ[QK] L[X]}

theorem LogSolution.coeff_shift (hf : LogSolution D f) (v : V) (a : ℚ) (n : ℤ) (i : ℕ) :
    ((f (shift D a v)).coeff i).coeff n =
      ((n : ℂ) - a) * ((f v).coeff i).coeff n +
        (i+1 : ℂ) * ((f v).coeff (i+1)).coeff n := by
  have hr : algebraMap QK L (a : QK) = algebraMap ℂ L (a : ℂ) := by
    rw [map_ratCast,map_ratCast]
  have hn : (i : L) + 1 = algebraMap ℂ L ((i : ℂ)+1) := by
    rw [map_add,map_natCast,map_one]
  have hθ (u : L) : (x * u′).coeff n = n * u.coeff n := by
    rw [parameter_coeff,FormalLog.Constants.laurent_derivative]
    simp [zsmul_eq_mul]
  have hp (p : L[X]) : (Differential.implicitDeriv (C x⁻¹) p).coeff i =
      (p.coeff i)′ + x⁻¹ * (p.coeff (i+1) * (i+1)) := by
    simp [Differential.implicitDeriv, Polynomial.coeff_derivative]
  rw [shift,map_sub,map_smul,map_smul,hf,Polynomial.coeff_sub,
    Polynomial.coeff_smul,Polynomial.coeff_smul,hp,Algebra.smul_def,Algebra.smul_def,
    parameter,hr,mul_add,← mul_assoc x x⁻¹,mul_inv_cancel₀ x_ne,one_mul,
    mul_comm _ ((i : L) + 1),hn,HahnSeries.coeff_sub,HahnSeries.coeff_add,
    hθ,scalar_coeff,scalar_coeff]
  ring

/-- A Laurent slice with no logarithm powers of degree at least k. -/
private def Below (f : V →ₗ[QK] L[X]) (v : V) (n : ℤ) (k : ℕ) : Prop :=
  ∀ i ≥ k, ((f v).coeff i).coeff n = 0

private theorem below_shift (hf : LogSolution D f) {v : V} {a : ℚ} {n : ℤ} {k : ℕ}
    (ha : (n : ℚ) ≠ a) (h : Below f (shift D a v) n k) : Below f v n k := by
  have hne : (n : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha)
  intro i hi
  let d := (f v).natDegree
  by_cases hd : d < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd,HahnSeries.coeff_zero]
  suffices ∀ j ≤ d+1, k ≤ j → ((f v).coeff j).coeff n = 0 from this i (by omega) hi
  intro j hj
  induction j, hj using Nat.decreasingInduction with
  | self =>
    intro _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show (f v).natDegree < d+1 from Nat.lt_succ_self _),
      HahnSeries.coeff_zero]
  | of_succ j _ ih =>
    intro hj
    have he := h j hj
    rw [hf.coeff_shift, ih (by omega),mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hne

private theorem below_factors (hf : LogSolution D f) {s : List ℚ} {v : V} {n : ℤ} {k : ℕ}
    (hs : ∀ a ∈ s, (n : ℚ) ≠ a) (h : Below f (factors D s v) n k) : Below f v n k := by
  induction s with
  | nil => exact h
  | cons a s ih =>
    apply ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    rw [factors] at h
    exact below_shift hf (hs a (List.mem_cons_self ..)) h

private theorem below_zeros (hf : LogSolution D f) {s : List ℚ} {v : V} {k : ℕ}
    (h : Below f (factors D (List.replicate b 0 ++ s) v) 0 k) :
    Below f (factors D s v) 0 (k+b) := by
  induction b generalizing k with
  | zero => exact h
  | succ b ih =>
    rw [show k + (b+1) = k+1+b by omega]
    apply ih
    rintro (_|i) hi
    · omega
    have he := h i (by omega)
    rw [List.replicate_succ,List.cons_append,factors,hf.coeff_shift,
      Int.cast_zero,Rat.cast_zero,sub_zero,zero_mul,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero i)

/-- Every logarithmic solution in the actual Laurent model has degree
strictly less than the multiplicity allowed at exponent zero. -/
theorem ResidueBound.coeff_eq_zero (h : ResidueBound D b) (hf : LogSolution D f)
    (v : V) (i : ℕ) (hi : b ≤ i) : (f v).coeff i = 0 := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  obtain ⟨m,hm⟩ := hM f
  have step (d : ℕ) (n : ℤ) (hn : n < m + d) (u : V) (hu : u ∈ M) :
      Below f u n (if n < 0 then 0 else b) := by
    induction d generalizing n u with
    | zero =>
      intro j _
      exact hm u hu n (by omega) j
    | succ d ih =>
      obtain ⟨w,hw,he⟩ := hres u hu
      have hprev := ih (n-1) (by omega) w hw
      have haux : Below f (factors D (List.replicate b 0 ++ s) u) n
          (if n-1 < 0 then 0 else b) := by
        intro j hj
        rw [he,map_smul,Polynomial.coeff_smul,Algebra.smul_def,parameter,parameter_coeff]
        exact hprev j hj
      by_cases hn0 : n = 0
      · subst n
        rw [if_pos (by omega)] at haux
        rw [if_neg (by omega)]
        apply below_factors hf (s := s) (fun a ha => hs a ha 0)
        simpa only [zero_add] using below_zeros hf haux
      · rw [show (if n-1 < 0 then 0 else b) = (if n < 0 then 0 else b) by
          split_ifs <;> omega] at haux
        refine below_factors hf ?_ haux
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have ha0 := (List.mem_replicate.mp ha).2
          subst a
          exact_mod_cast hn0
        · exact hs a ha n
  obtain ⟨k,hk⟩ := hspan v
  have he : (f ((RatFunc.X : QK)^k • v)).coeff i = 0 := by
    ext n
    exact step ((n-m).toNat+1) n (by omega) _ hk i (by split <;> omega)
  rw [map_smul,Polynomial.coeff_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ RatFunc.X_ne_zero)

/-- A single high logarithm coefficient rules out every realization
inside a connection whose normalized residue has too small a zero block. -/
theorem LogSolution.excludes (hf : LogSolution D f) {v : V} {i : ℕ}
    (hne : (f v).coeff i ≠ 0) (h : ResidueBound E b) (hi : b ≤ i) :
    ¬ D.IsSubquotientOf E :=
  fun hsub => hne ((h.subquotient hsub).coeff_eq_zero hf v i hi)

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionSeeds.lean

/-! # Lower bounds for the zero-exponent blocks of ambient connections

The ordinary quartic and fifth-power minimal modules force multiplicities
at least three and four respectively in any normalized indicial bound
on any ambient connection. The two witnesses use the actual scalar
operators and their existing Frobenius series.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator Polynomial
open HarmonicPeriods DifferentialEquation
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private def realization : L[X] →+* LogField := algebraMap L[X] LogField

private theorem realization_C (a : L) : realization (C a) = coefficient a :=
  RatFunc.algebraMap_C _

private theorem realization_X : realization X = logarithm := RatFunc.algebraMap_X

private theorem realization_scalar (a : QK) :
    realization (algebraMap QK L[X] a) = algebraMap QK LogField a := by
  rw [Polynomial.algebraMap_apply,realization_C]
  rfl

private theorem realization_derivative (p : L[X]) :
    realization (Differential.implicitDeriv (C x⁻¹) p) = logDerivative (realization p) :=
  (FormalLog.derivative_polynomial L x⁻¹ p).symm

/-- The coefficientwise logarithmic derivative defines a connection before
passing to the field of rational functions in the logarithm. -/
private def polynomialConnection : Connection QK L[X] where
  deriv := (Differential.implicitDeriv (C x⁻¹)).toAddMonoidHom
  leibniz a p := by
    change Differential.implicitDeriv (C x⁻¹) (a • p) =
      a′ • p + a • Differential.implicitDeriv (C x⁻¹) p
    have ha : (algebraMap QK L a)′ = algebraMap QK L a′ := baseMap_derivative a
    simp only [Algebra.smul_def,Polynomial.algebraMap_apply,Derivation.leibniz,
      Differential.implicitDeriv_C,ha,smul_eq_mul]
    ring

/-- A scalar logarithmic solution yields a polynomial-valued horizontal
functional on the entire operator module. -/
theorem scalar_log_solution {d : ℕ} {P : Fin (d+1) → QK} (p : L[X])
    (hp : ∑ i, algebraMap QK LogField (P i) *
      (logDerivative^[i.val]) (realization p) = 0) :
    ∃ f, LogSolution (scalarOperatorConnection (differentialCoefficients P)) f ∧
      f (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) = p := by
  let M := differentialCoefficients P
  let D := polynomialConnection
  let g := classJetMap D p
  have hg : operatorConnection.Horizontal D g := fun R => (classJetMap_deriv D p R).symm
  have hder (j : ℕ) : realization ((D.deriv^[j]) p) = (logDerivative^[j]) (realization p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact realization_derivative _
  have hz : g M = 0 := by
    apply RatFunc.algebraMap_injective L
    change realization (g M) = realization 0
    simpa only [g,M,classJetMap,differentialCoefficients,map_sum,
      Finsupp.linearCombination_single,Algebra.smul_def,map_mul,realization_scalar,
      hder,map_zero] using hp
  have hk : (differentialRightProduct M).range ≤ LinearMap.ker g := by
    change (classJetMap operatorConnection M).range ≤ _
    rw [classJetMap_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact hz
    | succ n ih =>
      change (operatorConnection.deriv^[n+1]) M ∈ LinearMap.ker g
      rw [Function.iterate_succ_apply']
      exact hg.ker_stable _ ih
  refine ⟨(differentialRightProduct M).range.liftQ g hk,?_,?_⟩
  · intro y
    obtain ⟨R,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hg R
  · rw [Submodule.liftQ_apply]
    simp [g,classJetMap]

variable {V : Type*} [AddCommGroup V] [Module QK V] {D : Connection QK V} {b : ℕ}

/-- Every ambient realization of the ordinary quartic minimal module
forces a block of size at least three at exponent zero. -/
theorem quartic_residue_lower_bound (h : ResidueBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients
      QuarticJet.Frobenius.rationalOperator)).IsSubquotientOf D) : 3 ≤ b := by
  let p : L[X] := C (emb f₀) * X^2 + C (emb logarithmicOne) * X + C (emb logarithmicZero)
  have he : realization p = logarithmicSolution := by
    simp only [p,map_add,map_mul,map_pow,realization_C,realization_X]
    rfl
  obtain ⟨f,hf,hev⟩ := scalar_log_solution
    (P := QuarticJet.Frobenius.rationalOperator) p (by
      rw [he,rationalOperator_action,logarithmicSolution_equation])
  by_contra! hb
  have hz := (h.subquotient hsub).coeff_eq_zero hf _ 2 (by omega)
  rw [hev] at hz
  have hp : p.coeff 2 = emb f₀ := by simp [p,Polynomial.coeff_X_pow]
  rw [hp,emb_f] at hz
  exact f_ne hz

/-- Every ambient realization of the ordinary fifth-power minimal module
forces a block of size at least four at exponent zero. -/
theorem fifth_residue_lower_bound (h : ResidueBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients
      FifthFrobenius.rationalOperator)).IsSubquotientOf D) : 4 ≤ b := by
  let u := fun i => emb (PowerSeries.map (Rat.castHom ℂ) (FifthFrobenius.solution i))
  let p : L[X] := C (u 0) + C (u 1) * X + C (u 2) * X^2 + C (u 3) * X^3
  have he : realization p = FifthFrobenius.logarithmicSolution := by
    simp only [p,map_add,map_mul,map_pow,realization_C,realization_X]
    rfl
  obtain ⟨f,hf,hev⟩ := scalar_log_solution (P := FifthFrobenius.rationalOperator) p
    (by rw [he]; exact FifthFrobenius.logarithmicSolution_equation)
  by_contra! hb
  have hz := (h.subquotient hsub).coeff_eq_zero hf _ 3 (by omega)
  rw [hev] at hz
  have hp : p.coeff 3 = u 3 := by simp [p,Polynomial.coeff_X_pow]
  rw [hp] at hz
  exact FifthFrobenius.leading_ne_zero
    ((map_eq_zero_iff _ (emb_injective.comp
      (PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective))).mp hz)

end
end BinomialPowerSums.GeometricObstruction
