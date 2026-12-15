import BinomialPowerSums.QuarticMonodromy
import BinomialPowerSums.HigherLogConstants
import BinomialPowerSums.SeedFactorialContinuation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Group.Fin.Basic
import BinomialPowerSums.SeedBesselProductContinuation
import Mathlib.Algebra.Polynomial.Roots
import BinomialPowerSums.SeedAlternatingTaylorContinuation
import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.SeedJetEquation
import BinomialPowerSums.FrobeniusVariationIndependence
import Mathlib.Tactic.Module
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
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {V W : Type} [AddCommGroup V] [Module QK V] [AddCommGroup W] [Module QK W]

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
  | cons a s ih => simp only [factors,shift,map_sub,map_smul,hπ _,ih]

theorem ResidueBound.restrict (h : ResidueBound D b) {S : Submodule QK V}
    (hS : D.Stable S) : ResidueBound (D.restrict S hS) b := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  refine ⟨S.subtype ⁻¹' M, s, ?_, fun v => hspan v.val, hs, ?_⟩
  · intro f
    obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    obtain ⟨m,hm⟩ := hM (f.comp p)
    refine ⟨m,fun v hv => ?_⟩
    have he : p (S.subtype v) = v := DFunLike.congr_fun hp v
    simpa only [LinearMap.comp_apply,he] using hm (S.subtype v) hv
  · intro v hv
    obtain ⟨w,hw,he⟩ := hres v.val hv
    have hsub : (D.restrict S hS).Horizontal D S.subtype := fun _ => rfl
    have ht := (factors_horizontal hsub (List.replicate b 0 ++ s) v).trans he
    have hwS : w ∈ S := by
      have hw' : (RatFunc.X : QK) • w ∈ S := by
        rw [← ht]
        exact Subtype.property _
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
  induction hj using Nat.decreasingInduction with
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


-- SOURCE: BinomialPowerSums/SeedJetEvaluation.lean

/-!
# Polynomial evaluation on logarithmic jets

The two polynomial variables play different roles. A coefficient acts by
shifting the series index, while the Euler operator differentiates the
logarithm and multiplies each coefficient by its index.
-/

namespace BinomialPowerSums.SeedJetEvaluation

open Polynomial SeedFactorialContinuation
noncomputable section

variable {K : Type*} [Field K]

def move : Module.End K (LogSeries K) where
  toFun := shift 1
  map_add' f g := by
    funext n
    cases n <;> simp [shift]
  map_smul' c f := by
    funext n
    cases n <;> simp [shift]

theorem move_injective : Function.Injective (move (K := K)) := by
  intro f g h
  funext n
  have hn := congrFun h (n+1)
  change shift 1 f (n+1) = shift 1 g (n+1) at hn
  simpa [shift] using hn

theorem move_pow (n : ℕ) (f : LogSeries K) :
    (move ^ n : Module.End K (LogSeries K)) f = shift n f := by
  induction n with
  | zero => funext j; simp [shift]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    change shift 1 (shift n f) = _
    funext j
    cases j <;> simp [shift]

def delta : Module.End K (LogSeries K) where
  toFun := eulerAction X
  map_add' f g := by
    funext n
    simp [eulerAction]
    abel
  map_smul' c f := by funext n; simp [eulerAction]

theorem delta_move (f : LogSeries K) :
    delta (move f) = move f + move (delta f) := by
  change eulerAction X (shift 1 f) = shift 1 f + shift 1 (eulerAction X f)
  funext n
  cases n with
  | zero => simp [shift,eulerAction]
  | succ n =>
    simp only [shift,eulerAction,Pi.add_apply,Nat.succ_sub_one,
      Nat.le_add_left,if_true,X_comp,action_add,action_C,action_X,Nat.cast_add,
      Nat.cast_one,add_smul,one_smul]
    abel

/-- Polynomials in the series variable act by the forward shift. -/
def act : K[X] →ₐ[K] Module.End K (LogSeries K) := aeval move

@[simp] theorem act_C (a : K) (f : LogSeries K) : act (C a) f = a • f := by
  simp only [act,aeval_C,Module.algebraMap_end_apply]

@[simp] theorem act_X (f : LogSeries K) : act X f = move f := by
  simp only [act,aeval_X]

@[simp] theorem act_X_pow (n : ℕ) (f : LogSeries K) :
    act (X ^ n) f = shift n f := by
  simp only [act,map_pow,aeval_X,move_pow]

theorem delta_act (p : K[X]) (f : LogSeries K) :
    delta (act p f) = act (X * derivative p) f + act p (delta f) := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => simp [derivative_C]
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,hp,hq,mul_add]
    abel
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,mul_add,
      ← mul_assoc, mul_comm X (C a * X ^ n)]
    rw [map_mul act,Module.End.mul_apply,act_X,ih,delta_move]
    simp only [map_mul,Module.End.mul_apply,act_X,map_add,LinearMap.add_apply]
    abel

theorem euler_monomial (n : ℕ) (a : K) (f : LogSeries K) :
    eulerAction (C a * X^n) f = a • delta^[n] f := by
  have hh (j : ℕ) : (delta^[n] f) j = action ((X+C (j:K))^n) (f j) := by
    induction n with
    | zero => simp [action]
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',action_mul]
      change action (X.comp (X+C (j:K))) ((delta^[n] f) j) = _
      rw [X_comp,ih]
  funext j
  simp only [Pi.smul_apply,hh,eulerAction,mul_comp,C_comp,pow_comp,X_comp,action_mul,action_C]

theorem euler_expansion (p : K[X]) (f : LogSeries K) :
    eulerAction p f = ∑ j ∈ p.support, p.coeff j • delta^[j] f := by
  have h (t : Finset ℕ) : eulerAction (∑ j ∈ t, C (p.coeff j) * X^j) f =
      ∑ j ∈ t, p.coeff j • delta^[j] f := by
    induction t using Finset.induction_on with
    | empty => funext n; simp [eulerAction,action]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih,← euler_monomial]
      funext n
      simp only [eulerAction,add_comp,action_add,Pi.add_apply]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  exact h _

variable {ι : Type*} [Fintype ι]

def value (H : ι → LogSeries K) : (ι → K[X]) →ₗ[K] LogSeries K where
  toFun p := ∑ i, act (p i) (H i)
  map_add' p q := by simp only [Pi.add_apply,map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply,Finset.smul_sum]

theorem value_smul (H : ι → LogSeries K) (a : K[X]) (p : ι → K[X]) :
    value H (a • p) = act a (value H p) := by
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    map_mul,Module.End.mul_apply,map_sum]

theorem value_single [DecidableEq ι] (H : ι → LogSeries K) (i : ι) :
    value H (Pi.single i 1) = H i := by
  change ∑ j, act ((Pi.single i 1 : ι → K[X]) j) (H j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

def relations (H : ι → LogSeries K) : Submodule K[X] (ι → K[X]) where
  carrier := {p | value H p = 0}
  zero_mem' := map_zero _
  add_mem' {p q} hp hq := by
    change value H p = 0 at hp
    change value H q = 0 at hq
    change value H (p+q) = 0
    rw [map_add,hp,hq,add_zero]
  smul_mem' a p hp := by
    change value H p = 0 at hp
    change value H (a • p) = 0
    rw [value_smul,hp,map_zero]

end
end BinomialPowerSums.SeedJetEvaluation


-- SOURCE: BinomialPowerSums/SeedPropagationLine.lean

/-!
# Rigidity of polynomial invariant lines in the tensor jet system

Give a monomial in coordinate `i` weight `g i + r * n`, where `n` is its
power of `x`. Both parts of the jet connection `A + x B` raise weight by one.
In this file the matrices act on the **coefficients of relations**, so the
constant part raises the jet index. Normality of `A + B` gives an elementary
rigidity argument at the largest weight with nonconstant coefficients.
-/

namespace BinomialPowerSums.SeedPropagation

open Polynomial Matrix Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]
variable {r : ℕ} {g : ι → ℕ} {A B : Matrix ι ι K} {p : ι → K[X]} {q : K[X]}

/-- A polynomial section spans an invariant line, with scalar multiplier `q`. -/
def LineEquation (A B : Matrix ι ι K) (p : ι → K[X]) (q : K[X]) : Prop :=
  ∀ i, X * derivative (p i) +
    ∑ j, (C (A i j) * p j + C (B i j) * (X * p j)) = q * p i

theorem LineEquation.coefficients (h : LineEquation A B p q) (i : ι) (n : ℕ) :
    (n : K) * (p i).coeff n +
      ∑ j, (A i j * (p j).coeff n + B i j * (X * p j).coeff n) = (q * p i).coeff n := by
  have hc := congrArg (fun f : K[X] => f.coeff n) (h i)
  have hd : (X * derivative (p i)).coeff n = (n : K) * (p i).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]
  simpa only [coeff_add, finsetSum_coeff, coeff_C_mul, hd] using hc

/-- The most highly graded leading term of the section excludes every
nonconstant scalar multiplier, since the wrap-around part lowers the grade. -/
theorem LineEquation.scalar_constant (h : LineEquation A B p q)
    (hB : ∀ i j, B i j ≠ 0 → g i < g j)
    (hp : ∃ i, p i ≠ 0) : q.natDegree = 0 := by
  classical
  by_contra hq
  let S := univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image S (fun i => (p i).natDegree) hS
  let T := S.filter (fun i => (p i).natDegree = (p a).natDegree)
  obtain ⟨i, hi, htop⟩ := exists_max_image T g ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨hiS, hiD⟩ := mem_filter.mp hi
  have hi' := (mem_filter.mp hiS).2
  let n := q.natDegree + (p i).natDegree
  have hlo (j : ι) : (p j).natDegree < n := by
    by_cases hj : p j = 0
    · simp only [hj, natDegree_zero, n]; omega
    have hj' := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    unfold n
    omega
  have hsum : ∑ j, (A i j * (p j).coeff n + B i j * (X * p j).coeff n) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [coeff_eq_zero_of_natDegree_lt (hlo j), mul_zero, zero_add]
    by_cases hb : B i j = 0
    · rw [hb, zero_mul]
    by_cases hj : p j = 0
    · simp [hj]
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hlt : (p j).natDegree < (p a).natDegree := by
      refine lt_of_le_of_ne (hmax j hjS) ?_
      intro he
      exact (hB i j hb).not_ge (htop j (mem_filter.mpr ⟨hjS, he⟩))
    have hd := natDegree_mul_le (p := (X : K[X])) (q := p j)
    rw [natDegree_X] at hd
    rw [coeff_eq_zero_of_natDegree_lt (show (X * p j).natDegree < n by unfold n; omega),
      mul_zero]
  have he := h.coefficients i n
  rw [coeff_eq_zero_of_natDegree_lt (hlo i), mul_zero, hsum, zero_add] at he
  unfold n at he
  rw [coeff_mul_degree_add_degree] at he
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr (fun hz => hq (by simp [hz])))
    (leadingCoeff_ne_zero.mpr hi')) he.symm

/-- A section nonvanishing at the origin has zero scalar multiplier there. -/
theorem LineEquation.scalar_zero (h : LineEquation A B p q)
    (hA : ∀ i j, A i j ≠ 0 → g j < g i) (hB : ∀ i j, B i j ≠ 0 → g i < g j)
    (hp : ∃ i, (p i).coeff 0 ≠ 0) : q = 0 := by
  classical
  have hq := h.scalar_constant hB (by
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, fun hz => hi (by rw [hz, coeff_zero])⟩)
  let S := univ.filter (fun i => (p i).coeff 0 ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image S g hS
  have hsum : ∑ j, A i j * (p j).coeff 0 = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases ha : A i j = 0
    · rw [ha, zero_mul]
    have hz : (p j).coeff 0 = 0 := by
      by_contra hj
      exact (hA i j ha).not_ge (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩))
    rw [hz, mul_zero]
  have he := h.coefficients i 0
  have he' : q.coeff 0 * (p i).coeff 0 = 0 := by
    simpa [hsum] using he.symm
  rw [eq_C_of_natDegree_eq_zero hq, (mul_eq_zero.mp he').resolve_right (mem_filter.mp hi).2,
    map_zero]

open scoped Classical in
/-- The coefficient at a specified total weight, extended by zero in each
coordinate whose grade or congruence class prevents it from occurring. -/
def piece (g : ι → ℕ) (r : ℕ) (p : ι → K[X]) (d : ℕ) (i : ι) : K :=
  if h : ∃ n, g i + r * n = d then (p i).coeff h.choose else 0

omit [Fintype ι] in
theorem piece_eq (hr : 0 < r) (d : ℕ) (i : ι) (n : ℕ) (he : g i + r * n = d) :
    piece g r p d i = (p i).coeff n := by
  have h : ∃ m, g i + r * m = d := ⟨n, he⟩
  rw [piece, dif_pos h]
  exact congrArg _ (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel (h.choose_spec.trans he.symm)))

/-- Grade restrictions for the transposed Bessel jet connection. -/
structure Grading (g : ι → ℕ) (r : ℕ) (A B : Matrix ι ι K) : Prop where
  order : 2 ≤ r
  raise : ∀ i j, A i j ≠ 0 → g j + 1 = g i
  wrap : ∀ i j, B i j ≠ 0 → g j + 1 = g i + r

theorem Grading.piece_mulVec (hg : Grading g r A B) (h : LineEquation A B p 0)
    (d : ℕ) (i : ι) (n : ℕ) (he : g i + r * n = d + 1) :
    ((A+B) *ᵥ piece g r p d) i = -((n : K) * (p i).coeff n) := by
  have hr := hg.order
  have hc := h.coefficients i n
  rw [zero_mul, coeff_zero] at hc
  rw [← eq_neg_of_add_eq_zero_right hc]
  change ∑ j, (A+B) i j * piece g r p d j = _
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.add_apply, add_mul]
  congr 1
  · by_cases ha : A i j = 0
    · rw [ha, zero_mul, zero_mul]
    have := hg.raise i j ha
    rw [piece_eq (g := g) (p := p) (by omega : 0 < r) d j n (by omega)]
  · by_cases hb : B i j = 0
    · rw [hb, zero_mul, zero_mul]
    have hw := hg.wrap i j hb
    cases n with
    | zero =>
      have hne : ¬ ∃ m, g j + r * m = d := by
        rintro ⟨m, hm⟩
        rw [Nat.mul_zero] at he
        omega
      rw [piece, dif_neg hne, coeff_X_mul_zero]
    | succ n =>
      rw [Nat.mul_succ] at he
      rw [piece_eq (g := g) (p := p) (by omega : 0 < r) d j n (by omega), coeff_X_mul]


theorem Grading.top (hg : Grading g r A B) (h : LineEquation A B p 0)
    (d : ℕ) (hd : ∀ i n, 0 < n → d < g i + r*n → (p i).coeff n = 0) :
    (A+B) *ᵥ piece g r p d = 0 := by
  funext i
  by_cases hi : ∃ n, g i + r*n = d+1
  · obtain ⟨n, hn⟩ := hi
    rw [hg.piece_mulVec h d i n hn, Pi.zero_apply]
    by_cases hn' : n = 0
    · simp [hn']
    · rw [hd i n (by omega) (by omega), mul_zero, neg_zero]
  change ∑ j, (A+B) i j * piece g r p d j = 0
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : ∃ n, g j + r*n = d
  · obtain ⟨n, hn⟩ := hj
    have ha : A i j = 0 := by
      by_contra hne
      have := hg.raise i j hne
      exact hi ⟨n, by omega⟩
    have hb : B i j = 0 := by
      by_contra hne
      have := hg.wrap i j hne
      exact hi ⟨n+1, by rw [Nat.mul_succ]; omega⟩
    rw [Matrix.add_apply, ha, hb, add_zero, zero_mul]
  · rw [piece, dif_neg hj, mul_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Normality identifies the left and right nullspaces. -/
theorem left_kernel {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M) {v : ι → K}
    (hv : M *ᵥ v = 0) : v ᵥ* M = 0 := by
  apply dotProduct_self_eq_zero.mp
  rw [← dotProduct_mulVec v M, ← mulVec_transpose M v, mulVec_mulVec, hn,
    ← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]

/-- The Euler terms at top weight cannot cancel. Their pairing with that
weight is a sum of squares with nonnegative integral multipliers. -/
theorem Grading.vanish_top (hg : Grading g r A B) (h : LineEquation A B p 0)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (d : ℕ) (ht : (A+B) *ᵥ piece g r p (d+1) = 0)
    (i : ι) (n : ℕ) (hp : 0 < n) (he : g i + r*n = d+1) :
    (p i).coeff n = 0 := by
  let v := piece g r p (d+1)
  let w := (A+B) *ᵥ piece g r p d
  have hr := hg.order
  have hz : v ⬝ᵥ w = 0 := by
    unfold w v
    rw [dotProduct_mulVec, left_kernel hn ht, zero_dotProduct]
  have hnn (j : ι) (_ : j ∈ (univ : Finset ι)) : v j * w j ≤ 0 := by
    by_cases hj : ∃ m, g j + r*m = d+1
    · obtain ⟨m, hm⟩ := hj
      unfold v w
      rw [piece_eq (g := g) (p := p) (by omega : 0 < r) _ j m hm, hg.piece_mulVec h d j m hm,
        mul_neg, mul_left_comm, neg_nonpos]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
    · simp only [v, piece, dif_neg hj, zero_mul, le_refl]
  have hi := (sum_eq_zero_iff_of_nonpos hnn).mp hz i (mem_univ _)
  unfold v w at hi
  rw [piece_eq (g := g) (p := p) (by omega : 0 < r) _ i n he, hg.piece_mulVec h d i n he] at hi
  by_contra hne
  exact mul_ne_zero hne (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hne)) hi

/-- In the normal graded jet system, every polynomial invariant line
whose section is nonzero at the origin has constant coordinates. -/
theorem Grading.constant (hg : Grading g r A B) (h : LineEquation A B p q)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (hp : ∃ i, (p i).coeff 0 ≠ 0) :
    q = 0 ∧ ∀ i, p i = C ((p i).coeff 0) := by
  classical
  have hr := hg.order
  have hq : q = 0 := h.scalar_zero (g := g)
    (fun i j hne => by have := hg.raise i j hne; omega)
    (fun i j hne => by have := hg.wrap i j hne; omega) hp
  subst q
  refine ⟨rfl, fun i => eq_C_of_natDegree_eq_zero ?_⟩
  by_contra hd
  let S := univ.filter (fun j => 0 < (p j).natDegree)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hd⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image S (fun j => g j + r*(p j).natDegree) ⟨i, hi⟩
  have hpos := (mem_filter.mp hj).2
  have hrp := Nat.mul_pos (show 0 < r by omega) hpos
  obtain ⟨d, he⟩ := Nat.exists_eq_succ_of_ne_zero (show g j + r*(p j).natDegree ≠ 0 by omega)
  have ht : (A+B) *ᵥ piece g r p (d+1) = 0 := by
    apply hg.top h
    intro k n hn' hgt
    apply coeff_eq_zero_of_natDegree_lt
    by_contra hkn
    have hk : k ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hh := hmax k hk
    have := Nat.mul_le_mul_left r (not_lt.mp hkn)
    omega
  have hz := hg.vanish_top h hn d ht j _ hpos he
  rw [coeff_natDegree, leadingCoeff_eq_zero] at hz
  simp [hz] at hpos

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationLift.lean

/-!
# Passing the normal grading to the action on minors

A connection on row relations induces a connection on all maximal minors
of a matrix of relations. We keep ordered tuples of columns, including
repetitions, so that the induced coefficient matrices are ordinary sums
of one-factor actions. Normality and the weight restrictions are preserved.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset
noncomputable section

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Field K]

def slot (j : J) (M : Matrix ι ι K) : Matrix (J → ι) (J → ι) K :=
  Matrix.of fun a b => if update a j (b j) = b then M (a j) (b j) else 0

theorem slot_apply (j : J) (M : Matrix ι ι K) (v : (J → ι) → K) (a : J → ι) :
    (slot j M *ᵥ v) a = ∑ k, M (a j) k * v (update a j k) := by
  have he (b : J → ι) :
      slot j M a b = ∑ k, if update a j k = b then M (a j) k else 0 := by
    rw [sum_eq_single (b j)]
    · simp only [slot, Matrix.of_apply]
    · intro k _ hk
      exact if_neg (fun he => hk (by simpa using congrFun he j))
    · exact fun h => (h (mem_univ _)).elim
  simp only [Matrix.mulVec, dotProduct, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [Fintype ι] in
theorem slot_transpose (j : J) (M : Matrix ι ι K) : (slot j M)ᵀ = slot j Mᵀ := by
  ext a b
  have he : update b j (a j) = a ↔ update a j (b j) = b := by
    constructor
    · intro h
      conv_lhs => arg 1; rw [← h]
      simp
    · intro h
      conv_lhs => arg 1; rw [← h]
      simp
  simp only [slot, Matrix.transpose_apply, Matrix.of_apply, he]

theorem slot_mul (j : J) (M N : Matrix ι ι K) :
    slot j M * slot j N = slot j (M*N) := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, slot_apply, slot_apply]
  simp only [slot_apply, update_self, update_idem, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem slot_commute {i j : J} (h : i ≠ j) (M N : Matrix ι ι K) :
    slot i M * slot j N = slot j N * slot i M := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [slot_apply, update_of_ne h, update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [update_comm h, mul_left_comm]

def liftMatrix (J : Type*) [Fintype J] [DecidableEq J] (M : Matrix ι ι K) :
    Matrix (J → ι) (J → ι) K := ∑ j, slot j M

omit [Fintype ι] in
theorem liftMatrix_add (A B : Matrix ι ι K) :
    liftMatrix J (A+B) = liftMatrix J A + liftMatrix J B := by
  unfold liftMatrix
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext a b
  simp only [slot, Matrix.of_apply, Matrix.add_apply]
  split <;> simp

theorem liftMatrix_normal {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M) :
    liftMatrix J M * (liftMatrix J M)ᵀ = (liftMatrix J M)ᵀ * liftMatrix J M := by
  unfold liftMatrix
  rw [transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [slot_transpose]
  by_cases h : i = j
  · subst j
    rw [slot_mul, slot_mul, hn]
  · exact slot_commute h _ _

def tupleGrade (g : ι → ℕ) (a : J → ι) : ℕ := ∑ i, g (a i)

omit [Fintype ι] in
theorem grade_change {g : ι → ℕ} {M : Matrix ι ι K} {c : ℕ}
    (hM : ∀ a b, M a b ≠ 0 → g b + 1 = g a + c) (a b : J → ι)
    (hne : liftMatrix J M a b ≠ 0) : tupleGrade g b + 1 = tupleGrade g a + c := by
  by_contra h
  apply hne
  rw [liftMatrix, Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [slot, Matrix.of_apply]
  split
  next he =>
    by_contra hne'
    have hc := hM _ _ hne'
    have heq : ∑ i ∈ univ.erase j, g (a i) = ∑ i ∈ univ.erase j, g (b i) := by
      refine sum_congr rfl fun i hi => ?_
      exact congrArg g (by simpa only [update_of_ne (mem_erase.mp hi).1] using congrFun he i)
    apply h
    unfold tupleGrade
    rw [← sum_erase_add _ (fun i => g (a i)) (mem_univ j), heq,
      ← sum_erase_add _ (fun i => g (b i)) (mem_univ j)]
    omega
  next => rfl

omit [Fintype ι] in
theorem Grading.lift {g : ι → ℕ} {r : ℕ} {A B : Matrix ι ι K} (hg : Grading g r A B) :
    Grading (tupleGrade g) r (liftMatrix J A) (liftMatrix J B) := by
  refine ⟨hg.order, ?_, grade_change hg.wrap⟩
  intro a b hab
  exact grade_change (c := 0) (g := g) (M := A) hg.raise a b hab

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationMinors.lean

/-!
# The determinant line of polynomial jet relations

The connection on a stable family of rows gives a scalar connection
on their maximal minors, with scalar the trace of the change-of-basis
matrix. This is proved directly by differentiating determinants. We do
not require any minor to be invertible for that calculation.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset Polynomial
noncomputable section

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

theorem derivative_det (M : Matrix J J K[X]) :
    derivative M.det = ∑ j, M.cramer (fun k => derivative (M k j)) j := by
  simp only [Matrix.cramer_apply, Matrix.det_apply', map_sum, derivative_mul, derivative_intCast,
    zero_mul, zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  rw [← prod_erase_mul _ (fun i => (M.updateCol j _) (σ i) i) (mem_univ j),
    Matrix.updateCol_self]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (mem_erase.mp hi).1]

theorem cramer_trace (M Q : Matrix J J K[X]) :
    (∑ j, M.cramer (fun i => (Q*M) i j) j) = Q.trace * M.det := by
  have ht : (∑ j, M.cramer (fun i => (Q*M) i j) j) = (M.adjugate * (Q*M)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [ht, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows of `E` span a polynomial module of jet relations preserved
by the Euler connection. The rows of `Q` give the corresponding combinations. -/
def StableRows (A B : Matrix ι ι K) (E : Matrix J ι K[X]) (Q : Matrix J J K[X]) : Prop :=
  ∀ i k, X * derivative (E i k) +
    ∑ l, (C (A k l) * E i l + C (B k l) * (X * E i l)) = (Q*E) i k

def minor (E : Matrix J ι K[X]) (a : J → ι) : K[X] := (E.submatrix id a).det

omit [Fintype ι] [DecidableEq ι] in
theorem minor_update (E : Matrix J ι K[X]) (a : J → ι) (j : J) (l : ι) :
    minor E (update a j l) = (E.submatrix id a).cramer (fun i => E i l) j := by
  rw [minor, Matrix.cramer_apply]
  congr 1
  ext i k
  by_cases h : k = j
  · subst k
    simp
  · simp [h, Matrix.updateCol_ne]

theorem liftMatrix_sum (A : Matrix ι ι K) (w : (J → ι) → K[X]) (a : J → ι) :
    ∑ b, C (liftMatrix J A a b) * w b =
      ∑ j, ∑ l, C (A (a j) l) * w (update a j l) := by
  simp only [liftMatrix, Matrix.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (b : J → ι) :
      slot j A a b = ∑ k, if update a j k = b then A (a j) k else 0 := by
    rw [sum_eq_single (b j)]
    · simp only [slot, Matrix.of_apply]
    · intro k _ hk
      exact if_neg (fun he => hk (by simpa using congrFun he j))
    · exact fun h => (h (mem_univ _)).elim
  simp only [he, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, apply_ite C]

theorem StableRows.minors {A B : Matrix ι ι K} {E : Matrix J ι K[X]} {Q : Matrix J J K[X]}
    (h : StableRows A B E Q) :
    LineEquation (liftMatrix J A) (liftMatrix J B) (minor E) Q.trace := by
  intro a
  let M := E.submatrix id a
  change X * derivative M.det + _ = Q.trace * M.det
  rw [derivative_det, Finset.sum_add_distrib, liftMatrix_sum A (minor E),
    liftMatrix_sum B (fun b => X * minor E b), ← cramer_trace,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : (fun i => (Q*M) i j) =
      (X : K[X]) • (fun i => derivative (M i j)) +
      ((∑ l, C (A (a j) l) • (fun i => E i l)) +
       (∑ l, C (B (a j) l) • ((X : K[X]) • (fun i => E i l)))) := by
    funext i
    simp only [M, Matrix.submatrix_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, ← sum_add_distrib]
    exact (h i (a j)).symm
  rw [he]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, minor_update, M]

theorem StableRows.constant_minors [LinearOrder K] [IsStrictOrderedRing K]
    {A B : Matrix ι ι K} {E : Matrix J ι K[X]} {Q : Matrix J J K[X]}
    {r : ℕ} {g : ι → ℕ} (h : StableRows A B E Q)
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (hp : ∃ a, (minor E a).coeff 0 ≠ 0) :
    Q.trace = 0 ∧ ∀ a, minor E a = C ((minor E a).coeff 0) := by
  apply hg.lift.constant h.minors _ hp
  rw [← liftMatrix_add]
  exact liftMatrix_normal hn

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationModule.lean

/-!
# Saturated polynomial relation modules are constant

A polynomial submodule stable under the jet connection and saturated
with respect to `X` has a basis independent after reduction modulo `X`.
The maximal-minor argument then shows that every individual coefficient
of every relation is itself a constant relation.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset Polynomial Module
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def connection (A B : Matrix ι ι K) (p : ι → K[X]) (k : ι) : K[X] :=
  X * derivative (p k) + ∑ l, (C (A k l) * p l + C (B k l) * (X * p l))

/-- These two conditions hold for kernels of evaluations on horizontal
formal jets. Only saturation at the origin is needed. -/
structure Stable (A B : Matrix ι ι K) (N : Submodule K[X] (ι → K[X])) : Prop where
  saturated : ∀ p, (X : K[X]) • p ∈ N → p ∈ N
  closed : ∀ p ∈ N, connection A B p ∈ N

variable {N : Submodule K[X] (ι → K[X])} {A B : Matrix ι ι K} {m : ℕ}

def rows (b : Basis (Fin m) K[X] N) : Matrix (Fin m) ι K[X] :=
  Matrix.of fun j => (b j).val

omit [Fintype ι] in
theorem rows_repr (b : Basis (Fin m) K[X] N) (p : N) (k : ι) :
    ∑ j, b.repr p j * rows b j k = p.val k := by
  have he := congrArg (fun u : ι → K[X] => u k) (congrArg N.subtype (b.sum_repr p))
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, rows, Matrix.of_apply] using he

theorem Stable.rows_stable (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    ∃ Q, StableRows A B (rows b) Q := by
  let D : Fin m → N := fun i => ⟨_, h.closed _ (b i).prop⟩
  refine ⟨Matrix.of fun i j => b.repr (D i) j, fun i k => ?_⟩
  exact (rows_repr b (D i) k).symm

theorem Stable.independent (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    LinearIndependent K (fun i k => (rows b i k).coeff 0) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : N := ∑ i, C (c i) • b i
  have hd (k : ι) : X ∣ p.val k := by
    rw [X_dvd_iff]
    have hk := congrFun hc k
    change (N.subtype (∑ i, C (c i) • b i) k).coeff 0 = 0
    simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, finsetSum_coeff, coeff_C_mul, rows,
      Matrix.of_apply, Pi.zero_apply] using hk
  choose t ht using hd
  have he : p.val = (X : K[X]) • t := funext ht
  have htN : t ∈ N := h.saturated t (he ▸ p.prop)
  have he' : p = (X : K[X]) • (⟨t, htN⟩ : N) := Subtype.ext he
  intro i
  have hp : b.repr p i = C (c i) := by simp [p, Finsupp.single_apply]
  rw [he', map_smul, Finsupp.smul_apply, smul_eq_mul] at hp
  simpa only [coeff_C_zero, coeff_X_mul_zero] using congrArg (fun f : K[X] => f.coeff 0) hp.symm

theorem Stable.nonzero_minor (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    ∃ a, (minor (rows b) a).coeff 0 ≠ 0 := by
  classical
  let M : Matrix (Fin m) ι K := Matrix.of fun i k => (rows b i k).coeff 0
  have hi : LinearIndependent K M.row := h.independent b
  have hr : finrank K (Submodule.span K (Set.range M.col)) = m := by
    rw [← M.rank_eq_finrank_span_cols, hi.rank_matrix, Fintype.card_fin]
  have hs := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [hr] at hs
  obtain ⟨f, hf, _, hli⟩ := hs
  choose a ha using hf
  have hc : LinearIndependent K (M.submatrix id a).col := by
    have he : (M.submatrix id a).col = f := funext ha
    rw [he]
    exact hli
  have hd := ((M.submatrix id a).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hc)).ne_zero
  refine ⟨a, ?_⟩
  rw [minor, coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have he : (evalRingHom (0 : K)).mapMatrix ((rows b).submatrix id a) = M.submatrix id a := by
    ext i j
    simp [M, coeff_zero_eq_eval_zero]
  rwa [he]


omit [Fintype ι] in
/-- The row of minors obtained by replacing one selected column by
each possible column is an actual polynomial relation. -/
theorem minors_mem (b : Basis (Fin m) K[X] N) (a : Fin m → ι) (j : Fin m) :
    (fun k => minor (rows b) (update a j k)) ∈ N := by
  let M := (rows b).submatrix id a
  have he : (fun k => minor (rows b) (update a j k)) =
      ∑ i, M.adjugate j i • (b i).val := by
    funext k
    rw [minor_update, Matrix.cramer_eq_adjugate_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      M, rows, Matrix.of_apply]
  rw [he]
  exact N.sum_mem (fun i _ => N.smul_mem _ (b i).prop)

omit [Fintype ι] in
theorem minors_identity (b : Basis (Fin m) K[X] N) (a : Fin m → ι) (p : N) (k : ι) :
    ∑ j, p.val (a j) * minor (rows b) (update a j k) = minor (rows b) a * p.val k := by
  let M := (rows b).submatrix id a
  let v := fun i => rows b i k
  calc
    _ = ∑ j, (∑ i, b.repr p i * M i j) * (M.cramer v j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [minor_update]
      exact congrArg (fun z => z * M.cramer v j) (rows_repr b p (a j)).symm
    _ = ∑ i, b.repr p i * (M *ᵥ M.cramer v) i := by
      simp only [Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Matrix.mulVec_cramer, ← rows_repr b p k, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      exact mul_left_comm _ _ _

/-- Projection to any single coefficient preserves an entire saturated
stable module. No choice of a frame or nonvanishing minors is assumed. -/
theorem Stable.coefficient [LinearOrder K] [IsStrictOrderedRing K]
    {g : ι → ℕ} {r : ℕ} (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (p : ι → K[X]) (hp : p ∈ N) (n : ℕ) :
    (fun k => C ((p k).coeff n)) ∈ N := by
  classical
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun K[X] ι) N
  obtain ⟨Q, hQ⟩ := h.rows_stable b
  obtain ⟨a, ha⟩ := h.nonzero_minor b
  have hm := (hQ.constant_minors hg hn ⟨a, ha⟩).2
  let w := fun u => (minor (rows b) u).coeff 0
  have hw (u : Fin m → ι) : minor (rows b) u = C (w u) := hm u
  let d := w a
  have he : (fun k => C ((p k).coeff n)) =
      C d⁻¹ • ∑ j, C ((p (a j)).coeff n) • (fun k => minor (rows b) (update a j k)) := by
    funext k
    have hc := congrArg (fun f : K[X] => f.coeff n) (minors_identity b a ⟨p, hp⟩ k)
    simp only [hw, finsetSum_coeff, coeff_mul_C, coeff_C_mul] at hc
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hw, ← map_mul, ← map_sum]
    apply congrArg C
    rw [hc, ← mul_assoc, inv_mul_cancel₀ (show w a ≠ 0 from ha), one_mul]
  rw [he]
  exact N.smul_mem _ (N.sum_mem fun j _ => N.smul_mem _ (minors_mem b a j))

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationNormal.lean

/-!
# Invariant subspaces of a normal matrix over an ordered field

For the explicit projection onto a subspace use its Gram matrix.
If the subspace is invariant and the matrix is normal, the commutator
with this projection has squared Frobenius norm zero. This proof works
over the rationals, without passing to an algebraic closure.
-/

namespace BinomialPowerSums.SeedPropagation

open Matrix Finset Module
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem trace_zero (Q : Matrix ι ι K) (h : (Q * Qᵀ).trace = 0) : Q = 0 := by
  have hp (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ (Q * Qᵀ) i i := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg _
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg hp).mp h i (mem_univ _)
  have hz : Q i ⬝ᵥ Q i = 0 := hi
  exact congrFun (dotProduct_self_eq_zero.mp hz) j

theorem projection_commutes (P M : Matrix ι ι K) (hs : Pᵀ = P) (hp : P * P = P)
    (hn : M * Mᵀ = Mᵀ * M) (hc : P * M * P = M * P) : P * M = M * P := by
  have hc' : P * Mᵀ * P = P * Mᵀ := by
    have ht := congrArg Matrix.transpose hc
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hs,
      ← Matrix.mul_assoc] at ht
    exact ht
  apply sub_eq_zero.mp
  apply trace_zero
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hs,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have h₁ : P * M * (P * Mᵀ) = M * P * Mᵀ := by rw [← Matrix.mul_assoc, hc]
  have h₂ : M * P * (Mᵀ * P) = M * P * Mᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hc', Matrix.mul_assoc]
  have h₃ : M * P * (P * Mᵀ) = M * P * Mᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hp, Matrix.mul_assoc]
  rw [h₁, h₂, h₃, sub_self, sub_zero, Matrix.trace_sub,
    Matrix.mul_assoc, ← Matrix.mul_assoc M, hn,
    Matrix.trace_mul_comm P, Matrix.mul_assoc, hp]
  rw [Matrix.mul_assoc Mᵀ, Matrix.trace_mul_comm Mᵀ]
  exact sub_self _

/-- A symmetric projection with the specified image, constructed
over the base field even when the basis cannot be normalized there. -/
theorem exists_projection (U : Submodule K (ι → K)) :
    ∃ P : Matrix ι ι K, Pᵀ = P ∧ (∀ v, P *ᵥ v ∈ U) ∧ ∀ v ∈ U, P *ᵥ v = v := by
  classical
  let b := Module.finBasis K U
  let E : Matrix ι (Fin (finrank K U)) K := Matrix.of fun i j => (b j).val i
  have hi : LinearIndependent K E.col :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hu : IsUnit (Eᵀ * E).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Eᵀ * E).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr hi
  let P := E * (Eᵀ * E)⁻¹ * Eᵀ
  have he : P * E = E := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hsum (v : Fin (finrank K U) → K) :
      E *ᵥ v = ∑ i, v i • (b i).val := by
    funext k
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · intro v
    unfold P
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsum]
    exact U.sum_mem fun j _ => U.smul_mem _ (b j).prop
  · intro v hv
    let w := (⟨v, hv⟩ : U)
    have hw : E *ᵥ (fun i => b.repr w i) = v := by
      rw [hsum]
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg U.subtype (b.sum_repr w)
    rw [← hw, Matrix.mulVec_mulVec, he]

/-- Every invariant subspace of a finite normal matrix is also invariant
under its transpose. -/
theorem transpose_invariant {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M)
    (U : Submodule K (ι → K)) (hU : ∀ v ∈ U, M *ᵥ v ∈ U) (v : ι → K) (hv : v ∈ U) :
    Mᵀ *ᵥ v ∈ U := by
  obtain ⟨P, hs, hm, hf⟩ := exists_projection U
  have hp : P * P = P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, hf _ (hm x)]
  have hc : P * M * P = M * P := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf _ (hU _ (hm x))]
  have he := congrArg Matrix.transpose (projection_commutes P M hs hp hn hc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hs] at he
  have hz := hm (Mᵀ *ᵥ v)
  rw [Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hf _ hv] at hz
  exact hz

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationCyclic.lean

/-!
# Separating the cyclic jet row from the module of relations

Let `N` be a saturated module of polynomial relations, stable under the
connection. We take the orthogonal complement of every homogeneous part
of every constant relation. This complement is stable under the transpose
of the normal total shift. Normality and grading then give stability under
each shift separately.
-/

namespace BinomialPowerSums.SeedPropagation

open Matrix Polynomial Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def layer (g : ι → ℕ) (d : ℤ) (v : ι → K) : ι → K :=
  fun i => if (g i : ℤ) = d then v i else 0

/-- The orthogonal complement of the graded hull of the constant relations. -/
def visible (g : ι → ℕ) (N : Submodule K[X] (ι → K[X])) : Submodule K (ι → K) where
  carrier := {v | ∀ c : ι → K, (fun i => C (c i)) ∈ N → ∀ d, v ⬝ᵥ layer g d c = 0}
  zero_mem' _ _ _ := zero_dotProduct _
  add_mem' hu hv c hc d := by rw [add_dotProduct, hu c hc d, hv c hc d, add_zero]
  smul_mem' a v hv c hc d := by rw [smul_dotProduct, hv c hc d, smul_zero]

variable {A B : Matrix ι ι K} {g : ι → ℕ} {r : ℕ} {N : Submodule K[X] (ι → K[X])}

theorem visible_layer {v : ι → K} (hv : v ∈ visible g N) (d : ℤ) :
    layer g d v ∈ visible g N := by
  intro c hc e
  by_cases h : d = e
  · subst e
    rw [← hv c hc d]
    refine sum_congr rfl fun i _ => ?_
    simp only [layer]
    split <;> simp
  · refine sum_eq_zero fun i _ => ?_
    simp only [layer]
    split_ifs <;> first | omega | simp

theorem layer_shift {M : Matrix ι ι K} {t : ℤ}
    (hm : ∀ i j, M i j ≠ 0 → (g j : ℤ) + t = (g i : ℤ))
    (d : ℤ) (v : ι → K) : M *ᵥ layer g d v = layer g (d+t) (M *ᵥ v) := by
  funext i
  by_cases hi : (g i : ℤ) = d+t
  · simp only [Matrix.mulVec, dotProduct, layer, if_pos hi]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : M i j = 0
    · simp [hj]
    have := hm i j hj
    rw [if_pos (show (g j : ℤ) = d by omega)]
  · simp only [Matrix.mulVec, dotProduct, layer, if_neg hi]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : M i j = 0
    · simp [hj]
    have := hm i j hj
    rw [if_neg (show (g j : ℤ) ≠ d by omega), mul_zero]

theorem Grading.raise_layer (hg : Grading g r A B) (d : ℤ) (v : ι → K) :
    A *ᵥ layer g d v = layer g (d+1) (A *ᵥ v) :=
  layer_shift (fun i j h => by have := hg.raise i j h; omega) d v

theorem Grading.wrap_layer (hg : Grading g r A B) (d : ℤ) (v : ι → K) :
    B *ᵥ layer g d v = layer g (d+(1-(r : ℤ))) (B *ᵥ v) :=
  layer_shift (fun i j h => by have := hg.wrap i j h; omega) d v

theorem visible_single [DecidableEq ι] (i : ι)
    (h : ∀ c : ι → K, (fun j => C (c j)) ∈ N → c i = 0) :
    Pi.single i (1 : K) ∈ visible g N := by
  intro c hc d
  simp [single_dotProduct, layer, h c hc]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem visible_disjoint {v : ι → K} (hv : v ∈ visible g N)
    (hn : (fun i => C (v i)) ∈ N) : v = 0 := by
  funext i
  have hh := hv v hn (g i)
  have h₀ : layer g (g i) v ⬝ᵥ layer g (g i) v = 0 := by
    rw [← hh]
    refine sum_congr rfl fun j _ => ?_
    simp only [layer]
    split <;> simp
  simpa [layer] using congrFun (dotProduct_self_eq_zero.mp h₀) i

theorem Stable.constant_shifts (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B)) (c : ι → K)
    (hc : (fun i => C (c i)) ∈ N) :
    (fun i => C ((A *ᵥ c) i)) ∈ N ∧ (fun i => C ((B *ᵥ c) i)) ∈ N := by
  have he := h.closed _ hc
  constructor
  · simpa only [connection, derivative_C, mul_zero, zero_add, finsetSum_coeff, coeff_add,
      coeff_C_mul, coeff_C_zero, coeff_X_mul_zero, add_zero, Matrix.mulVec, dotProduct] using
      h.coefficient hg hn _ he 0
  · simpa only [connection, derivative_C, mul_zero, zero_add, finsetSum_coeff, coeff_add,
      coeff_C_mul, coeff_C, if_neg one_ne_zero, if_true, coeff_X_mul, Matrix.mulVec, dotProduct] using
      h.coefficient hg hn _ he 1

theorem Stable.visible_shifts (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (v : ι → K) (hv : v ∈ visible g N) :
    A *ᵥ v ∈ visible g N ∧ B *ᵥ v ∈ visible g N := by
  have ht (u : ι → K) (hu : u ∈ visible g N) : (A+B)ᵀ *ᵥ u ∈ visible g N := by
    intro c hc d
    obtain ⟨ha, hb⟩ := h.constant_shifts hg hn c hc
    rw [Matrix.mulVec_transpose, ← dotProduct_mulVec, Matrix.add_mulVec, hg.raise_layer,
      hg.wrap_layer, dotProduct_add, hu _ ha, hu _ hb, add_zero]
  have hm (u : ι → K) (hu : u ∈ visible g N) : (A+B) *ᵥ u ∈ visible g N := by
    have hn' : (A+B)ᵀ * (A+B)ᵀᵀ = (A+B)ᵀᵀ * (A+B)ᵀ := by
      rw [Matrix.transpose_transpose, hn]
    simpa only [Matrix.transpose_transpose] using transpose_invariant hn' _ ht u hu
  have ha : A *ᵥ v ∈ visible g N := by
    intro c hc d
    have hd := hm _ (visible_layer hv (d-1)) c hc d
    rw [Matrix.add_mulVec, hg.raise_layer, hg.wrap_layer, sub_add_cancel] at hd
    rw [← hd]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, layer]
    have := hg.order
    split_ifs <;> first | omega | simp
  refine ⟨ha, ?_⟩
  have hb := (visible g N).sub_mem (hm v hv) ha
  rwa [Matrix.add_mulVec, add_sub_cancel_left] at hb

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationOperator.lean

/-!
# Propagation of a scalar annihilator by vanishing of its cyclic row

An Euler operator in polynomial normal form has a distinguished row in the
jet system. This file proves that if the row is a relation for a solution
detecting the distinguished coordinate, every entry of the row vanishes.
Thus the relation holds on the entire system. The argument uses neither a
differential Galois group computation nor analytic continuation.
-/

namespace BinomialPowerSums.SeedPropagation

open Polynomial Matrix Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Coefficients in a given subspace form a polynomial submodule. -/
def coefficientModule (U : Submodule K (ι → K)) : Submodule K[X] (ι → K[X]) where
  carrier := {p | ∀ n : ℕ, (fun i => (p i).coeff n) ∈ U}
  zero_mem' n := by simp only [Pi.zero_apply, coeff_zero]; exact U.zero_mem
  add_mem' {p q} hp hq n := by
    simp only [Pi.add_apply, coeff_add]
    exact U.add_mem (hp n) (hq n)
  smul_mem' a p hp n := by
    have he : (fun i => ((a • p) i).coeff n) =
        ∑ ij ∈ antidiagonal n, a.coeff ij.1 • (fun i => (p i).coeff ij.2) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, coeff_mul, Finset.sum_apply]
    rw [he]
    exact U.sum_mem fun ij _ => U.smul_mem _ (hp _)

variable {A B : Matrix ι ι K} {g : ι → ℕ} {r : ℕ} {N : Submodule K[X] (ι → K[X])}

theorem connection_mem {U : Submodule K (ι → K)}
    (hu : ∀ v ∈ U, A *ᵥ v ∈ U ∧ B *ᵥ v ∈ U)
    {p : ι → K[X]} (hp : p ∈ coefficientModule U) :
    connection A B p ∈ coefficientModule U := by
  intro n
  have hx := (coefficientModule U).smul_mem (X : K[X]) hp
  have hd (i : ι) : (X * derivative (p i)).coeff n = (n : K) * (p i).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]
  simp only [connection, coeff_add, hd, finsetSum_coeff, coeff_C_mul, sum_add_distrib]
  exact U.add_mem (U.smul_mem (n : K) (hp n)) (U.add_mem (hu _ (hp n)).1 (hu _ (hx n)).2)

variable [DecidableEq ι]

/-- The cyclic row of the normal-form operator `∑ x^j Q_j(δ)`. -/
def operatorRow (A B : Matrix ι ι K) (i : ι) {d : ℕ} (Q : Fin (d+1) → K[X]) :
    ι → K[X] :=
  ∑ j, (X ^ j.val : K[X]) •
    (Q j).sum (fun k a => C a • (connection A B)^[k] (Pi.single i 1))

/-- If a scalar annihilator gives a relation in the module, it gives the
identically zero jet row. Only constant relations have to be tested at `i`. -/
theorem Stable.operatorRow_zero [LinearOrder K] [IsStrictOrderedRing K]
    (h : Stable A B N) (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (i : ι) (hi : ∀ c : ι → K, (fun j => C (c j)) ∈ N → c i = 0)
    {d : ℕ} (Q : Fin (d+1) → K[X]) (hp : operatorRow A B i Q ∈ N) :
    operatorRow A B i Q = 0 := by
  let U := visible g N
  let V := coefficientModule U
  have hv (k : ℕ) : (connection A B)^[k] (Pi.single i 1) ∈ V := by
    induction k with
    | zero =>
      intro n
      have he : (fun j => ((Pi.single i 1 : ι → K[X]) j).coeff n) =
          (1 : K[X]).coeff n • Pi.single i (1 : K) := by
        funext j
        by_cases hij : i = j
        · subst j
          simp
        · simp [Ne.symm hij]
      rw [Function.iterate_zero_apply, he]
      exact U.smul_mem _ (visible_single i hi)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact connection_mem (h.visible_shifts hg hn) ih
  have hv' : operatorRow A B i Q ∈ V := by
    refine V.sum_mem fun j _ => V.smul_mem _ ?_
    rw [Polynomial.sum_def]
    exact V.sum_mem fun k _ => V.smul_mem _ (hv k)
  funext j
  ext n
  rw [Pi.zero_apply, coeff_zero]
  exact congrFun (visible_disjoint (hv' n) (h.coefficient hg hn _ hp n)) j

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedJetRelations.lean

/-!
# Propagating an Euler equation from one solution vector

The logarithmic evaluation kernel is saturated since the forward shift is
injective. Its stability comes from the jet equations. The distinguished
constant coefficient detects the cyclic coordinate of every constant row.
-/

namespace BinomialPowerSums.SeedJetEvaluation

open Polynomial SeedFactorialContinuation SeedPropagation Matrix
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A B : Matrix ι ι K} {H : ι → LogSeries K}

def Horizontal (A B : Matrix ι ι K) (H : ι → LogSeries K) : Prop :=
  ∀ i, eulerAction X (H i) = ∑ j, (A j i • H j + B j i • shift 1 (H j))

theorem Horizontal.evaluate (h : Horizontal A B H) (p : ι → K[X]) :
    value H (connection A B p) = delta (value H p) := by
  have hδ (i) : delta (H i) = ∑ j, (A j i • H j + B j i • move (H j)) := h i
  change (∑ k, act (connection A B p k) (H k)) = delta (∑ i, act (p i) (H i))
  rw [map_sum]
  simp only [connection,map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,
    delta_act,hδ,Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (C _),map_mul,Module.End.mul_apply,act_C]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm X,mul_comm (C _),mul_assoc,map_mul,Module.End.mul_apply,
      map_mul,Module.End.mul_apply,act_C,act_X,map_smul]

theorem Horizontal.stable (h : Horizontal A B H) : Stable A B (relations H) where
  saturated p hp := by
    change value H (X • p) = 0 at hp
    rw [value_smul,act_X] at hp
    exact move_injective (hp.trans (map_zero move).symm)
  closed p hp := by
    change value H p = 0 at hp
    change value H (connection A B p) = 0
    rw [h.evaluate,hp,map_zero]

variable [DecidableEq ι]

theorem Horizontal.operator (h : Horizontal A B H) (i : ι) {d : ℕ}
    (Q : Fin (d+1) → K[X]) :
    value H (operatorRow A B i Q) = applyOperator Q (H i) := by
  have hi (n : ℕ) : value H ((connection A B)^[n] (Pi.single i 1)) =
      delta^[n] (H i) := by
    induction n with
    | zero => exact value_single H i
    | succ n ih =>
      rw [Function.iterate_succ_apply',h.evaluate,ih,Function.iterate_succ_apply']
  rw [operatorRow,map_sum]
  have he : applyOperator Q (H i) = ∑ j : Fin (d+1), shift j.val (eulerAction (Q j) (H i)) := by
    funext n
    simp only [applyOperator,Finset.sum_apply]
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [value_smul,act_X_pow]
  simp only [Polynomial.sum,map_sum,value_smul,act_C,hi,euler_expansion]

theorem initial_detects (i : ι) (hi : ∀ j, H j 0 = if j = i then 1 else 0)
    (c : ι → K) (hc : (fun j => C (c j)) ∈ relations H) : c i = 0 := by
  change (∑ j, act (C (c j)) (H j)) = 0 at hc
  have hh := congrFun hc 0
  simp [act_C,Finset.sum_apply,hi,smul_ite] at hh
  exact hh

/-- Any equation on the normalized vector holds on every horizontal vector. -/
theorem propagate [LinearOrder K] [IsStrictOrderedRing K] {g : ι → ℕ} {r : ℕ}
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (h : Horizontal A B H) (i : ι) (hi : ∀ j, H j 0 = if j = i then 1 else 0)
    {d : ℕ} (Q : Fin (d+1) → K[X]) (hp : applyOperator Q (H i) = 0)
    {G : ι → LogSeries K} (hG : Horizontal A B G) :
    applyOperator Q (G i) = 0 := by
  have hz := h.stable.operatorRow_zero hg hn i (initial_detects i hi) Q
    ((h.operator i Q).trans hp)
  rw [← hG.operator,hz,map_zero]

end
end BinomialPowerSums.SeedJetEvaluation


-- SOURCE: BinomialPowerSums/SeedPropagationTensor.lean

/-!
# Polynomial invariant lines in arbitrary signed Bessel tensor powers

There is one factor of the equation `δ^r y = ε x y` for each index in
a finite type `J`. The two coefficients of the transposed connection
act on relations between jet products. At `x = 1` their sum is normal,
because every factor acts by a signed cyclic permutation commuting with
all the other factors and their transposes.
-/

namespace BinomialPowerSums.SeedPropagation.Tensor

open Matrix Polynomial Finset Function
noncomputable section

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K] {s : ℕ}

/-- Multi-indices of jets, each of order strictly less than `s+1`. -/
abbrev Index (J : Type*) (s : ℕ) := J → Fin (s+1)

def grade (a : Index J s) : ℕ := ∑ j, (a j).val

def prev (j : J) (a : Index J s) : Index J s := update a j (a j - 1)
def next (j : J) (a : Index J s) : Index J s := update a j (a j + 1)

omit [Fintype J] in
@[simp] theorem next_prev (j : J) (a : Index J s) : next j (prev j a) = a := by
  simp [prev, next]

omit [Fintype J] in
@[simp] theorem prev_next (j : J) (a : Index J s) : prev j (next j a) = a := by
  simp [prev, next]

omit [Fintype J] in
theorem commute {i j : J} (h : i ≠ j) (a : Index J s) :
    next j (prev i a) = prev i (next j a) := by
  simp only [next, prev, update_of_ne h, update_of_ne h.symm, update_comm h]

/-- A single factor, evaluated at `x=1`. -/
def cycle (s : ℕ) (ε : J → K) (j : J) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => if prev j a = b then (if a j = 0 then ε j else 1) else 0

theorem cycle_apply (ε : J → K) (j : J) (v : Index J s → K) (a : Index J s) :
    (cycle s ε j *ᵥ v) a = (if a j = 0 then ε j else 1) * v (prev j a) := by
  simp [Matrix.mulVec, dotProduct, cycle, ite_mul]

theorem cycle_transpose_apply (ε : J → K) (j : J) (v : Index J s → K) (a : Index J s) :
    ((cycle s ε j)ᵀ *ᵥ v) a =
      (if next j a j = 0 then ε j else 1) * v (next j a) := by
  have he (b : Index J s) : prev j b = a ↔ b = next j a := by
    constructor
    · intro h
      rw [← h, next_prev]
    · rintro rfl
      rw [prev_next]
  simp [Matrix.mulVec, dotProduct, cycle, he, ite_mul]

theorem cycle_commutes_transpose (s : ℕ) (ε : J → K) (hε : ∀ j, ε j * ε j = 1) (i j : J) :
    cycle s ε i * (cycle s ε j)ᵀ = (cycle s ε j)ᵀ * cycle s ε i := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, ← mulVec_mulVec, cycle_apply, cycle_transpose_apply,
    cycle_transpose_apply, cycle_apply]
  by_cases hij : i = j
  · subst j
    simp only [next_prev, prev_next, ← mul_assoc]
    split_ifs <;> simp [hε]
  · have h1 : next j a i = a i := update_of_ne hij _ _
    have h2 : next j (prev i a) j = next j a j := by
      rw [commute hij]
      exact update_of_ne (Ne.symm hij) _ _
    rw [h1, h2, commute hij, mul_left_comm]

theorem cycles_normal (s : ℕ) (ε : J → K) (hε : ∀ j, ε j * ε j = 1) :
    (∑ i, cycle s ε i) * (∑ i, cycle s ε i)ᵀ =
      (∑ i, cycle s ε i)ᵀ * (∑ i, cycle s ε i) := by
  rw [transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun j _ => cycle_commutes_transpose s ε hε i j

/-- The coefficient of the connection that raises one jet index. -/
def raise (s : ℕ) (ε : J → K) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => ∑ j, if a j = 0 then 0 else cycle s ε j a b

/-- The coefficient multiplying `x` when a jet wraps from order `s` to zero. -/
def wrap (s : ℕ) (ε : J → K) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => ∑ j, if a j = 0 then cycle s ε j a b else 0

theorem raise_add_wrap (s : ℕ) (ε : J → K) : raise s ε + wrap s ε = ∑ j, cycle s ε j := by
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [raise, wrap, Matrix.of_apply, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem grade_prev (j : J) (a : Index J s) :
    grade (prev j a) + 1 = grade a + if a j = 0 then s+1 else 0 := by
  have hsum : ∑ i ∈ univ.erase j, (prev j a i).val = ∑ i ∈ univ.erase j, (a i).val := by
    refine sum_congr rfl fun i hi => ?_
    rw [prev, update_of_ne (mem_erase.mp hi).1]
  unfold grade
  rw [← sum_erase_add _ _ (mem_univ j), hsum,
    ← sum_erase_add _ (fun i => (a i).val) (mem_univ j)]
  simp only [prev, update_self]
  by_cases hj : a j = 0
  · rw [if_pos hj, hj, zero_sub, Fin.coe_neg_one, Fin.val_zero]
    omega
  · have hpos := (Fin.val_ne_zero_iff.mpr hj)
    rw [if_neg hj, Fin.val_sub_one_of_ne_zero hj]
    omega

theorem grading (hs : 0 < s) (ε : J → K) : Grading grade (s+1) (raise s ε) (wrap s ε) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a b hab
    by_contra h
    apply hab
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : a j = 0
    · rw [if_pos hj]
    have hne : prev j a ≠ b := by
      rintro rfl
      exact h (by simpa only [if_neg hj, add_zero] using grade_prev j a)
    simp [cycle, hne]
  · intro a b hab
    by_contra h
    apply hab
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : a j = 0
    · have hne : prev j a ≠ b := by
        rintro rfl
        exact h (by simpa only [if_pos hj] using grade_prev j a)
      simp [cycle, hne]
    rw [if_neg hj]

/-- For any number of factors, each independently signed, polynomial
invariant lines are constant after choosing a generator nonzero at zero. -/
theorem invariant_line_constant [LinearOrder K] [IsStrictOrderedRing K]
    (hs : 0 < s) (ε : J → K) (hε : ∀ j, ε j * ε j = 1)
    {p : Index J s → K[X]} {q : K[X]} (h : LineEquation (raise s ε) (wrap s ε) p q)
    (hp : ∃ a, (p a).coeff 0 ≠ 0) :
    q = 0 ∧ ∀ a, p a = C ((p a).coeff 0) := by
  apply (grading hs ε).constant h _ hp
  rw [raise_add_wrap]
  exact cycles_normal s ε hε

end
end BinomialPowerSums.SeedPropagation.Tensor


-- SOURCE: BinomialPowerSums/SeedPropagationPair.lean

/-!
# The two signed Bessel factors in the usual pair coordinates

The two matrices are the specialization of the finite tensor action to
a pair. This file records explicit formulas both on polynomial rows and
on columns with values in an arbitrary module.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Matrix Finset
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

abbrev Index (s : ℕ) := Fin (s+1) × Fin (s+1)

def toTensor (s : ℕ) : Index s ≃ Tensor.Index Bool s where
  toFun p b := if b then p.1 else p.2
  invFun f := (f true, f false)
  left_inv _ := rfl
  right_inv f := by funext b; cases b <;> rfl

def signs (ε : K) (b : Bool) := if b then 1 else ε

def raise (s : ℕ) (ε : K) : Matrix (Index s) (Index s) K :=
  (Tensor.raise s (signs ε)).submatrix (toTensor s) (toTensor s)

def wrap (s : ℕ) (ε : K) : Matrix (Index s) (Index s) K :=
  (Tensor.wrap s (signs ε)).submatrix (toTensor s) (toTensor s)

theorem grading (hs : 0 < s) (ε : K) :
    Grading (Tensor.grade ∘ toTensor s) (s+1) (raise s ε) (wrap s ε) := by
  have h := Tensor.grading hs (signs ε)
  exact ⟨h.order, fun i j => h.raise _ _, fun i j => h.wrap _ _⟩

theorem normal (s : ℕ) (ε : K) (hε : ε * ε = 1) :
    (raise s ε + wrap s ε) * (raise s ε + wrap s ε)ᵀ =
    (raise s ε + wrap s ε)ᵀ * (raise s ε + wrap s ε) := by
  let M := Tensor.raise s (signs ε) + Tensor.wrap s (signs ε)
  have hn : M * Mᵀ = Mᵀ * M := by
    unfold M
    rw [Tensor.raise_add_wrap]
    exact Tensor.cycles_normal _ _ (fun j => by cases j <;> simp [signs, hε])
  let e := toTensor s
  change M.submatrix e e * Mᵀ.submatrix e e = Mᵀ.submatrix e e * M.submatrix e e
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hn]

theorem raise_apply (ε : K) (a b : Fin (s+1)) (j : Index s) :
    raise s ε (a,b) j =
      (if (a-1,b) = j then (if a = 0 then 0 else 1) else 0) +
      (if (a,b-1) = j then (if b = 0 then 0 else 1) else 0) := by
  have h₁ : Tensor.prev true (toTensor s (a,b)) = toTensor s (a-1,b) := by
    funext t
    cases t <;> rfl
  have h₂ : Tensor.prev false (toTensor s (a,b)) = toTensor s (a,b-1) := by
    funext t
    cases t <;> rfl
  simp only [raise, Matrix.submatrix_apply, Tensor.raise, Matrix.of_apply,
    Fintype.sum_bool, Tensor.cycle, h₁, h₂, Equiv.apply_eq_iff_eq]
  change (if a = 0 then 0 else if (a-1,b) = j then (if a = 0 then (1 : K) else 1) else 0) +
    (if b = 0 then 0 else if (a,b-1) = j then (if b = 0 then ε else 1) else 0) = _
  split_ifs <;> simp

theorem wrap_apply (ε : K) (a b : Fin (s+1)) (j : Index s) :
    wrap s ε (a,b) j =
      (if (a-1,b) = j then (if a = 0 then 1 else 0) else 0) +
      (if (a,b-1) = j then (if b = 0 then ε else 0) else 0) := by
  have h₁ : Tensor.prev true (toTensor s (a,b)) = toTensor s (a-1,b) := by
    funext t
    cases t <;> rfl
  have h₂ : Tensor.prev false (toTensor s (a,b)) = toTensor s (a,b-1) := by
    funext t
    cases t <;> rfl
  simp only [wrap, Matrix.submatrix_apply, Tensor.wrap, Matrix.of_apply,
    Fintype.sum_bool, Tensor.cycle, h₁, h₂, Equiv.apply_eq_iff_eq]
  change (if a = 0 then (if (a-1,b) = j then (if a = 0 then (1 : K) else 1) else 0) else 0) +
    (if b = 0 then (if (a,b-1) = j then (if b = 0 then ε else 1) else 0) else 0) = _
  split_ifs <;> simp

theorem connection_apply (ε : K) (p : Index s → K[X]) (a b : Fin (s+1)) :
    connection (raise s ε) (wrap s ε) p (a,b) = X * derivative (p (a,b)) +
      ((if a = 0 then X * p (a-1,b) else p (a-1,b)) +
       (if b = 0 then C ε * (X * p (a,b-1)) else p (a,b-1))) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [connection, raise_apply, wrap_apply, ha, hb, apply_ite C, ite_mul,
      add_mul, sum_add_distrib, add_comm]

theorem column {V : Type*} [AddCommGroup V] [Module K V]
    (ε : K) (H G : Index s → V) (a b : Fin (s+1)) :
    (∑ j, (raise s ε j (a,b) • H j + wrap s ε j (a,b) • G j)) =
      (if a+1 = 0 then G (a+1,b) else H (a+1,b)) +
      (if b+1 = 0 then ε • G (a,b+1) else H (a,b+1)) := by
  have h₁ (j : Index s) : (j.1-1, j.2) = (a,b) ↔ j = (a+1,b) := by
    simp [Prod.ext_iff, sub_eq_iff_eq_add]
  have h₂ (j : Index s) : (j.1, j.2-1) = (a,b) ↔ j = (a,b+1) := by
    simp [Prod.ext_iff, sub_eq_iff_eq_add]
  have hr (j : Index s) : raise s ε j (a,b) =
      (if j = (a+1,b) then (if j.1 = 0 then 0 else 1) else 0) +
      (if j = (a,b+1) then (if j.2 = 0 then 0 else 1) else 0) := by
    simpa only [h₁, h₂] using raise_apply ε j.1 j.2 (a,b)
  have hw (j : Index s) : wrap s ε j (a,b) =
      (if j = (a+1,b) then (if j.1 = 0 then 1 else 0) else 0) +
      (if j = (a,b+1) then (if j.2 = 0 then ε else 0) else 0) := by
    simpa only [h₁, h₂] using wrap_apply ε j.1 j.2 (a,b)
  simp only [hr, hw, add_smul, ite_smul, zero_smul, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true, one_smul]
  split_ifs <;> simp [add_comm]

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/SeedPropagationVector.lean

/-!
# Horizontal jet columns for actual logarithmic Bessel products

All pairs of members of the two canonical Bessel bases give horizontal
columns of the same polynomial system. The holomorphic pair singles
out the coordinate `(0,0)` at the origin.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Finset SeedFactorialContinuation SeedBesselContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

theorem euler_convolution (f g : LogSeries K) :
    eulerAction X (convolution f g) =
      convolution (eulerAction X f) g + convolution f (eulerAction X g) := by
  funext n
  simp only [eulerAction, convolution, map_sum, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  have he : (n : K) = (ij.1 : K) + (ij.2 : K) := by
    have hadd : ij.1 + ij.2 = n := by simpa using hij
    rw [← hadd, Nat.cast_add]
  rw [he]
  simp only [X_comp, action_add, action_C, action_X, derivative_mul, smul_eq_C_mul, map_add]
  ring

theorem shift_convolution_left (f g : LogSeries K) :
    convolution (shift 1 f) g = shift 1 (convolution f g) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    rw [convolution, Finset.Nat.sum_antidiagonal_succ]
    simp [shift, convolution]

theorem shift_convolution_right (f g : LogSeries K) :
    convolution f (shift 1 g) = shift 1 (convolution f g) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    rw [convolution, Finset.Nat.sum_antidiagonal_succ']
    simp [shift, convolution]

theorem euler_one (f : LogSeries K) : eulerAction (X^0) f = f := by
  funext n
  simp [eulerAction, action]

theorem jet_step {ε : K} {f : LogSeries K} (hf : BesselSolution (s+1) ε f)
    (a : Fin (s+1)) :
    eulerAction X (eulerAction (X^a.val) f) =
      if a+1 = 0 then ε • shift 1 (eulerAction (X^(a+1 : Fin (s+1)).val) f)
      else eulerAction (X^(a+1 : Fin (s+1)).val) f := by
  have he : eulerAction X (eulerAction (X^a.val) f) = eulerAction (X^(a.val+1)) f := by
    funext n
    rw [eulerAction, eulerAction, eulerAction, pow_succ', mul_comp, action_mul]
  rw [he]
  rcases eq_or_lt_of_le (Fin.le_last a) with ha | ha
  · subst a
    rw [Fin.last_add_one, if_pos rfl, Fin.val_zero, euler_one, Fin.val_last,
      (bessel_iff_euler_equation _ _ _).mp hf]
    funext n
    simp [shift, smul_ite]
  · rw [if_neg (Fin.add_one_pos a ha).ne', Fin.val_add_one_of_lt ha]

variable [CharZero K]

/-- A full horizontal column, one for each pair of local basis solutions. -/
def vector (ε : K) (a b : Fin (s+1)) (i : Index s) : LogSeries K :=
  convolution (eulerAction (X ^ i.1.val) (basisSeries (s+1) 1 a.val))
    (eulerAction (X ^ i.2.val) (basisSeries (s+1) ε b.val))

theorem vector_zero (ε : K) (a b : Fin (s+1)) :
    vector ε a b (0,0) = convolution (basisSeries (s+1) 1 a.val)
      (basisSeries (s+1) ε b.val) := by
  simp only [vector, Fin.val_zero, euler_one]

theorem vector_equation (ε : K) (a b : Fin (s+1)) (i : Index s) :
    eulerAction X (vector ε a b i) =
      ∑ j, (raise s ε j i • vector ε a b j + wrap s ε j i • shift 1 (vector ε a b j)) := by
  obtain ⟨u,v⟩ := i
  rw [column ε (vector ε a b) (fun j => shift 1 (vector ε a b j)) u v]
  simp only [vector, euler_convolution,
    jet_step (basisSeries_solution (1 : K) a.isLt), jet_step (basisSeries_solution ε b.isLt)]
  split_ifs <;> simp only [one_smul, convolution_smul_right,
    shift_convolution_left, shift_convolution_right]

theorem vector_initial (s : ℕ) (ε : K) (i : Index s) :
    vector ε 0 0 i 0 = if i = (0,0) then 1 else 0 := by
  have he (e : K) (j : Fin (s+1)) :
      eulerAction (X^j.val) (basisSeries (s+1) e 0) 0 =
      if j = 0 then 1 else 0 := by
    simp only [eulerAction, Nat.cast_zero, map_zero, add_zero, comp_X,
      basisSeries_initial, dividedPower_zero, action_X_pow]
    by_cases hj : j = 0
    · simp [hj]
    rw [if_neg hj]
    exact iterate_derivative_eq_zero (by
      rw [natDegree_one]
      exact Nat.pos_of_ne_zero
        (Fin.val_ne_zero_iff.mpr hj))
  simp only [vector, convolution, Finset.Nat.antidiagonal_zero, sum_singleton,
    Fin.val_zero, he, Prod.ext_iff]
  split_ifs <;> simp_all

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/GeometricObstructionIndicial.lean


/-! # Indicial bounds for the full logarithmic solution space

A nonzero polynomial-coefficient Euler operator has at most its order
many independent solutions in K[log x][[x]]. Its first nonzero row q
gives a finer bound. At a natural exponent n the only free data are
the coefficients of log degrees below the multiplicity of n as a root
of q. We retain these jets at every natural root and prove uniqueness
by induction on n, without imposing a uniform bound on log degrees.
-/



namespace BinomialPowerSums.SeedIndicialBound

open SeedFactorialContinuation Polynomial
noncomputable section

variable {K : Type*} [Field K] {d m : ℕ} {Q : Fin (d+1) → K[X]}

/-- All logarithmic solutions of the given Euler operator. -/
def solutionSpace (Q : Fin (d+1) → K[X]) : Submodule K (LogSeries K) where
  carrier := {f | applyOperator Q f = 0}
  zero_mem' := by
    change applyOperator Q 0 = 0
    funext n
    simp [applyOperator,shift,eulerAction]
  add_mem' := by
    intro f g hf hg
    change applyOperator Q f = 0 at hf
    change applyOperator Q g = 0 at hg
    change applyOperator Q (f+g) = 0
    have he : applyOperator Q (f+g) = applyOperator Q f + applyOperator Q g := by
      funext n
      simp only [applyOperator,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,hg,zero_add]
  smul_mem' := by
    intro a f hf
    change applyOperator Q f = 0 at hf
    change applyOperator Q (a • f) = 0
    have he : applyOperator Q (a • f) = a • applyOperator Q f := by
      funext n
      simp only [applyOperator,Pi.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,smul_zero]

@[simp] theorem mem_solutionSpace {f : LogSeries K} :
    f ∈ solutionSpace Q ↔ applyOperator Q f = 0 := Iff.rfl

/-- The shifted indicial action has the same kernel as a pure derivative. -/
theorem indicial_kernel {q : K[X]} (hq : q ≠ 0) (a : K) (p : K[X]) :
    action (q.comp (X + C a)) p = 0 ↔ derivative^[rootMultiplicity a q] p = 0 := by
  obtain ⟨r,he,hr⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq a
  have hr0 : (r.comp (X + C a)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
    exact fun h => hr (dvd_iff_isRoot.mpr h)
  have hq' : q.comp (X + C a) = r.comp (X + C a) * X ^ rootMultiplicity a q := by
    conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  rw [hq',action_mul,action_X_pow]
  exact map_eq_zero_iff _ (action_injective _ hr0)

/-- When lower coefficients vanish, just one row contributes to the
coefficient at n plus the first nonzero operator index. -/
theorem first_row {k : Fin (d+1)} (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (n : ℕ) (h : ∀ j < n, f j = 0) :
    action ((Q k).comp (X + C (n : K))) (f n) = 0 := by
  have he := congrFun hf (n+k.val)
  rw [applyOperator,Finset.sum_eq_single k] at he
  · simpa only [shift,if_pos (Nat.le_add_left k.val n),eulerAction,
      Nat.add_sub_cancel,Pi.zero_apply] using he
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [hk i hlt,shift,eulerAction,action]
    · by_cases he' : i.val ≤ n+k.val
      · rw [shift,if_pos he',eulerAction,h _ (by omega),map_zero]
      · rw [shift,if_neg he']
  · simp

variable [CharZero K]

/-- The restriction to the indicial jets is injective. -/
theorem zero_of_jets {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (hj : ∀ n : ℕ, ∀ i < rootMultiplicity (n : K) (Q k), (f n).coeff i = 0) :
    f = 0 := by
  funext n
  change f n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hder := (indicial_kernel hne (n : K) (f n)).mp (first_row hk hf n ih)
    rcases (iterate_derivative_zero_iff _ _).mp hder with he | hd
    · exact he
    · exact leadingCoeff_eq_zero.mp (hj n (f n).natDegree hd)

section Coordinates

variable [DecidableEq K]

private abbrev Jets (q : K[X]) :=
  Σ a : ↥q.roots.toFinset, Fin (rootMultiplicity a.val q)

omit [CharZero K] in
private theorem card_jets (q : K[X]) : Fintype.card (Jets q) = q.roots.card := by
  unfold Jets
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,← count_roots]
  rw [Finset.sum_coe_sort q.roots.toFinset (fun a => q.roots.count a)]
  exact Multiset.toFinset_sum_count_eq q.roots

private def jetMap (Q : Fin (d+1) → K[X]) (k : Fin (d+1)) :
    solutionSpace Q →ₗ[K] (Jets (Q k) → K) where
  toFun f j := (f.val (Function.invFun (Nat.cast : ℕ → K) j.1.val)).coeff j.2.val
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp

private theorem jetMap_injective {k : Fin (d+1)} (hne : Q k ≠ 0)
    (hk : ∀ i < k, Q i = 0) : Function.Injective (jetMap Q k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  apply zero_of_jets hne hk f.property
  intro n i hi
  have hroot : (n : K) ∈ (Q k).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots',← rootMultiplicity_pos']
    exact Nat.zero_lt_of_lt hi
  have he := congrFun hf ⟨⟨(n : K),hroot⟩,⟨i,hi⟩⟩
  change (f.val (Function.invFun (Nat.cast : ℕ → K) (n : K))).coeff i = 0 at he
  rwa [Function.leftInverse_invFun (Nat.cast_injective (R := K)) n] at he

end Coordinates

/-- A fine bound counting roots with multiplicity of the first nonzero
row. Only natural roots enter the injectivity argument. -/
theorem first_row_bound {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0) :
    FiniteDimensional K (solutionSpace Q) ∧
      Module.finrank K (solutionSpace Q) ≤ (Q k).roots.card := by
  classical
  have hi := jetMap_injective hne hk
  refine ⟨FiniteDimensional.of_injective (jetMap Q k) hi,?_⟩
  simpa only [Module.finrank_pi,card_jets] using LinearMap.finrank_le_finrank_of_injective hi

/-- A nonzero Euler operator of order at most m admits at most m
independent logarithmic solutions. -/
theorem dimension_bound (hne : Q ≠ 0) (ho : ∀ j, (Q j).natDegree ≤ m) :
    FiniteDimensional K (solutionSpace Q) ∧ Module.finrank K (solutionSpace Q) ≤ m := by
  classical
  let s := Finset.univ.filter (fun i => Q i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.min' hs
  have hk : Q k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hmin (i) (hi : i < k) : Q i = 0 := by
    by_contra h
    exact hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨hfd,hb⟩ := first_row_bound hk hmin
  exact ⟨hfd,hb.trans ((Polynomial.card_roots' _).trans (ho k))⟩

/-- A full-dimensional family of solutions exhausts the solution space. -/
theorem eq_of_le {W : Submodule K (LogSeries K)} (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ m) (h : W ≤ solutionSpace Q)
    (hr : Module.finrank K W = m) : W = solutionSpace Q := by
  obtain ⟨hfd,hb⟩ := dimension_bound hne ho
  exact Submodule.eq_of_le_of_finrank_le h (hb.trans_eq hr.symm)

end
end BinomialPowerSums.SeedIndicialBound


-- SOURCE: BinomialPowerSums/SeedSharpPropagation.lean

/-!
# Every seed equation propagates to the restored product space

After flattening an Euler operator, vanishing on the initial Bessel product
forces its polynomial jet row to vanish. Apply the same row to every pair
of Frobenius vectors, then restore the factorials on the image of logarithmic
differentiation.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open SeedPropagation

theorem primitive_zero (r : ℕ) (ε : ℚ) :
    primitive r ε 0 = convolution (basisSeries r 1 0) (basisSeries r ε 0) := by
  simp [primitive]

variable {s d : ℕ}

theorem on_basis (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X]) (h : applyOperator Q (primitive (s+1) ε 0) = 0)
    (a b : Fin (s+1)) :
    applyOperator Q (convolution (basisSeries (s+1) 1 a.val)
      (basisSeries (s+1) ε b.val)) = 0 := by
  rw [primitive_zero] at h
  have h0 : applyOperator Q (Pair.vector ε (0 : Fin (s+1)) 0 (0,0)) = 0 := by
    rw [Pair.vector_zero]
    exact h
  rw [← Pair.vector_zero]
  exact SeedJetEvaluation.propagate (Pair.grading hs ε) (Pair.normal s ε hε)
    (Pair.vector_equation ε 0 0) (0,0) (Pair.vector_initial s ε) Q h0
    (Pair.vector_equation ε a b)

theorem on_products (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X]) (h : applyOperator Q (primitive (s+1) ε 0) = 0)
    (v : Space ℚ (s+1)) :
    applyOperator Q (productMap (s+1) ε v) = 0 := by
  change productMap (s+1) ε v ∈ solutionSpace Q
  rw [productMap_apply]
  refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  exact Submodule.smul_mem _ _ (on_basis hs ε hε Q h a b)

/-- Propagation for either sign at every exponent at least two. -/
theorem restored_equation (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0)
    (v : Space ℚ (s+1)) :
    applyOperator Q (restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v))) = 0 := by
  apply restored_derivatives_solution
  apply on_products hs ε hε
  apply restore_injective (s+1)
  rw [restore_intertwining,h]
  funext n
  simp [restore,eulerAction]

theorem ordinary_inclusion (hs : 0 < s) (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (1 : ℚ) 0)) = 0) :
    restoredProductSpace (s+1) ≤ solutionSpace Q := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := (mem_restoredProductSpace_iff _ _).mp hf
  exact restored_equation hs 1 (by norm_num) Q h v

theorem alternating_inclusion (hs : 0 < s) (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (-1 : ℚ) 0)) = 0) :
    restoredAlternatingProductSpace (s+1) ≤ solutionSpace Q := by
  intro f hf
  obtain ⟨v,rfl⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp hf
  exact restored_equation hs (-1) (by norm_num) Q h v

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/CompanionBlocksEuler.lean

/-!
# From rational differential equations to restored Euler operators

After clearing denominators the coefficient recurrence evaluates its
polynomial at the output index. In the normal form used for factorial
restoration the Euler operator acts before shifting, so each polynomial
must be translated by its shift. For the alternating sign we first
transport the coefficient recurrence through the substitution z = -x².
Both constructions respect the order bound and work simultaneously on
all Taylor inputs, including the initial rows.
-/

namespace BinomialPowerSums.SeedEulerTransfer

open Polynomial Finset DifferentialBound SeedFactorialContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation
  SeedBesselProductContinuation Companions
open scoped RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d m : ℕ}

/-- Translate each polynomial so that the Euler action precedes the shift. -/
def translate (P : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) : ℚ[X] :=
  (P i).comp (X+C (i.val:ℚ))

theorem translate_ne (P : Fin (d+1) → ℚ[X]) (h : P 0 ≠ 0) :
    translate P ≠ 0 := by
  intro he
  apply h
  simpa [translate] using congrFun he 0

theorem translate_bound (P : Fin (d+1) → ℚ[X]) (h : ∀ i,(P i).natDegree ≤ m)
    (i : Fin (d+1)) : (translate P i).natDegree ≤ m :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_add_le ..)).trans
    (by simpa using h i))

def outputs (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i,if i.val ≤ n then (P i).eval (n:ℚ)*u (n-i.val) else 0

theorem translate_apply (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    applyOperator (translate P) (constantSeries u) = constantSeries (outputs P u) := by
  funext n
  rw [constantSeries_apply,outputs,map_sum]
  unfold applyOperator
  apply Finset.sum_congr rfl
  intro i _
  rw [shift]
  by_cases hi : i.val ≤ n
  · rw [if_pos hi,if_pos hi,eulerAction,constantSeries_apply,action_constant,
      coeff_zero_eq_eval_zero,translate,eval_comp,eval_add,eval_X,eval_C,zero_add,
      eval_comp,eval_add,eval_X,eval_C,Nat.cast_sub hi,sub_add_cancel]
  · rw [if_neg hi,if_neg hi,map_zero]

theorem translate_iff (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    EulerEquation P u ↔ applyOperator (translate P) (constantSeries u) = 0 := by
  rw [translate_apply,← map_zero constantSeries,constantSeries_injective.eq_iff]
  exact ⟨fun h => funext h,fun h n => congrFun h n⟩

/-- A fixed nonzero rational differential operator on ordinary Taylor
series has one nonzero Euler operator of no greater order. -/
theorem ordinary_of_ne (R : Fin (m+1) → RatFunc ℚ) (hR : ∃ i,R i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (constantSeries u) = 0) := by
  obtain ⟨d,P,hP,hdeg,h⟩ := eulerEquation_of_rational_operator R hR
  exact ⟨d,translate P,translate_ne P hP,translate_bound P hdeg,
    fun u => (h u).trans (translate_iff P u)⟩

/-- Coefficients of a Taylor series after substituting -x². -/
def signed (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n%2=0 then (-1:ℚ)^(n/2)*u (n/2) else 0

@[simp] theorem signed_even (u : ℕ → ℚ) (n : ℕ) :
    signed u (2*n) = (-1:ℚ)^n*u n := by
  rw [signed,if_pos (by omega),show 2*n/2=n by omega]

@[simp] theorem signed_odd (u : ℕ → ℚ) (n : ℕ) :
    signed u (2*n+1)=0 := by
  rw [signed,if_neg (by omega)]

def evenInput (u : ℕ → ℚ) : LogSeries ℚ := constantSeries (signed u)

theorem evenInput_even (u : ℕ → ℚ) (n : ℕ) :
    evenInput u (2*n) = C ((-1:ℚ)^n*u n) := by
  rw [evenInput,constantSeries_apply,signed_even]

theorem evenInput_odd (u : ℕ → ℚ) (n : ℕ) :
    evenInput u (2*n+1) = 0 := by
  rw [evenInput,constantSeries_apply,signed_odd,map_zero]

theorem evenInput_mem (u : ℕ → ℚ) : evenInput u ∈ evenXSpace :=
  evenInput_odd u

private theorem sign_sq (n : ℕ) : (-1:ℚ)^n*(-1:ℚ)^n=1 := by
  rw [← mul_pow]
  norm_num

theorem evenPullback_evenInput (u : ℕ → ℚ) : evenPullback (evenInput u)=constantSeries u := by
  funext n
  change (-1:ℚ)^n • evenInput u (2*n)=C (u n)
  rw [evenInput_even,smul_C,smul_eq_mul,← mul_assoc,sign_sq,one_mul]

theorem evenInput_eq {u : ℕ → ℚ} {f : LogSeries ℚ} (hf : f ∈ evenXSpace)
    (he : evenPullback f=constantSeries u) : evenInput u=f := by
  funext n
  rcases (show (∃ k,n=2*k) ∨ ∃ k,n=2*k+1 from by
    by_cases h : n%2=0
    · exact .inl ⟨n/2,by omega⟩
    · exact .inr ⟨n/2,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
  · have hk := congrFun he k
    change (-1:ℚ)^k • f (2*k)=C (u k) at hk
    rw [evenInput_even,← smul_eq_mul ((-1:ℚ)^k) (u k),← smul_C,← hk,smul_smul,sign_sq,one_smul]
  · exact (evenInput_odd u k).trans (hf k).symm

theorem evenInput_companion (r j : ℕ) :
    evenInput (alternatingCompanion r j) = restore r (primitive r (-1:ℚ) (2*j)) :=
  evenInput_eq (even_primitive_mem_evenXSpace r j) (evenPullback_even_primitive r j)

private def twice (i : Fin (d+1)) : Fin (2*d+1) :=
  ⟨2*i.val,by have := i.isLt; omega⟩

private theorem twice_injective (d : ℕ) : Function.Injective (@twice d) := by
  intro i j h
  have he : 2*i.val=2*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Only even shifts occur under the quadratic substitution. -/
def double (P : Fin (d+1) → ℚ[X]) (k : Fin (2*d+1)) : ℚ[X] :=
  if k.val%2=0 then C ((-1:ℚ)^(k.val/2))*
    (P ⟨k.val/2,by have := k.isLt; omega⟩).comp (C (1/2)*X) else 0

private theorem double_twice (P : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) :
    double P (twice i) = C ((-1:ℚ)^i.val)*(P i).comp (C (1/2)*X) := by
  unfold double
  have he : (twice i).val%2=0 := by dsimp [twice]; omega
  have hv : (twice i).val/2=i.val := by dsimp [twice]; omega
  rw [if_pos he]
  simp only [hv,Fin.eta]

private theorem double_ne (P : Fin (d+1) → ℚ[X]) (hP : P 0 ≠ 0) :
    double P 0 ≠ 0 := by
  intro h
  change double P (twice 0)=0 at h
  rw [double_twice,Fin.val_zero,pow_zero,map_one,one_mul] at h
  have hh := congrArg (fun f : ℚ[X] => f.comp (C 2*X)) h
  have hc : (C (1/2)*X : ℚ[X]).comp (C 2*X)=X := by
    rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
    norm_num
  apply hP
  simpa only [comp_assoc,hc,comp_X,zero_comp] using hh

private theorem double_bound (P : Fin (d+1) → ℚ[X]) (hP : ∀ i,(P i).natDegree ≤ m)
    (k : Fin (2*d+1)) : (double P k).natDegree ≤ m := by
  unfold double
  split
  · apply (natDegree_mul_le ..).trans
    rw [natDegree_C,zero_add]
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_mul_le ..)).trans
      (by simpa using hP ⟨k.val/2,by have := k.isLt; omega⟩))
  · simp

theorem double_outputs (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    outputs (double P) (signed u)=signed (outputs P u) := by
  funext n
  have he : outputs (double P) (signed u) n =
      ∑ i : Fin (d+1),if 2*i.val ≤ n then
        (C ((-1:ℚ)^i.val)*(P i).comp (C (1/2)*X)).eval (n:ℚ)*
          signed u (n-2*i.val) else 0 := by
    unfold outputs
    symm
    apply Fintype.sum_of_injective twice (twice_injective d)
    · intro k hk
      have ho : k.val%2 ≠ 0 := by
        intro h
        apply hk
        exact ⟨⟨k.val/2,by have := k.isLt; omega⟩, Fin.ext (by dsimp [twice]; omega)⟩
      simp [double,ho]
    · intro i
      simp only [double_twice]
      rfl
  rw [he]
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a,n=2*a := ⟨n/2,by omega⟩
    rw [signed_even,outputs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ a
    · rw [if_pos (by omega),if_pos hi,← Nat.mul_sub,signed_even,eval_mul,eval_C,
        eval_comp,eval_mul,eval_C,eval_X,Nat.cast_mul,Nat.cast_ofNat]
      have heval : (1/2:ℚ)*(2*a)=(a:ℚ) := by ring
      rw [heval]
      have hs : (-1:ℚ)^i.val*(-1:ℚ)^(a-i.val)=(-1:ℚ)^a := by
        rw [← pow_add,Nat.add_sub_of_le hi]
      calc
        _ = ((-1:ℚ)^i.val*(-1:ℚ)^(a-i.val))*((P i).eval (a:ℚ)*u (a-i.val)) := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (by omega),if_neg hi,mul_zero]
  · rw [show signed (outputs P u) n=0 from if_neg hn]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rw [signed,if_neg (by omega),mul_zero]
    · rfl

theorem double_iff (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    EulerEquation P u ↔ EulerEquation (double P) (signed u) := by
  change (∀ n, outputs P u n=0) ↔ ∀ n, outputs (double P) (signed u) n=0
  rw [double_outputs]
  constructor
  · intro h n
    simp [signed,h]
  · intro h n
    have hh := h (2*n)
    rw [signed_even] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))

/-- The signed Taylor input is transported by -x². Its Euler degree
is unchanged because the Euler variable is merely divided by two. -/
theorem alternating_of_ne (R : Fin (m+1) → RatFunc ℚ) (hR : ∃ i,R i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (evenInput u) = 0) := by
  obtain ⟨d,P,hP,hdeg,h⟩ := eulerEquation_of_rational_operator R hR
  exact ⟨2*d,translate (double P),translate_ne _ (double_ne P hP),
    translate_bound _ (double_bound P hdeg),
    fun u => (h u).trans ((double_iff P u).trans (translate_iff _ _))⟩

theorem ordinary (R : Fin (m+1) → RatFunc ℚ) (hR : R (Fin.last m) ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (constantSeries u) = 0) :=
  ordinary_of_ne R ⟨_,hR⟩

theorem alternating (R : Fin (m+1) → RatFunc ℚ) (hR : R (Fin.last m) ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (evenInput u) = 0) :=
  alternating_of_ne R ⟨_,hR⟩

end
end BinomialPowerSums.SeedEulerTransfer


-- SOURCE: BinomialPowerSums/SeedSharpOrders.lean

/-!
# Sharp scalar differential orders at all exponents

Every nontrivial rational equation yields a nonzero Euler operator whose
formal logarithmic kernel contains the corresponding restored product
space. The indicial bound and the previously proved tensor dimensions
give the matching lower bound, including after quadratic pullback.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open DifferentialBound DifferentialEquation
open scoped LaurentSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra


abbrev primary (r : ℕ) := PowerSeries.mk fun n => (ordinary r n : ℚ)
abbrev signedPrimary (r : ℕ) := PowerSeries.mk fun n => (alternating r n : ℚ)

theorem ordinary_input (r : ℕ) :
    constantSeries (fun n => (ordinary r n : ℚ)) =
      restore r (primitive r (1 : ℚ) 0) := by
  funext n
  change C (ordinary r n : ℚ) = _
  simpa only [Nat.mul_zero,ordinaryCompanion_zero] using (restore_ordinary_primitive r 0 n).symm

theorem alternating_input (r : ℕ) :
    SeedEulerTransfer.evenInput (fun n => (alternating r n : ℚ)) =
      restore r (primitive r (-1 : ℚ) 0) := by
  rw [← show alternatingCompanion r 0 = (fun n => (alternating r n : ℚ)) from
    funext (alternatingCompanion_zero r)]
  exact SeedEulerTransfer.evenInput_companion r 0

variable {s m : ℕ}

theorem ordinary_transfer (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary (s+1))) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ m) ∧
      restoredProductSpace (s+1) ≤ solutionSpace Q ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        constantSeries u ∈ solutionSpace Q := by
  obtain ⟨d,Q,hQ,hdeg,ht⟩ := SeedEulerTransfer.ordinary_of_ne R hne
  refine ⟨d,Q,hQ,hdeg,ordinary_inclusion hs Q ?_,ht⟩
  rw [← ordinary_input]
  exact (ht _).mp hann

theorem alternating_transfer (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary (s+1))) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ m) ∧
      restoredAlternatingProductSpace (s+1) ≤ solutionSpace Q ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        SeedEulerTransfer.evenInput u ∈ solutionSpace Q := by
  obtain ⟨d,Q,hQ,hdeg,ht⟩ := SeedEulerTransfer.alternating_of_ne R hne
  refine ⟨d,Q,hQ,hdeg,alternating_inclusion hs Q ?_,ht⟩
  rw [← alternating_input]
  exact (ht _).mp hann

/-- Exact ordinary differential order over the rational function field. -/
theorem ordinary_least (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasRationalOrderAtMost m (primary r)} ((r+1)^2/8) := by
  refine ⟨ordinary_order_upper r hr,?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rintro m ⟨R,hne,hann⟩
  obtain ⟨d,Q,hQ,hdeg,hsub,_⟩ := ordinary_transfer (s := s) (by omega) R hne hann
  obtain ⟨hfd,hb⟩ := dimension_bound hQ hdeg
  exact (restoredProductSpace_finrank s).symm.le.trans ((Submodule.finrank_mono hsub).trans hb)

/-- Exact normalized alternating differential order over the rational function field. -/
theorem alternating_least (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasRationalOrderAtMost m (signedPrimary r)} (r^2/4) := by
  refine ⟨alternating_order_upper r hr,?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rintro m ⟨R,hne,hann⟩
  obtain ⟨d,Q,hQ,hdeg,hsub,_⟩ := alternating_transfer (s := s) (by omega) R hne hann
  obtain ⟨hfd,hb⟩ := dimension_bound hQ hdeg
  exact (restoredAlternatingProductSpace_finrank s).symm.le.trans
    ((Submodule.finrank_mono hsub).trans hb)

theorem ordinary_least_complex (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasComplexOrderAtMost m (primary r)} ((r+1)^2/8) :=
  (least_complex_order_iff _ _).mpr (ordinary_least r hr)

theorem alternating_least_complex (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasComplexOrderAtMost m (signedPrimary r)} (r^2/4) :=
  (least_complex_order_iff _ _).mpr (alternating_least r hr)

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/GeometricObstructionIndicialSeeds.lean

/-! # The longest logarithmic chain of every seed equation

At exponent r ≥ 2, every Euler equation of either seed admits an
explicit restored logarithmic solution of degree r−2 whose leading
logarithmic coefficient is a nonzero multiple of the seed. For the
alternating family the logarithmic solution is first produced after
quadratic pullback. Returning to the original indicial variable shows
that X^(r−1) divides the initial symbol in both cases.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial TensorChains SeedFactorialContinuation SeedBesselTensorContinuation
  SeedBesselProductContinuation SeedBesselBasisContinuation
  SeedOrdinaryProductRankContinuation SeedIndicialBound DifferentialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {s d : ℕ} {ε : ℚ} {Q : Fin (d+1) → ℚ[X]}

/-- The top of the longest tensor chain survives restoration, and
its last nonzero logarithmic derivative is the distinguished seed. -/
theorem longest_solution (hs : 0 < s) (hε : ε*ε = 1)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0) :
    ∃ (f : LogSeries ℚ) (c : ℚ), c ≠ 0 ∧ applyOperator Q f = 0 ∧
      logDerivative^[s-1] f = c • restore (s+1) (primitive (s+1) ε 0) ∧
      logDerivative^[s] f = 0 := by
  let j : Fin (s+1) := 0
  let v := chain ℚ j (2*s)
  let u := productMap (s+1) ε v
  let f := restore (s+1) (logDerivative^[s+1] u)
  have hj : 2*s < len j := by simp only [len,j,Fin.val_zero]; omega
  obtain ⟨c,hc,hv⟩ := lower_chain_top ℚ j (2*s) hj
  refine ⟨f,c,hc,restored_equation hs ε hε Q h v,?_⟩
  have hm : Function.Commute (restore (K := ℚ) (s+1)) logDerivative :=
    restore_logDerivative _
  have hf (k : ℕ) : logDerivative^[k] f =
      restore (s+1) (productMap (s+1) ε ((lower ℚ (s+1) ^ (k+(s+1))) v)) := by
    unfold f
    rw [← hm.iterate_right,← Function.iterate_add_apply]
    exact congrArg (restore (s+1)) (productMap_iterate _ _ _ _)
  constructor
  · rw [hf,show s-1+(s+1)=2*s by omega,show (lower ℚ (s+1) ^ (2*s)) v = _ from hv,
      map_smul,productMap_bottom]
    exact (restoreLinear (s+1)).map_smul c (primitive (s+1) ε 0)
  · rw [hf,show (lower ℚ (s+1) ^ (s+(s+1))) v = 0 from
      lower_chain_zero ℚ j (2*s) _ hj (by omega),map_zero]
    exact (restoreLinear (s+1)).map_zero

/-- At zero the last logarithmic derivative is already visible on the
constant Taylor coefficient, so the root is forced at exponent zero. -/
theorem indicial_divisibility (hs : 0 < s) (hε : ε*ε = 1)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0) :
    X^s ∣ Q 0 := by
  by_cases h0 : Q 0 = 0
  · rw [h0]
    exact dvd_zero _
  obtain ⟨f,c,hc,hf,hc0,_⟩ := longest_solution hs hε h
  have htop : derivative^[s-1] (f 0) ≠ 0 := by
    have hconst : restore (s+1) (primitive (s+1) ε 0) 0 = 1 := by
      rw [primitive_zero]
      simp [restore,convolution,factorialPolynomial,falling,action]
    rw [← iterate_logDerivative_apply,hc0,Pi.smul_apply,hconst]
    exact smul_ne_zero hc one_ne_zero
  have hact := first_row (Q := Q) (k := 0) (by simp) hf 0 (by simp)
  rw [Nat.cast_zero] at hact
  have hz := (indicial_kernel h0 0 _).mp hact
  have hle : s ≤ rootMultiplicity 0 (Q 0) := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
      (show rootMultiplicity 0 (Q 0) ≤ s-1 by omega)
    apply htop
    rw [hk,add_comm,Function.iterate_add_apply,hz]
    exact iterate_derivative_zero
  have hd := (pow_dvd_pow X hle).trans (show X ^ rootMultiplicity 0 (Q 0) ∣ Q 0 by
    simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd (Q 0) 0)
  exact hd

/-- Every ordinary recurrence valid on all coefficients forces
multiplicity at least r−1 at the zero indicial root. -/
theorem ordinary_indicial {r : ℕ} (hr : 2 ≤ r)
    (he : EulerEquation Q (fun n => (ordinary r n : ℚ))) :
    X^(r-1) ∣ Q 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := (SeedEulerTransfer.translate_iff Q _).mp he
  rw [ordinary_input] at h
  simpa [SeedEulerTransfer.translate] using indicial_divisibility (by omega : 0 < s)
    (show (1 : ℚ)*1=1 by norm_num) h

/-- The same forced multiplicity for the original alternating
recurrence, before the quadratic change of variable. -/
theorem alternating_indicial {r : ℕ} (hr : 2 ≤ r)
    (he : EulerEquation Q (fun n => (alternating r n : ℚ))) :
    X^(r-1) ∣ Q 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := (SeedEulerTransfer.translate_iff (SeedEulerTransfer.double Q) _).mp
    ((SeedEulerTransfer.double_iff Q _).mp he)
  change applyOperator _ (SeedEulerTransfer.evenInput _) = 0 at h
  rw [alternating_input] at h
  have hd : X^s ∣ (Q 0).comp (C (1/2)*X) := by
    simpa [SeedEulerTransfer.translate,SeedEulerTransfer.double] using
      indicial_divisibility (by omega : 0 < s) (show (-1 : ℚ)*(-1)=1 by norm_num) h
  obtain ⟨p,hp⟩ := hd
  have hc := congrArg (fun q : ℚ[X] => q.comp (C 2*X)) hp
  have hx : (C (1/2)*X : ℚ[X]).comp (C 2*X) = X := by
    rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
    norm_num
  simp only [comp_assoc,hx,comp_X,mul_comp,pow_comp,X_comp,mul_pow] at hc
  rw [Nat.succ_sub_one,hc]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/GeometricObstructionDescent.lean

/-! # Descent of the alternating logarithmic solution

The projection to even powers commutes with an operator pulled back
under z = −x², provided each surviving logarithm is divided by two.
-/

namespace BinomialPowerSums.GeometricObstruction

open Polynomial SeedFactorialContinuation SeedEulerTransfer SeedSharp
open SeedRestoredTaylorContinuation
noncomputable section

variable {d : ℕ}

private def half : ℚ[X] := C (1/2) * X

private theorem half_action (q p : ℚ[X]) :
    action q (p.comp half) = (action (q.comp half) p).comp half := by
  induction q using Polynomial.induction_on with
  | C a => simp [smul_comp]
  | add a b ha hb => simp only [action_add,ha,hb,add_comp]
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc,mul_comm (C a) X,mul_assoc,action_mul,action_X,
      ih,derivative_comp,mul_comp X,X_comp,action_mul]
    have hd : derivative half = C (1/2) := by simp [half]
    have hh (p : ℚ[X]) : action half p = C (1/2) * derivative p := by
      rw [half,action_mul,action_C,action_X,smul_eq_C_mul]
    simp only [hd,hh,C_mul_comp]

private def descend (f : LogSeries ℚ) : LogSeries ℚ :=
  fun n => (-1:ℚ)^n • (f (2*n)).comp half

private theorem projection_derivative (f : LogSeries ℚ) (k n : ℕ) :
    derivative^[k] (descend f n) = ((-1:ℚ)^n * (1/2)^k) •
      (derivative^[k] (f (2*n))).comp half := by
  induction k with
  | zero => simp [descend]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_smul,derivative_comp,
      show derivative half = C (1/2) by simp [half],← smul_eq_C_mul,smul_smul,
      Function.iterate_succ_apply',pow_succ,mul_assoc]

private def evenIndex (i : Fin (d+1)) : Fin (2*d+1) := ⟨2*i.val,by omega⟩

private theorem double_even (Q : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) :
    double Q (evenIndex i) = C ((-1:ℚ)^i.val) * (Q i).comp half := by
  unfold double
  rw [if_pos (by simp [evenIndex])]
  simp [evenIndex,half]

private theorem descend_apply (Q : Fin (d+1) → ℚ[X]) (f : LogSeries ℚ) :
    applyOperator Q (descend f) = descend (applyOperator (double Q) f) := by
  funext n
  unfold descend applyOperator
  rw [Polynomial.sum_comp,Finset.smul_sum]
  apply Fintype.sum_of_injective evenIndex
  · intro i j h
    have hh := congrArg Fin.val h
    dsimp [evenIndex] at hh
    exact Fin.ext (by omega)
  · intro k hk
    have ho : k.val%2 ≠ 0 := by
      intro he
      exact hk ⟨⟨k.val/2,by omega⟩,Fin.ext (by dsimp [evenIndex]; omega)⟩
    simp [SeedFactorialContinuation.shift,double,ho,eulerAction,action]
  · intro i
    have hi : (evenIndex i).val = 2*i.val := rfl
    by_cases hn : i.val ≤ n
    · rw [SeedFactorialContinuation.shift,SeedFactorialContinuation.shift,
        if_pos hn,hi,if_pos (by omega : 2*i.val ≤ 2*n),← Nat.mul_sub,double_even]
      have hh : half.comp (X + C (((2*(n-i.val)) : ℕ):ℚ)) =
          (X+C ((n-i.val:ℕ):ℚ)).comp half := by
        simp only [half,mul_comp,C_comp,X_comp,add_comp,Nat.cast_mul,Nat.cast_ofNat,
          map_mul,map_ofNat]
        have hu : C (1/2:ℚ) * (2 : ℚ[X]) = 1 := by
          rw [← map_ofNat (C : ℚ →+* ℚ[X]),← map_mul]
          norm_num
        linear_combination C (((n-i.val : ℕ):ℚ)) * hu
      have hsign : (-1:ℚ)^n = (-1:ℚ)^i.val * (-1:ℚ)^(n-i.val) := by
        rw [← pow_add,Nat.add_sub_of_le hn]
      simp only [eulerAction,map_smul,half_action,mul_comp,C_comp,comp_assoc,hh,action_mul,
        action_C,smul_comp,smul_smul]
      rw [hsign,mul_right_comm,← mul_pow]
      norm_num
    · simp [SeedFactorialContinuation.shift,hi,hn,show ¬ 2*i.val ≤ 2*n by omega]

private theorem double_input {Q : Fin (d+1) → ℚ[X]} {u : ℕ → ℚ}
    (h : applyOperator Q (constantSeries u) = 0) :
    applyOperator (double Q) (evenInput u) = 0 := by
  let P := fun i : Fin (d+1) => (Q i).comp (X-C (i.val:ℚ))
  have h1 : translate P = Q := by
    funext i
    simp [translate,P,comp_assoc]
  have h2 : translate (double P) = double Q := by
    funext k
    by_cases hk : k.val%2 = 0
    · obtain ⟨i,hi⟩ : ∃ i : Fin (d+1), evenIndex i = k :=
        ⟨⟨k.val/2,by omega⟩,Fin.ext (by dsimp [evenIndex]; omega)⟩
      subst k
      have he : (X-C (i.val:ℚ)).comp (half.comp (X+C ((evenIndex i).val:ℚ))) = half := by
        rw [sub_comp,X_comp,C_comp,half,mul_comp,C_comp,X_comp,mul_add,← map_mul,
          show (1/2:ℚ)*((evenIndex i).val:ℚ) = i.val by
            dsimp [evenIndex]; rw [Nat.cast_mul,Nat.cast_ofNat]; ring,
          add_sub_cancel_right]
      simp only [translate,double_even,P,mul_comp,C_comp,comp_assoc,he]
    · simp [translate,double,hk]
  rw [← h1] at h
  rw [← h2]
  exact (translate_iff _ _).mp ((double_iff _ _).mp ((translate_iff _ _).mpr h))

/-- The logarithmic solution descends to the alternating variable,
retaining its degree and a nonzero highest coefficient already at zero. -/
theorem alternating_long_solution {s : ℕ} (hs : 0 < s) {Q : Fin (d+1) → ℚ[X]}
    (h : applyOperator Q (constantSeries (fun n => (alternating (s+1) n : ℚ))) = 0) :
    ∃ f, applyOperator Q f = 0 ∧ derivative^[s-1] (f 0) ≠ 0 ∧
      ∀ n, derivative^[s] (f n) = 0 := by
  have h0 := double_input h
  rw [alternating_input] at h0
  obtain ⟨f,c,hc,hf,hc0,hf0⟩ := longest_solution hs (by norm_num) h0
  refine ⟨descend f,?_,?_,fun n => ?_⟩
  · rw [descend_apply,hf]
    funext n
    simp [descend]
  · have he : evenInput (fun n => (alternating (s+1) n : ℚ)) (2*0) = 1 := by
      rw [evenInput_even]
      simp [alternating]
    rw [projection_derivative,← iterate_logDerivative_apply,hc0,← alternating_input,
      Pi.smul_apply,he,smul_comp,one_comp]
    exact smul_ne_zero (by simp) (smul_ne_zero hc one_ne_zero)
  · rw [projection_derivative,← iterate_logDerivative_apply,hf0,Pi.zero_apply,zero_comp,smul_zero]

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionLattice.lean

/-! # A finite logarithmic lattice criterion

For a spanning family over ℚ(z) one only needs to check stability under
the Euler derivative and the indicial relation modulo z on its individual
generators. The coefficient ring is the ring of rational functions regular
at the origin, defined by the Laurent expansion.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)

/-- Rational functions regular at the origin. -/
def Regular (a : QK) : Prop := ∃ p : ℂ⟦X⟧, baseMap a = emb p

theorem regular_iff (a : QK) : Regular a ↔ 0 ≤ (baseMap a).order := by
  constructor
  · rintro ⟨p,hp⟩
    rw [hp]
    by_contra! h
    have hz : (emb p).coeff (emb p).order = 0 := by
      change (p : L).coeff (emb p).order = 0
      rw [PowerSeries.coeff_coe,if_pos h]
    rw [HahnSeries.coeff_order_eq_zero.mp hz,HahnSeries.order_zero] at h
    exact lt_irrefl _ h
  · intro h
    exact ⟨_,(LaurentSeries.X_order_mul_powerSeriesPart
      (f := baseMap a) (Int.toNat_of_nonneg h)).symm⟩

theorem Regular.deriv {a : QK} (h : Regular a) : Regular a′ := by
  obtain ⟨p,hp⟩ := h
  exact ⟨PowerSeries.derivative ℂ p,by rw [← baseMap_derivative,hp,deriv_emb]⟩

theorem Regular.add {a b : QK} (ha : Regular a) (hb : Regular b) : Regular (a+b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p+q,by rw [map_add,hp,hq,map_add]⟩

theorem Regular.neg {a : QK} (ha : Regular a) : Regular (-a) := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨-p,by rw [map_neg,hp,map_neg]⟩

theorem Regular.mul {a b : QK} (ha : Regular a) (hb : Regular b) : Regular (a*b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p*q,by rw [map_mul,hp,hq,map_mul]⟩

theorem regular_rat (a : ℚ) : Regular (a : QK) :=
  ⟨PowerSeries.C (a : ℂ),by
    change baseMap (a : QK) = ((PowerSeries.C (a : ℂ) : ℂ⟦X⟧) : L)
    rw [PowerSeries.coe_C,← LaurentSeries.algebraMap_apply,map_ratCast,map_ratCast]⟩

private theorem base_z : baseMap z = x := by
  rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
  rfl

theorem regular_z : Regular z := ⟨PowerSeries.X,base_z⟩

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module QK V]

/-- Span of the chosen generators over the ring regular at the origin. -/
def lattice (e : ι → V) : AddSubgroup V where
  carrier := {v | ∃ a : ι → QK, (∀ i, Regular (a i)) ∧ ∑ i, a i • e i = v}
  zero_mem' := ⟨fun _ => 0,fun _ => ⟨0,by simp⟩,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨fun i => a i+b i,fun i => (ha i).add (hb i),by simp [add_smul,Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨fun i => -a i,fun i => (ha i).neg,by simp [Finset.sum_neg_distrib]⟩

variable {e : ι → V}

theorem generator_mem (e : ι → V) (i : ι) : e i ∈ lattice e := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,?_,by simp [ite_smul]⟩
  intro j
  change Regular (if j = i then 1 else 0)
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem lattice_smul {v : V} (hv : v ∈ lattice e) {r : QK} (hr : Regular r) :
    r • v ∈ lattice e := by
  obtain ⟨a,ha,rfl⟩ := hv
  exact ⟨fun i => r*a i,fun i => hr.mul (ha i),by simp [Finset.smul_sum,smul_smul]⟩

private theorem polynomial_lower (p : L[X]) :
    ∃ m : ℤ, ∀ i, m ≤ (p.coeff i).order := by
  obtain ⟨m,hm⟩ := (p.support.finite_toSet.image fun i => (p.coeff i).order).bddBelow
  refine ⟨min 0 m,fun i => ?_⟩
  by_cases h : i ∈ p.support
  · exact (min_le_right _ _).trans (hm ⟨i,h,rfl⟩)
  · rw [Polynomial.mem_support_iff,not_ne_iff] at h
    rw [h,HahnSeries.order_zero]
    exact min_le_left _ _

/-- Finite generation gives a uniform Laurent lower bound even for
polynomial-valued linear functionals of arbitrary logarithmic degree. -/
theorem lattice_bounded (e : ι → V) : Bounded (lattice e : Set V) := by
  intro f
  choose m hm using fun i => polynomial_lower (f (e i))
  obtain ⟨r,hr⟩ := (Set.finite_range m).bddBelow
  refine ⟨r,?_⟩
  rintro _ ⟨a,ha,rfl⟩ n hn j
  rw [map_sum,Polynomial.finsetSum_coeff,HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,Polynomial.coeff_smul,Algebra.smul_def]
  change (baseMap (a i) * (f (e i)).coeff j).coeff n = 0
  by_cases h0 : baseMap (a i) = 0
  · rw [h0,zero_mul,HahnSeries.coeff_zero]
  by_cases h1 : (f (e i)).coeff j = 0
  · rw [h1,mul_zero,HahnSeries.coeff_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul h0 h1]
  exact hn.trans_le ((hr ⟨i,rfl⟩).trans ((hm i j).trans
    (le_add_of_nonneg_left ((regular_iff _).mp (ha i)))))

/-- A finite frame spanning over the field clears every pole by a common
power of z for the coordinates of a given vector. -/
theorem lattice_absorbs (he : ∀ v : V, ∃ a : ι → QK, ∑ i, a i • e i = v)
    (v : V) : ∃ k : ℕ, z^k • v ∈ lattice e := by
  obtain ⟨a,rfl⟩ := he v
  obtain ⟨m,hm⟩ := (Set.finite_range fun i => (baseMap (a i)).order).bddBelow
  let k := (-m).toNat
  refine ⟨k,fun i => z^k * a i,?_,by simp [Finset.smul_sum,smul_smul]⟩
  intro i
  rw [regular_iff,map_mul,map_pow,base_z]
  by_cases h : baseMap (a i) = 0
  · rw [h,mul_zero,HahnSeries.order_zero]
  rw [HahnSeries.order_mul (pow_ne_zero _ x_ne) h]
  have hp : (x^k).order = k := by
    rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X,
      HahnSeries.single_pow,one_pow,HahnSeries.order_single one_ne_zero]
    simp
  have hi : m ≤ (baseMap (a i)).order := hm ⟨i,rfl⟩
  rw [hp]
  unfold k
  omega

variable {D : Connection QK V}

private def shiftAdd (D : Connection QK V) (a : ℚ) : V →+ V where
  toFun := shift D a
  map_zero' := by simp [shift]
  map_add' := by
    intro u v
    simp only [shift,map_add,smul_add]
    abel

private theorem shift_smul (a : ℚ) (c : QK) (v : V) :
    shift D a (c • v) = c • shift D a v + z • (c′ • v) := by
  simp only [shift,D.leibniz,smul_add,smul_sub,smul_smul]
  rw [mul_comm z c,mul_comm (a : QK) c]
  abel

private theorem shift_sum (D : Connection QK V) (a : ℚ) (u : ι → V) :
    shift D a (∑ i,u i) = ∑ i, shift D a (u i) :=
  map_sum (shiftAdd D a) u _

private theorem factors_sum (D : Connection QK V) (s : List ℚ) (u : ι → V) :
    factors D s (∑ i,u i) = ∑ i, factors D s (u i) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [factors,ih,shift_sum]

theorem shift_lattice (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (a : ℚ) {v : V} (hv : v ∈ lattice e) : shift D a v ∈ lattice e := by
  obtain ⟨c,hc,rfl⟩ := hv
  rw [shift_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [shift_smul]
  exact (lattice e).add_mem
    (lattice_smul ((lattice e).sub_mem (hθ i)
      (lattice_smul (generator_mem e i) (regular_rat a))) (hc i))
    (lattice_smul (lattice_smul (generator_mem e i) (hc i).deriv) regular_z)

private theorem factors_lattice (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (s : List ℚ) {v : V} (hv : v ∈ lattice e) : factors D s v ∈ lattice e := by
  induction s with
  | nil => exact hv
  | cons a s ih => exact shift_lattice hθ a ih

/-- The indicial polynomial is linear modulo the maximal ideal.
The error is exhibited as z times an actual lattice vector. -/
theorem factors_regular_smul (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (s : List ℚ) {v : V} (hv : v ∈ lattice e) {c : QK} (hc : Regular c) :
    ∃ w ∈ lattice e, factors D s (c • v) = c • factors D s v + z • w := by
  induction s with
  | nil => exact ⟨0,(lattice e).zero_mem,by simp [factors]⟩
  | cons a s ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨c′ • factors D s v + (shift D a w + (z)′ • w),
      (lattice e).add_mem (lattice_smul (factors_lattice hθ s hv) hc.deriv)
        ((lattice e).add_mem (shift_lattice hθ a hw) (lattice_smul hw regular_z.deriv)),?_⟩
    have hadd (u v : V) : shift D a (u+v) = shift D a u + shift D a v :=
      map_add (shiftAdd D a) u v
    simp only [factors,he,hadd,shift_smul,smul_add]
    abel

/-- It suffices to verify the residue polynomial on a finite spanning
family. No conditions on arbitrary solution functionals remain. -/
theorem residueBound_of_generators {b : ℕ}
    (he : ∀ v : V, ∃ c : ι → QK, ∑ i, c i • e i = v)
    (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (s : List ℚ) (hs : ∀ a ∈ s, ∀ n : ℤ, (n : ℚ) ≠ a)
    (hres : ∀ i, ∃ w ∈ lattice e,
      factors D (List.replicate b 0 ++ s) (e i) = z • w) : ResidueBound D b := by
  refine ⟨lattice e,s,lattice_bounded e,lattice_absorbs he,hs,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  let t := List.replicate b 0 ++ s
  have hterm (i : ι) : ∃ w ∈ lattice e, factors D t (c i • e i) = z • w := by
    obtain ⟨u,hu,heq⟩ := factors_regular_smul hθ t (generator_mem e i) (hc i)
    obtain ⟨w,hw,hwe⟩ := hres i
    refine ⟨c i • w + u,(lattice e).add_mem (lattice_smul hw (hc i)) hu,?_⟩
    rw [heq,show factors D t (e i) = z • w from hwe,smul_add,smul_comm (c i) z]
  choose w hw heq using hterm
  refine ⟨∑ i,w i,(lattice e).sum_mem (fun i _ => hw i),?_⟩
  rw [factors_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => heq i)

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionEuler.lean

/-! # Logarithmic lattices from cyclic Euler equations

If a cyclic generator v has θᵈv in z times the lattice on the first d
Euler derivatives, this lattice has nilpotent residue of index at most d.
This reduces upper bounds on the minimal operator module to a single
relation on its identity class.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods FrobeniusVariations
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "Op" => ℕ →₀ QK

variable {V : Type} [AddCommGroup V] [Module QK V]

/-- Euler operator of a connection over the rational function field. -/
def euler (D : Connection QK V) (v : V) : V := z • D.deriv v

/-- The first d Euler derivatives, starting with the generator itself. -/
def frame (D : Connection QK V) (v : V) (d : ℕ) (i : Fin d) : V :=
  (euler D)^[i.val] v

private theorem factors_zero (D : Connection QK V) (v : V) (k : ℕ) :
    factors D (List.replicate k 0) v = (euler D)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [factors,shift,ih,Rat.cast_zero,zero_smul,sub_zero,
      Function.iterate_succ_apply',euler]

variable {D : Connection QK V} {v : V} {d : ℕ}

private theorem span_frame (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (hθ : ∀ i, euler D (frame D v d i) ∈ lattice (frame D v d)) :
    ∀ w : V, ∃ c : Fin d → QK, ∑ i, c i • frame D v d i = w := by
  let S := Submodule.span QK (Set.range (frame D v d))
  have hS : D.Stable S := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨a,_,ha⟩ := hθ i
      have hmem : euler D (frame D v d i) ∈ S :=
        (Submodule.mem_span_range_iff_exists_fun QK).mpr ⟨a,ha⟩
      simpa only [euler,smul_smul,inv_mul_cancel₀ (show z ≠ 0 from RatFunc.X_ne_zero),one_smul] using
        S.smul_mem z⁻¹ hmem
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul a x hx ih =>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ ih)
  have hle : D.cyclic v ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact Submodule.subset_span (show v ∈ Set.range (frame D v d) from ⟨⟨0,hd⟩,rfl⟩)
    | succ n ih =>
      change (D.deriv^[n+1]) v ∈ S
      rw [Function.iterate_succ_apply']
      exact hS _ ih
  rw [hc] at hle
  exact fun w => (Submodule.mem_span_range_iff_exists_fun QK).mp (hle (Submodule.mem_top : w ∈ ⊤))

/-- A cyclic Euler equation with indicial polynomial Tᵈ provides an
actual residue bound on the module over the original field. -/
theorem residueBound_of_cyclic (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (hrel : ∃ w ∈ lattice (frame D v d), (euler D)^[d] v = z • w) :
    ResidueBound D d := by
  let M := lattice (frame D v d)
  have hθ (i : Fin d) : euler D (frame D v d i) ∈ M := by
    rw [frame,← Function.iterate_succ_apply' (euler D)]
    rcases Nat.eq_or_lt_of_le i.isLt with hi | hi
    · obtain ⟨w,hw,he⟩ := hrel
      rw [hi,he]
      exact lattice_smul hw regular_z
    · exact generator_mem (frame D v d) ⟨i.val+1,hi⟩
  apply residueBound_of_generators (span_frame hd hc hθ) hθ [] (by simp)
  intro i
  rw [List.append_nil,factors_zero,frame,← Function.iterate_add_apply,
    add_comm,Function.iterate_add_apply]
  suffices ∀ j : ℕ, ∃ w ∈ M, (euler D)^[j] ((euler D)^[d] v) = z • w from this i.val
  intro j
  induction j with
  | zero => exact hrel
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hθw : euler D w ∈ M := by
      have h := shift_lattice hθ 0 hw
      simpa only [euler,M,shift,Rat.cast_zero,zero_smul,sub_zero] using h
    refine ⟨w + euler D w,M.add_mem hw hθw,?_⟩
    rw [Function.iterate_succ_apply',he,euler,D.leibniz,
      show Differential.deriv z = 1 from rationalParameter_X,one_smul]
    rfl

/-- Identity class in the cyclic scalar module. -/
def generator (P : Op) : ScalarModule P :=
  Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))

theorem generator_deriv (P : Op) (n : ℕ) :
    ((scalarOperatorConnection P).deriv^[n]) (generator P) =
      Submodule.Quotient.mk (Finsupp.single n (1 : QK)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,scalar_derivative_monomial]

theorem generator_cyclic (P : Op) : (scalarOperatorConnection P).cyclic (generator P) = ⊤ := by
  apply top_unique
  intro u hu
  clear hu
  let S := (differentialRightProduct P).range
  obtain ⟨R,rfl⟩ := S.mkQ_surjective u
  let T := (scalarOperatorConnection P).cyclic (generator P)
  induction R using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact T.zero_mem
  | add u v hu hv => rw [map_add]; exact T.add_mem hu hv
  | single i a =>
    rw [show Finsupp.single i a = a • Finsupp.single i (1 : QK) by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
    apply T.smul_mem
    apply Submodule.subset_span
    exact ⟨i,generator_deriv P i⟩

/-- The ordinary-derivative equation satisfied by the identity class. -/
theorem generator_equation {d : ℕ} (P : Fin d → QK) :
    ∑ i, P i • ((scalarOperatorConnection (differentialCoefficients P)).deriv^[i.val])
      (generator (differentialCoefficients P)) = 0 := by
  let R := differentialCoefficients P
  let S := (differentialRightProduct R).range
  have h : S.mkQ R = 0 := by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact ⟨Finsupp.single 0 1,by simp [differentialRightProduct]⟩
  rw [← h]
  change _ = S.mkQ (∑ i, Finsupp.single i.val (P i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [generator_deriv,show Finsupp.single i.val (P i) = P i • Finsupp.single i.val (1 : QK) by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
  rfl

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

local notation "realization" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

private theorem realization_C (a : L) : realization (C a) = coefficient a :=
  RatFunc.algebraMap_C _

private theorem realization_X : realization X = logarithm := RatFunc.algebraMap_X

theorem realization_scalar (a : QK) :
    realization (algebraMap QK L[X] a) = algebraMap QK LogField a := by
  rw [Polynomial.algebraMap_apply,realization_C]
  rfl

theorem realization_derivative (p : L[X]) :
    realization (Differential.implicitDeriv (C x⁻¹) p) = logDerivative (realization p) :=
  (FormalLog.derivative_polynomial L x⁻¹ p).symm

/-- The coefficientwise logarithmic derivative defines a connection before
passing to the field of rational functions in the logarithm. -/
def polynomialConnection : Connection QK L[X] where
  deriv := (Differential.implicitDeriv (C x⁻¹)).toAddMonoidHom
  leibniz a p := by
    change Differential.implicitDeriv (C x⁻¹) (a • p) =
      a′ • p + a • Differential.implicitDeriv (C x⁻¹) p
    have ha : (algebraMap QK L a)′ = algebraMap QK L a′ := baseMap_derivative a
    rw [Algebra.smul_def,Algebra.smul_def a′,Algebra.smul_def a,
      Polynomial.algebraMap_apply,Polynomial.algebraMap_apply,Derivation.leibniz,
      Differential.implicitDeriv_C,ha,smul_eq_mul,smul_eq_mul]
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
  refine ⟨(differentialRightProduct M).range.liftQ (M₂ := Polynomial L) (τ₁₂ := RingHom.id QK) g hk,?_,?_⟩
  · intro y
    obtain ⟨R,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hg R
  · rw [Submodule.liftQ_apply]
    simp [g,classJetMap]

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V} {b : ℕ}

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
  have hz := (h.subquotient hsub).coeff_eq_zero hf
    (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) 2 (by omega)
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
  have hz := (h.subquotient hsub).coeff_eq_zero hf
    (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) 3 (by omega)
  rw [hev] at hz
  have hp : p.coeff 3 = u 3 := by simp [p,Polynomial.coeff_X_pow]
  rw [hp] at hz
  apply FifthFrobenius.leading_ne_zero
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  apply emb_injective
  rw [map_zero,map_zero]
  exact hz

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/SeedPropagationFactors.lean

/-!
# Composition and detection of proper right factors

Distribute two polynomial Euler operators, translating each left symbol
by the shift contributed by the right symbol. On a full space of formal
logarithmic solutions, a left factor of smaller order cannot annihilate
the image of an injective right factor.
-/

namespace BinomialPowerSums.SeedPropagation

open SeedIndicialBound SeedFactorialContinuation Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {d e : ℕ}

/-- The linear action of a polynomial Euler operator. -/
def evaluate (P : Fin (d+1) → K[X]) : Module.End K (LogSeries K) where
  toFun := applyOperator P
  map_add' f g := by
    funext n
    simp only [applyOperator, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [shift, hi, eulerAction]
  map_smul' a f := by
    funext n
    simp only [applyOperator, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [shift, hi, eulerAction]

theorem euler_shift (q p : K[X]) (i j : ℕ) (f : LogSeries K) :
    shift i (eulerAction q (shift j (eulerAction p f))) =
      shift (i+j) (eulerAction (q.comp (X+C (j : K)) * p) f) := by
  funext n
  by_cases hn : i+j ≤ n
  · have hc : ((n-i-j : ℕ) : K) + (j : K) = ((n-i : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : j ≤ n-i), sub_add_cancel]
    simp only [shift, if_pos (by omega : i ≤ n), if_pos (by omega : j ≤ n-i),
      if_pos hn, eulerAction, ← Nat.sub_sub, mul_comp, comp_assoc,
      add_comp, X_comp, C_comp, add_assoc, ← map_add, hc, action_mul]
  · by_cases hi : i ≤ n
    · simp [shift, hi, hn, show ¬ j ≤ n-i by omega, eulerAction]
    · simp [shift, hi, hn]

theorem shift_sum {J : Type*} [Fintype J] (i : ℕ) (f : J → LogSeries K) :
    shift i (∑ j, f j) = ∑ j, shift i (f j) := by
  funext n
  by_cases hi : i ≤ n <;> simp [shift, hi, Finset.sum_apply]

theorem row_sum {J : Type*} [Fintype J] (p : J → K[X]) (f : LogSeries K) :
    eulerAction (∑ j, p j) f = ∑ j, eulerAction (p j) f := by
  funext n
  simp only [eulerAction, Polynomial.sum_comp, action, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]

/-- Coefficients in the normal form of `Q ∘ P`. -/
def compose (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]) (k : Fin (e+d+1)) : K[X] :=
  ∑ i, ∑ j, if i.val+j.val = k.val then (Q i).comp (X+C (j.val : K)) * P j else 0

theorem as_sum (P : Fin (d+1) → K[X]) (f : LogSeries K) :
    applyOperator P f = ∑ j, shift j.val (eulerAction (P j) f) := by
  funext n
  simp only [applyOperator, Finset.sum_apply]

theorem composition (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]) (f : LogSeries K) :
    applyOperator (compose Q P) f = applyOperator Q (applyOperator P f) := by
  rw [as_sum, as_sum Q, as_sum P]
  simp only [compose, row_sum, shift_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : eulerAction (Q i) (∑ j, shift j.val (eulerAction (P j) f)) =
      ∑ j, eulerAction (Q i) (shift j.val (eulerAction (P j) f)) := by
    funext n
    simp only [eulerAction, Finset.sum_apply, map_sum]
  rw [he, shift_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let k : Fin (e+d+1) := ⟨i.val+j.val, by omega⟩
  rw [sum_eq_single k]
  · rw [if_pos (show i.val+j.val = k.val from rfl), euler_shift]
  · intro l _ hl
    rw [if_neg (show i.val+j.val ≠ l.val from fun h => hl (Fin.ext h.symm))]
    funext n
    simp [shift, eulerAction, action]
  · exact fun h => (h (mem_univ _)).elim

/-- Two-way transfer of annihilators between one seed and each nonzero
member of the candidate full logarithmic solution space. -/
structure CommonEquations (f : LogSeries K) (W : Submodule K (LogSeries K)) : Prop where
  forward : ∀ {d : ℕ} (P : Fin (d+1) → K[X]), applyOperator P f = 0 → W ≤ solutionSpace P
  backward : ∀ {d : ℕ} (P : Fin (d+1) → K[X]) (w : LogSeries K),
    w ∈ W → w ≠ 0 → applyOperator P w = 0 → applyOperator P f = 0

/-- If a left factor of order less than the solution rank kills the image
of the seed under the right factor, the right factor already kills the seed. -/
theorem CommonEquations.factor [CharZero K] {f : LogSeries K} {W : Submodule K (LogSeries K)}
    (h : CommonEquations f W) {m : ℕ} (hm : m < Module.finrank K W)
    (Q : Fin (e+1) → K[X]) (hQ : Q ≠ 0) (hd : ∀ i, (Q i).natDegree ≤ m)
    (P : Fin (d+1) → K[X]) (hQP : applyOperator Q (applyOperator P f) = 0) :
    applyOperator P f = 0 := by
  have hall := h.forward (compose Q P) ((composition Q P f).trans hQP)
  let F : W →ₗ[K] solutionSpace Q :=
    ((evaluate P).comp W.subtype).codRestrict _ (fun w => by
      change applyOperator Q (applyOperator P w.val) = 0
      rw [← composition]
      exact hall w.prop)
  by_contra hne
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra hne'
    exact hne (h.backward P w.val w.prop (fun hz => hne' (Subtype.ext hz)) (congrArg Subtype.val hw))
  obtain ⟨hfin, hb⟩ := dimension_bound hQ hd
  exact hm.not_ge ((LinearMap.finrank_le_finrank_of_injective hi).trans hb)

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/GeometricObstructionExpansion.lean

/-! # Comparing the two formal logarithmic models

A coefficientwise logarithmic Taylor series with bounded logarithmic
degree defines a polynomial in the logarithm over the Laurent field.
This comparison intertwines the coefficient variable and the falling
factorials in the Euler operator, including all initial rows.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods Polynomial
open SeedFactorialContinuation SeedJetEvaluation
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
local notation "D" => polynomialConnection
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The Taylor coefficients of a polynomial in the logarithm with no
negative Laurent powers. -/
def Expansion (p : L[X]) (f : LogSeries ℚ) : Prop :=
  ∀ (n : ℤ) (i : ℕ), (p.coeff i).coeff n =
    if n < 0 then 0 else ((f n.toNat).coeff i : ℂ)

variable {p q : L[X]} {f g : LogSeries ℚ}

theorem Expansion.nat (h : Expansion p f) (n i : ℕ) :
    (p.coeff i).coeff n = ((f n).coeff i : ℂ) := by simpa [show ¬ (n:ℤ) < 0 by omega] using h n i

theorem Expansion.zero_iff (h : Expansion p f) : p = 0 ↔ f = 0 := by
  constructor
  · rintro rfl
    funext n
    ext i
    simpa using (h.nat n i).symm
  · rintro rfl
    ext i n
    simp [h n i]

theorem Expansion.exists_of_bound {k : ℕ} (hf : ∀ n i, k ≤ i → (f n).coeff i = 0) :
    ∃ p, Expansion p f := by
  let a : ℕ → L := fun i => emb (PowerSeries.mk fun n => ((f n).coeff i : ℂ))
  refine ⟨∑ i ∈ Finset.range k, C (a i) * X ^ i, fun n i => ?_⟩
  by_cases hi : i < k
  · have he : (∑ j ∈ Finset.range k, C (a j) * X ^ j).coeff i = a i := by
      simp [finsetSum_coeff,hi]
    rw [he]
    change ((PowerSeries.mk (fun m => ((f m).coeff i : ℂ)) : ℂ⟦X⟧) : L).coeff n = _
    rw [PowerSeries.coeff_coe,PowerSeries.coeff_mk]
    split
    · rfl
    · rw [show n.natAbs = n.toNat by omega]
  · simp [finsetSum_coeff,hi,hf _ i (by omega : k ≤ i)]

theorem Expansion.add (hp : Expansion p f) (hq : Expansion q g) :
    Expansion (p+q) (f+g) := by
  intro n i
  simp only [coeff_add,HahnSeries.coeff_add,hp n i,hq n i,Pi.add_apply,Rat.cast_add]
  split <;> simp

theorem Expansion.sum {ι : Type} {a : ι → L[X]} {b : ι → LogSeries ℚ}
    (t : Finset ι) (h : ∀ i, Expansion (a i) (b i)) :
    Expansion (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Expansion]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem Expansion.rat (h : Expansion p f) (a : ℚ) :
    Expansion ((a : QK) • p) (a • f) := by
  intro n i
  have hr : algebraMap QK L (a : QK) = algebraMap ℂ L (a : ℂ) := by
    rw [map_ratCast,map_ratCast]
  rw [coeff_smul,Algebra.smul_def,hr,LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero,h n i]
  simp only [Pi.smul_apply,coeff_smul,smul_eq_mul,Rat.cast_mul]
  split <;> simp

theorem Expansion.move (h : Expansion p f) :
    Expansion (z • p) (SeedJetEvaluation.move f) := by
  have hz : algebraMap QK L z = HahnSeries.single 1 1 := by
    change baseMap z = _
    rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
    exact PowerSeries.coe_X
  intro n i
  rw [coeff_smul,Algebra.smul_def,hz,HahnSeries.coeff_single_mul,one_mul,h (n-1) i]
  change _ = if n < 0 then 0 else
    ((SeedFactorialContinuation.shift 1 f n.toNat).coeff i : ℂ)
  rw [SeedFactorialContinuation.shift]
  by_cases hn : n < 0
  · rw [if_pos hn,if_pos (by omega : n-1 < 0)]
  by_cases h0 : n = 0
  · subst n; norm_num
  rw [if_neg hn,if_neg (by omega : ¬n-1 < 0),if_pos (by omega : 1 ≤ n.toNat),
    show (n-1).toNat = n.toNat-1 by omega]

theorem Expansion.polynomial (h : Expansion p f) (a : ℚ[X]) :
    Expansion (incQ a • p) (act a f) := by
  induction a using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C, show RatFunc.C a = (a : QK) from (by simp), act_C]
    exact h.rat a
  | add a b ha hb =>
    rw [map_add,add_smul,map_add,LinearMap.add_apply]
    exact ha.add hb
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc, mul_comm (C a) X,mul_assoc,map_mul,RatFunc.algebraMap_X,
      mul_smul,map_mul act,Module.End.mul_apply,act_X]
    exact ih.move

theorem Expansion.shifted (h : Expansion p f) (a : ℚ) :
    Expansion (shift D a p) (delta f - a • f) := by
  have hid : LogSolution D (LinearMap.id : L[X] →ₗ[QK] L[X]) := fun _ => rfl
  intro n i
  have he := hid.coeff_shift p a n i
  simp only [LinearMap.id_apply,h n i,h n (i+1)] at he
  rw [he]
  by_cases hn : n < 0
  · simp [hn]
  have hn' : (n : ℂ) = (n.toNat : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm
  change _ = if n < 0 then 0 else (((eulerAction X f - a • f) n.toNat).coeff i : ℂ)
  simp only [if_neg hn,hn',Pi.sub_apply,Pi.smul_apply,eulerAction,X_comp,action_add,
    action_X,action_C,coeff_sub,coeff_add,coeff_smul,coeff_derivative,smul_eq_mul,
    Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one]
  ring

private theorem z_deriv_pow (k : ℕ) : z * (z^k)′ = (k:QK)*z^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Derivation.leibniz,show Differential.deriv z = 1 from rationalParameter_X,
      smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    linear_combination z * ih

private theorem euler_step (f : LogSeries ℚ) (k : ℕ) :
    eulerAction (descPochhammer ℚ (k+1)) f =
      delta (eulerAction (descPochhammer ℚ k) f) - (k:ℚ) • eulerAction (descPochhammer ℚ k) f := by
  funext n
  change _ = (eulerAction X (eulerAction (descPochhammer ℚ k) f) -
    (k:ℚ) • eulerAction (descPochhammer ℚ k) f) n
  rw [descPochhammer_succ_right,mul_comm,← map_natCast (C : ℚ →+* ℚ[X])]
  have hsub (a b c : ℚ[X]) : action (a-b) c = action a c - action b c := by
    simp only [action,map_sub,LinearMap.sub_apply]
  simp only [eulerAction,mul_comp,sub_comp,X_comp,C_comp,action_mul,
    Pi.sub_apply,Pi.smul_apply,hsub,action_C]

/-- Falling factorials in θ correspond to ordinary derivatives with
their poles removed by the same power of the parameter. -/
theorem Expansion.falling (h : Expansion p f) (k : ℕ) :
    Expansion (z^k • (polynomialConnection.deriv^[k]) p) (eulerAction (descPochhammer ℚ k) f) := by
  induction k with
  | zero =>
    have he : eulerAction (1 : ℚ[X]) f = f := by funext n; simp [eulerAction,action]
    simpa only [pow_zero,one_smul,Function.iterate_zero_apply,descPochhammer_zero,he] using h
  | succ k ih =>
    have he (u : L[X]) : shift D (k:ℚ) (z^k • u) = z^(k+1) • polynomialConnection.deriv u := by
      rw [shift,polynomialConnection.leibniz,smul_add,smul_smul,smul_smul,smul_smul,
        Rat.cast_natCast,z_deriv_pow,pow_succ']
      abel
    rw [Function.iterate_succ_apply',euler_step,← he]
    exact ih.shifted (k:ℚ)

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionIndicialPropagation.lean

/-! # Detection from any nonzero scalar Bessel product

The raising operator applied 2s times carries the distinguished entry
to the opposite corner with a positive integral multiplicity. Two wrap
steps send that corner back to the distinguished coordinate and kill
all other entries. Constant relations are stable under both operations.
Thus a nonzero distinguished series detects the distinguished coordinate
of every constant relation, without any normalization of its initial jets.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Matrix Finset SeedFactorialContinuation SeedJetEvaluation
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

private theorem raise_vec (ε : K) (v : Index s → K) (a b : Fin (s+1)) :
    (raise s ε *ᵥ v) (a,b) =
      (if a = 0 then 0 else v (a-1,b)) + (if b = 0 then 0 else v (a,b-1)) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mulVec,dotProduct,raise_apply,ha,hb,ite_mul,add_mul,sum_add_distrib]

private theorem wrap_vec (ε : K) (v : Index s → K) (a b : Fin (s+1)) :
    (wrap s ε *ᵥ v) (a,b) =
      (if a = 0 then v (a-1,b) else 0) + (if b = 0 then ε * v (a,b-1) else 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mulVec,dotProduct,wrap_apply,ha,hb,ite_mul,add_mul,sum_add_distrib]

/-- Exactly the initial scalar coordinate reaches a given index after
the minimum number of raises. Its multiplicity counts directed paths. -/
theorem raise_paths (ε : K) (c : Index s → K) (n : ℕ) (a b : Fin (s+1))
    (h : a.val + b.val = n) :
    ∃ m : ℕ, 0 < m ∧ ((raise s ε).mulVec^[n] c) (a,b) = (m : K) * c (0,0) := by
  have hz : (0 : Fin (s+1)).val = 0 := rfl
  induction n generalizing a b with
  | zero =>
    have ha : a = 0 := Fin.ext (by simp; omega)
    have hb : b = 0 := Fin.ext (by simp; omega)
    exact ⟨1,one_pos,by simp [ha,hb]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',raise_vec]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by intro he; simp [ha,he] at h
      rw [if_pos ha,if_neg hb,zero_add]
      exact ih a (b-1) (by rw [Fin.val_sub_one_of_ne_zero hb]; omega)
    by_cases hb : b = 0
    · rw [if_neg ha,if_pos hb,add_zero]
      exact ih (a-1) b (by rw [Fin.val_sub_one_of_ne_zero ha]; omega)
    obtain ⟨m,hm,he⟩ := ih (a-1) b (by rw [Fin.val_sub_one_of_ne_zero ha]; omega)
    obtain ⟨l,hl,hf⟩ := ih a (b-1) (by rw [Fin.val_sub_one_of_ne_zero hb]; omega)
    exact ⟨m+l,by omega,by rw [if_neg ha,if_neg hb,he,hf,Nat.cast_add,add_mul]⟩

/-- Two wrap steps extract the opposite corner, even with an arbitrary
vector in the remaining coordinates. -/
theorem wrap_twice (hs : 0 < s) (ε : K) (v : Index s → K) :
    wrap s ε *ᵥ (wrap s ε *ᵥ v) =
      Pi.single (0,0) (2 * ε * v (Fin.last s,Fin.last s)) := by
  have hlast : (0 : Fin (s+1)) - 1 = Fin.last s := by
    apply Fin.ext
    rw [zero_sub,Fin.coe_neg_one,Fin.val_last]
  have hn : Fin.last s ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_zero] at he
    omega
  funext ⟨a,b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a b
    simp only [wrap_vec,hlast,if_true,if_neg hn,zero_add,add_zero,Pi.single_eq_same]
    ring
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb,hlast,hn]
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb,hlast,hn]
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb]

variable [LinearOrder K] [IsStrictOrderedRing K] {ε : K} {H : Index s → LogSeries K}

/-- Every horizontal vector with a nonzero scalar entry detects every
constant relation at the distinguished index. -/
theorem detect_nonzero (hs : 0 < s) (hε : ε * ε = 1)
    (h : Horizontal (raise s ε) (wrap s ε) H) (h₀ : H (0,0) ≠ 0)
    (c : Index s → K) (hc : (fun i => C (c i)) ∈ relations H) : c (0,0) = 0 := by
  have hrel := h.stable.constant_shifts (grading hs ε) (normal s ε hε)
  have ha (n : ℕ) : (fun i => C (((raise s ε).mulVec^[n] c) i)) ∈ relations H := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hrel _ ih).1
  obtain ⟨m,hm,he⟩ := raise_paths ε c (2*s) (Fin.last s) (Fin.last s)
    (by rw [Fin.val_last,two_mul])
  have hw := (hrel _ (hrel _ (ha (2*s))).2).2
  rw [wrap_twice hs,he] at hw
  let u := 2 * ε * ((m : K) * c (0,0))
  have hval : u • H (0,0) = 0 := by
    change (∑ i, act (C ((Pi.single (0,0) u : Index s → K) i)) (H i)) = 0 at hw
    rw [Finset.sum_eq_single (0,0)] at hw
    · simpa only [Pi.single_eq_same,act_C] using hw
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have hε' : ε ≠ 0 := by intro hz; simp [hz] at hε
  by_contra hne
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hε')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hne)
  exact h₀ ((smul_eq_zero.mp hval).resolve_left hu)

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/GeometricObstructionSharp.lean

/-! # Exact normalized residue bounds for the ordinary quartic and fifth power

The Euler derivatives of the identity class provide lattices attaining
the lower bounds forced by the two Frobenius logarithms.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods FrobeniusVariations Polynomial
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2000] Semiring.toNatAlgebra AddCommMonoid.nat_isScalarTower
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "incQ" => (algebraMap ℚ[X] QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V} {v : V}

/-- Clear a polynomial unit in an Euler equation on a cyclic generator. -/
theorem residueBound_of_equation {d : ℕ} (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (A : ℚ[X]) (hA : A.eval 0 ≠ 0) (B : Fin d → ℚ[X])
    (he : incQ A • (euler D)^[d] v =
      z • (∑ i, incQ (B i) • (euler D)^[i.val] v)) : ResidueBound D d := by
  let p : ℂ⟦X⟧ := A.map (Rat.castHom ℂ)
  have hp : PowerSeries.constantCoeff p ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hA
    simpa only [p,Polynomial.constantCoeff_coe,Polynomial.coeff_map,
      map_ne_zero_iff _ (Rat.castHom ℂ).injective] using hA
  have hA' : incQ A ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr
    (fun h => hA (by rw [h,eval_zero]))
  have hr : Regular (incQ A)⁻¹ := by
    refine ⟨p⁻¹,?_⟩
    rw [map_inv₀,baseMap_polynomial]
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,PowerSeries.mul_inv_cancel p hp,map_one]
  apply residueBound_of_cyclic hd hc
  let w := ∑ i, incQ (B i) • frame D v d i
  have hw : w ∈ lattice (frame D v d) :=
    ⟨fun i => incQ (B i),fun i => ⟨_,baseMap_polynomial (B i)⟩,rfl⟩
  refine ⟨(incQ A)⁻¹ • w,lattice_smul hw hr,?_⟩
  rw [smul_comm z, show z • w = incQ A • (euler D)^[d] v from he.symm,smul_smul,
    inv_mul_cancel₀ hA',one_smul]

private theorem quartic_equation
    (he : ∑ i, QuarticJet.Frobenius.rationalOperator i • (D.deriv^[i.val]) v = 0) :
    incQ (1-12*X-64*X^2) • (euler D)^[3] v =
      z • (∑ i : Fin 3, incQ (![2+60*X,10+188*X,18+192*X] i) • (euler D)^[i.val] v) := by
  rw [← sub_eq_zero,← he]
  simp [Fin.sum_univ_succ,QuarticJet.Frobenius.rationalOperator,polynomialOperator,
    map_ofNat,Function.iterate_succ_apply',euler,D.leibniz,
    show Differential.deriv z = 1 from rationalParameter_X]
  module

/-- A lattice realizing the least normalized origin bound of the
ordinary quartic, together with its optimality. -/
theorem quartic_least_residue_bound :
    IsLeast {b | ResidueBound (scalarOperatorConnection
      (differentialCoefficients QuarticJet.Frobenius.rationalOperator)) b} 3 := by
  refine ⟨?_,fun _ hb => quartic_residue_lower_bound hb (.refl _)⟩
  exact residueBound_of_equation (by decide : 0 < 3) (generator_cyclic _)
    (1-12*X-64*X^2) (by norm_num) ![2+60*X,10+188*X,18+192*X]
    (quartic_equation (generator_equation QuarticJet.Frobenius.rationalOperator))

private def fifthLeading : ℚ[X] := (4*X-7)^2*(32*X-1)*(X^2-11*X-1)

private def fifthTail : Fin 4 → ℚ[X] :=
  ![98+15736*X-3808*X^2+2944*X^3-512*X^4,
    637+66094*X-30072*X^2+12896*X^3-2048*X^4,
    1638+102261*X-72568*X^2+23024*X^3-3072*X^4,
    2002+68044*X-68712*X^2+20256*X^3-2048*X^4]

private theorem fifth_equation
    (he : ∑ i, FifthFrobenius.rationalOperator i • (D.deriv^[i.val]) v = 0) :
    incQ fifthLeading • (euler D)^[4] v =
      z • (∑ i : Fin 4, incQ (fifthTail i) • (euler D)^[i.val] v) := by
  rw [← sub_eq_zero,← he]
  simp [Fin.sum_univ_succ,FifthFrobenius.rationalOperator,FifthLocal.ordinaryPolynomials,
    fifthLeading,fifthTail,map_ofNat,Function.iterate_succ_apply',euler,D.leibniz,
    show Differential.deriv z = 1 from rationalParameter_X]
  module

/-- Exact least normalized origin bound of the ordinary fifth power. -/
theorem fifth_least_residue_bound :
    IsLeast {b | ResidueBound (scalarOperatorConnection
      (differentialCoefficients FifthFrobenius.rationalOperator)) b} 4 := by
  refine ⟨?_,fun _ hb => fifth_residue_lower_bound hb (.refl _)⟩
  exact residueBound_of_equation (by decide : 0 < 4) (generator_cyclic _)
    fifthLeading (by norm_num [fifthLeading]) fifthTail
    (fifth_equation (generator_equation FifthFrobenius.rationalOperator))

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionTransfer.lean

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
  simp only [row_sum,shift_sum]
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
  obtain ⟨p,hp,he⟩ := constant_solution hR
  obtain ⟨d,Q,hQ⟩ := logarithmic_transfer R
  obtain ⟨f,hf,hf0,hs⟩ := hlong ((hQ _ _ hp).mp he)
  have hdeg (n : ℕ) : f n = 0 ∨ (f n).natDegree < s :=
    (iterate_derivative_zero_iff _ _).mp (hs n)
  obtain ⟨q,hq⟩ := Expansion.exists_of_bound (f := f) (k := s) (fun n i hi => by
    rcases hdeg n with hn|hn
    · rw [hn,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega))
  have heq := residue_bound_transfer h hsub q ((hQ _ _ hq).mpr hf)
  by_contra! hlt
  have hz : derivative^[s-1] (f 0) = 0 := by
    ext i
    have hv := hq.nat 0 (i+(s-1))
    rw [heq _ (by omega),HahnSeries.coeff_zero] at hv
    have hv' : (f 0).coeff (i+(s-1)) = 0 := by exact_mod_cast hv.symm
    rw [coeff_iterate_derivative,hv',coeff_zero,smul_zero]
  exact hf0 hz

/-- Every ordinary seed, in any exponent at least two, forces
a normalized zero-exponent block of size at least r−1 on each
ambient connection containing its scalar equation as a subquotient. -/
theorem ordinary_residue_lower_bound {r : ℕ} (hr : 2 ≤ r) (h : ResidueBound E b)
    {R : Fin (m+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf E) :
    r-1 ≤ b := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply residue_bound_of_long_solution (s := s) (u := fun n => (ordinary (s+1) n : ℚ)) h hR hsub
  intro d Q h0
  rw [ordinary_input] at h0
  obtain ⟨f,c,hc,hf,hc0,hs⟩ := longest_solution (by omega : 0 < s) (by norm_num) h0
  refine ⟨f,hf,?_,fun n => ?_⟩
  · intro hz
    rw [← iterate_logDerivative_apply,hc0,← ordinary_input,Pi.smul_apply,constantSeries_apply] at hz
    exact hc ((smul_eq_zero.mp hz).resolve_right (by simp [ordinary]))
  · rw [← iterate_logDerivative_apply,hs]
    rfl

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
