import BinomialPowerSums.SeedFactorialContinuation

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
