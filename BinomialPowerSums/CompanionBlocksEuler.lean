import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.SeedAlternatingTaylorContinuation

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
