import BinomialPowerSums.SeedDualBracket
import Mathlib.RingTheory.Derivation.Basic

/-!
# A concomitant for the tensor moment equation

Choose a preimage of W under A^r. Its differential equation may fail
by an element of the kernel. The resulting error in the concomitant
pairs with W and hence vanishes.
-/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {F : Type} [Field F] {r : ℕ}

def act (δ : Derivation ℤ F F) (v : Space F r) : Space F r := fun i j => δ (v i j)

theorem deriv_bracket (δ : Derivation ℤ F F) (x y : Space F r) :
    δ (bracket x y) = bracket (act δ x) y + bracket x (act δ y) := by
  have hs (n : ℕ) : δ ((-1:F)^n) = 0 := by
    induction n with
    | zero => rw [pow_zero,Derivation.map_one_eq_zero]
    | succ n ih => rw [pow_succ,δ.leibniz,ih,map_neg,Derivation.map_one_eq_zero]; simp
  simp only [bracket,act,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [δ.leibniz,hs,smul_eq_mul]
  ring

def correction (D : ℕ → Space F r) (n : ℕ) : Space F r :=
  ∑ i ∈ range n, (lower F r ^ i) (D (n-1-i))

theorem correction_step (D : ℕ → Space F r) (n : ℕ) :
    correction D (n+1) = D n + lower F r (correction D n) := by
  unfold correction
  rw [sum_range_succ',map_sum,add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,End.one_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show n-(i+1)=n-1-i by omega,pow_succ',End.mul_apply]

def term (Z D : ℕ → Space F r) (k : ℕ) : F :=
  ∑ i ∈ range k, (-1:F)^i * bracket (Z i) (D (k-1-i))

theorem lagrange (δ : Derivation ℤ F F) (Z D : ℕ → Space F r) (e : Space F r)
    (hZ : ∀ i, act δ (Z i) = Z (i+1) + (lower F r ^ i) e)
    (hD : ∀ i, act δ (D i) = D (i+1)) (k : ℕ) :
    δ (term Z D k) = bracket (Z 0) (D k) -
      (-1:F)^k * bracket (Z k) (D 0) + bracket e (correction D k) := by
  let f := fun i => (-1:F)^i * bracket (Z i) (D (k-i))
  have hs (n : ℕ) : δ ((-1:F)^n) = 0 := by
    induction n with
    | zero => rw [pow_zero,Derivation.map_one_eq_zero]
    | succ n ih => rw [pow_succ,δ.leibniz,ih,map_neg,Derivation.map_one_eq_zero]; simp
  have ht : bracket (Z 0) (D k) - (-1:F)^k * bracket (Z k) (D 0) =
      ∑ i ∈ range k, (f i - f (i+1)) := by
    rw [sum_range_sub']
    simp [f]
  rw [ht,term,map_sum,correction,bracket_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he : (-1:F)^i * (-1:F)^i = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hlt := mem_range.mp hi
  rw [δ.leibniz,hs,smul_zero,add_zero,smul_eq_mul,deriv_bracket,hZ,hD,bracket_add,
    lower_pow_adj,mul_add,mul_add,← mul_assoc ((-1:F)^i) ((-1:F)^i),he]
  simp only [f,pow_succ,show k-(i+1)=k-1-i by omega,show k-1-i+1=k-i by omega]
  ring

def pair (U : Space F r) (Z D : ℕ → Space F r) := bracket (Z 0) U - term Z D r

theorem pair_constant [NeZero r] (δ : Derivation ℤ F F) (x a : F)
    (U V : Space F r) (Z D Y H : ℕ → Space F r)
    (hZ : ∀ i, Z (i+1) = lower F r (Z i) + D i)
    (hD : ∀ i, act δ (D i) = D (i+1))
    (hH : ∀ i, act δ (H i) = H (i+1))
    (h₁ : Z r = U) (h₂ : V = (lower F r ^ r) (Y 0) + correction H r)
    (hz : D 0 = x • wrap a r U) (hy : H 0 = x • wrap a r V)
    (hu : act δ U = lower F r U + D r) (hv : act δ V = lower F r V + H r) :
    δ (pair V Z H) = 0 := by
  let A := lower F r
  let e := act δ (Z 0) - Z 1
  have ha (v w : Space F r) : act δ (A v + w) = A (act δ v) + act δ w := by
    ext i j
    simp only [A,act,Pi.add_apply,lower_apply,map_add]
    split_ifs <;> simp [map_zero]
  have hd (i) : act δ (Z i) = Z (i+1) + (A ^ i) e := by
    induction i with
    | zero => rw [pow_zero,End.one_apply,add_comm,sub_add_cancel]
    | succ i ih =>
      rw [hZ i,ha,ih,map_add,hD,hZ (i+1),pow_succ',End.mul_apply]
      unfold A
      abel
  have he : (A^r) e = 0 := by
    have he := hd r
    rw [hZ r,h₁,hu] at he
    exact (add_eq_left.mp he.symm)
  have hp : bracket e V = bracket e (correction H r) := by
    rw [h₂,bracket_add']
    have h := lower_pow_adj e (Y 0) r
    rw [show (lower F r ^ r) e = 0 from he,show bracket 0 (Y 0) = 0 by simp [bracket]] at h
    rw [(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by simp)),zero_add]
  have hsign : (-1:F)^(r-1) + (-1:F)^r = 0 := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne r)),pow_succ]
    ring
  rw [pair,map_sub,deriv_bracket,lagrange δ Z H e hd hH,hd,hZ 0,hv,
    pow_zero,End.one_apply,bracket_add,bracket_add,lower_adj,bracket_add',hp,
    h₁,hz,hy,bracket_smul,bracket_smul',wrap_adj]
  linear_combination x * bracket U (wrap a r V) * hsign

end
end BinomialPowerSums.SeedDual
