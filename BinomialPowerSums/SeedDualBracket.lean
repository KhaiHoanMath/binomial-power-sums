import BinomialPowerSums.TensorChainsSystem
import Mathlib.Data.Fin.Rev

/-!
# Adjoint identities of the two factorial moment matrices
-/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {F : Type} [Field F] {r : ℕ}

def bracket (x y : Space F r) : F :=
  ∑ i, ∑ j, (-1:F)^i.val * (-1:F)^j.val * x i j * y i.rev j.rev

theorem bracket_add (x y z : Space F r) :
    bracket (x+y) z = bracket x z + bracket y z := by
  simp only [bracket,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem bracket_add' (x y z : Space F r) :
    bracket x (y+z) = bracket x y + bracket x z := by
  simp only [bracket,Pi.add_apply,mul_add,sum_add_distrib]

theorem bracket_smul (c : F) (x y : Space F r) :
    bracket (c • x) y = c * bracket x y := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bracket_smul' (c : F) (x y : Space F r) :
    bracket x (c • y) = c * bracket x y := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bracket_sum {ι : Type*} (s : Finset ι) (f : ι → Space F r) (x : Space F r) :
    bracket x (∑ i ∈ s, f i) = ∑ i ∈ s, bracket x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket]
  | @insert a s ha ih => rw [sum_insert ha,bracket_add',ih,sum_insert ha]

private def next (x : Fin r → F) (i : Fin r) :=
  if h : i.val + 1 < r then x ⟨i.val+1,h⟩ else 0

private theorem next_adj (x y : Fin r → F) (c : F) :
    (∑ i, (-1:F)^i.val * c * next x i * y i.rev) =
      -(∑ i, (-1:F)^i.val * c * x i * next y i.rev) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i : Fin (r+1) =>
      (-1:F)^i.val * c * x i * next y i.rev)]
    have hx (u : Fin (r+1) → F) (i : Fin r) : next u i.castSucc = u i.succ :=
      by rw [next,dif_pos (by simp)]; rfl
    have hz (u : Fin (r+1) → F) : next u (Fin.last r) = 0 := by simp [next]
    simp only [Fin.rev_zero,Fin.rev_succ,Fin.rev_castSucc,hx,hz,mul_zero,zero_mul,
      zero_add,add_zero,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [Fin.val_castSucc,Fin.val_succ,pow_succ]
    ring

theorem lower_adj (x y : Space F r) :
    bracket (lower F r x) y = -bracket x (lower F r y) := by
  have step (x : Space F r) (a b : Fin r) :
      lower F r x a b = next (fun i => x i b) a + next (x a) b := lower_apply F x a b
  simp only [bracket,step,mul_add,add_mul,sum_add_distrib,neg_add]
  congr 1
  · rw [sum_comm,sum_comm (f:=fun i j => (-1:F)^i.val * (-1:F)^j.val * x i j *
        next (fun k => y k j.rev) i.rev),← sum_neg_distrib]
    exact sum_congr rfl fun j _ => next_adj (fun i => x i j) (fun i => y i j.rev) _
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simpa only [mul_comm ((-1:F)^i.val)] using next_adj (x i) (y i.rev) ((-1:F)^i.val)

private theorem edge_adj [NeZero r] (x y : Fin r → F) (c a : F) :
    (∑ i : Fin r, (-1:F)^i.val * c * (if i.val+1=r then a*x 0 else 0) * y i.rev) =
      (-1:F)^(r-1) * (∑ i : Fin r, (-1:F)^i.val * c * x i *
        (if i.rev.val+1=r then a*y 0 else 0)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  have ha (i : Fin (n+1)) : i.val+1=n+1 ↔ i = Fin.last n := by simp [Fin.ext_iff]
  have hb (i : Fin (n+1)) : i.rev.val+1=n+1 ↔ i = 0 := by
    rw [ha,← Fin.rev_zero,Fin.rev_inj]
  simp only [hb]
  simp only [ha]
  simp [mul_ite,ite_mul]
  ring

theorem wrap_adj [NeZero r] (a : F) (x y : Space F r) :
    bracket (wrap a r x) y = (-1:F)^(r-1) * bracket x (wrap a r y) := by
  have step (x : Space F r) (i j : Fin r) :
      wrap a r x i j = (if i.val + 1 = r then 1 * x 0 j else 0) +
        (if j.val + 1 = r then a * x i 0 else 0) := by simp [wrap]
  simp only [bracket,step,mul_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm,sum_comm (f:=fun i j => (-1:F)^i.val * (-1:F)^j.val * x i j *
        (if i.rev.val+1=r then 1*y 0 j.rev else 0)),mul_sum]
    exact sum_congr rfl fun j _ => edge_adj (fun i => x i j) (fun i => y i j.rev) _ 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simpa only [mul_comm ((-1:F)^i.val)] using edge_adj (x i) (y i.rev) ((-1:F)^i.val) a

theorem lower_pow_adj (x y : Space F r) (k : ℕ) :
    bracket ((lower F r ^ k) x) y = (-1:F)^k * bracket x ((lower F r ^ k) y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ',End.mul_apply,lower_adj,ih]
    rw [pow_succ (lower F r),End.mul_apply,pow_succ]
    ring

end
end BinomialPowerSums.SeedDual
