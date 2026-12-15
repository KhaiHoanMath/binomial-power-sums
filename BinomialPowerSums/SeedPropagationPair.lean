import BinomialPowerSums.SeedPropagationTensor
import BinomialPowerSums.SeedPropagationModule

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
