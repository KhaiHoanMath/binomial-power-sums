import BinomialPowerSums.TensorChains
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! # A concrete local model for the cofactor calculation

The two tensor factors are copies of ℚ[t]/(t^r). Reversing the two power
bases identifies multiplication by x+y with the tensor lowering map,
including its boundary values. The algebra involution is the interchange
of the tensor factors.
-/

namespace BinomialPowerSums.Cofactor.TensorRing

open Module Polynomial TensorProduct TensorChains
open scoped TensorProduct
noncomputable section

abbrev Line (r : ℕ) := AdjoinRoot ((X : ℚ[X]) ^ r)
abbrev Plane (r : ℕ) := Line r ⊗[ℚ] Line r

def t (r : ℕ) : Line r := AdjoinRoot.root (X ^ r)
def x (r : ℕ) : Plane r := t r ⊗ₜ[ℚ] (1 : Line r)
def y (r : ℕ) : Plane r := (1 : Line r) ⊗ₜ[ℚ] t r

theorem t_nil (r : ℕ) : t r ^ r = 0 := by
  rw [t, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem x_nil (r : ℕ) : x r ^ r = 0 := by
  rw [x, Algebra.TensorProduct.tmul_pow, t_nil, zero_tmul]

theorem y_nil (r : ℕ) : y r ^ r = 0 := by
  rw [y, Algebra.TensorProduct.tmul_pow, t_nil, tmul_zero]

def σ (r : ℕ) : Plane r →ₐ[ℚ] Plane r :=
  (Algebra.TensorProduct.comm ℚ (Line r) (Line r)).toAlgHom

theorem σ_x (r : ℕ) : σ r (x r) = y r := Algebra.TensorProduct.comm_tmul ℚ _ _
theorem σ_y (r : ℕ) : σ r (y r) = x r := Algebra.TensorProduct.comm_tmul ℚ _ _

def lineBasis (r : ℕ) : Basis (Fin r) ℚ (Line r) :=
  (AdjoinRoot.powerBasis' (monic_X_pow r (R := ℚ))).basis.reindex
    ((finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow])).trans Fin.revPerm)

theorem lineBasis_apply {r : ℕ} (i : Fin r) :
    lineBasis r i = t r ^ i.rev.val := by
  rw [lineBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

def planeBasis (r : ℕ) : Basis (Fin r × Fin r) ℚ (Plane r) :=
  (lineBasis r).tensorProduct (lineBasis r)

theorem planeBasis_apply {r : ℕ} (i j : Fin r) :
    planeBasis r (i,j) = x r ^ i.rev.val * y r ^ j.rev.val := by
  rw [planeBasis, Basis.tensorProduct_apply, lineBasis_apply, lineBasis_apply,
    x, y, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem generate (r : ℕ) : Algebra.adjoin ℚ ({x r,y r} : Set (Plane r)) = ⊤ := by
  let A := Algebra.adjoin ℚ ({x r,y r} : Set (Plane r))
  have hx : x r ∈ A := Algebra.subset_adjoin (by simp)
  have hy : y r ∈ A := Algebra.subset_adjoin (by simp)
  apply top_unique
  intro v _
  rw [← (planeBasis r).sum_repr v]
  apply A.sum_mem
  rintro ⟨i,j⟩ _
  apply A.smul_mem
  rw [planeBasis_apply]
  exact A.mul_mem (A.pow_mem hx _) (A.pow_mem hy _)

def coords (r : ℕ) : Plane r ≃ₗ[ℚ] Space ℚ r :=
  (planeBasis r).equivFun.trans (LinearEquiv.curry ℚ ℚ (Fin r) (Fin r))

theorem coords_basis {r : ℕ} (i j a b : Fin r) :
    coords r (planeBasis r (i,j)) a b = if i = a ∧ j = b then 1 else 0 := by
  change (planeBasis r).equivFun (planeBasis r (i,j)) (a,b) = _
  simp [Basis.equivFun_self]

theorem interchange (r : ℕ) (z : Plane r) :
    coords r (σ r z) = TensorChains.swap ℚ r (coords r z) := by
  have h : (coords r).toLinearMap.comp (σ r).toLinearMap =
      (TensorChains.swap ℚ r).comp (coords r).toLinearMap := by
    apply (planeBasis r).ext
    rintro ⟨i,j⟩
    have hh : σ r (planeBasis r (i,j)) = planeBasis r (j,i) := by
      rw [planeBasis_apply, planeBasis_apply, map_mul, map_pow, map_pow, σ_x, σ_y, mul_comm]
    ext a b
    change coords r (σ r (planeBasis r (i,j))) a b = coords r (planeBasis r (i,j)) b a
    simp only [hh, coords_basis, and_comm]
  exact LinearMap.congr_fun h z

private theorem x_basis {r : ℕ} (i j a b : Fin r) :
    coords r (x r * planeBasis r (i,j)) a b =
      if h : a.val + 1 < r then coords r (planeBasis r (i,j)) ⟨a.val+1,h⟩ b else 0 := by
  by_cases hi : i.val = 0
  · have he : i.rev.val + 1 = r := by rw [Fin.val_rev]; omega
    rw [planeBasis_apply, ← mul_assoc, ← pow_succ', he, x_nil, zero_mul, map_zero,
      ← planeBasis_apply]
    split
    · rw [coords_basis, if_neg (by simp only [Fin.ext_iff]; omega)]
      rfl
    · rfl
  · let u : Fin r := ⟨i.val - 1, by omega⟩
    have he : i.rev.val + 1 = u.rev.val := by
      simp only [Fin.val_rev, u]; omega
    rw [planeBasis_apply, ← mul_assoc, ← pow_succ', he, ← planeBasis_apply, coords_basis,
      ← planeBasis_apply]
    by_cases ht : a.val + 1 < r
    · rw [dif_pos ht, coords_basis]
      simp only [Fin.ext_iff, u]
      split_ifs <;> first | rfl | omega
    · rw [dif_neg ht, if_neg (by simp only [Fin.ext_iff, u]; omega)]

private theorem y_basis {r : ℕ} (i j a b : Fin r) :
    coords r (y r * planeBasis r (i,j)) a b =
      if h : b.val + 1 < r then coords r (planeBasis r (i,j)) a ⟨b.val+1,h⟩ else 0 := by
  have hswap (v : Plane r) : coords r (σ r v) b a = coords r v a b := by
    rw [interchange]; rfl
  have hs (i j : Fin r) : σ r (planeBasis r (i,j)) = planeBasis r (j,i) := by
    rw [planeBasis_apply, planeBasis_apply, map_mul, map_pow, map_pow, σ_x, σ_y, mul_comm]
  rw [← hswap, map_mul, σ_y, hs, x_basis]
  split
  · rw [coords_basis, coords_basis]
    simp only [and_comm]
  · rfl

/-- The action of the local parameter on the truncated plane. -/
theorem multiplication (r : ℕ) (z : Plane r) :
    coords r ((x r + y r) * z) = lower ℚ r (coords r z) := by
  have h : (coords r).toLinearMap.comp (LinearMap.mulLeft ℚ (x r + y r)) =
      (lower ℚ r).comp (coords r).toLinearMap := by
    apply (planeBasis r).ext
    rintro ⟨i,j⟩
    ext a b
    change coords r ((x r + y r) * planeBasis r (i,j)) a b =
      lower ℚ r (coords r (planeBasis r (i,j))) a b
    rw [add_mul, map_add, Pi.add_apply, Pi.add_apply, lower_apply, x_basis, y_basis]
  exact LinearMap.congr_fun h z

end
end BinomialPowerSums.Cofactor.TensorRing
