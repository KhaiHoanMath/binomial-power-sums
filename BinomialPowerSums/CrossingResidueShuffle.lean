import Mathlib.GroupTheory.Perm.Fin

/-! # Orientation after deleting one cotangent direction

The signs of a normal-first shuffle and of its restriction after removing
one slot are related by the usual cofactor sign. The source and target
positions need not be initial or terminal. -/
namespace BinomialPowerSums.CrossingResidue
open Equiv
variable {n : ℕ}

/-- Under an order-preserving deletion at source position i and target
position k, the permutation signs differ by (-1)^(i+k). -/
theorem sign_delete_direction (σ : Perm (Fin (n+1))) (τ : Perm (Fin n)) (i k : Fin (n+1))
    (hi : σ i=k) (h : ∀ j,σ (i.succAbove j)=k.succAbove (τ j)) :
    Perm.sign σ = (-1:ℤˣ)^(i.val+k.val)*Perm.sign τ := by
  let E : Perm (Fin (n+1)) := Perm.decomposeFin.symm (0,τ)
  have he : σ = i.cycleRange.trans (E.trans k.cycleRange.symm) := by
    apply Equiv.ext
    intro x
    refine Fin.succAboveCases i ?_ (fun j => ?_) x
    · simp [E,hi]
    · rw [h]
      apply k.cycleRange.injective
      simp [E]
  rw [he,Perm.sign_trans,Perm.sign_trans,Perm.sign_symm,Fin.sign_cycleRange,Fin.sign_cycleRange,
    show Perm.sign E=Perm.sign τ by simp [E,Perm.decomposeFin.symm_sign],pow_add]
  ac_rfl

/-- In the signed differential, deleting the ℓ-th surviving direction
after w normal ones contributes the usual factor (-1)^w. -/
theorem sign_residue_derivative {w q : ℕ} (σ : Perm (Fin (w+(q+1)))) (τ : Perm (Fin (w+q)))
    (ℓ : Fin (q+1)) (k : Fin (w+(q+1))) (hi : σ (Fin.natAdd w ℓ)=k)
    (h : ∀ j,σ ((Fin.natAdd w ℓ).succAbove j)=k.succAbove (τ j)) :
    Perm.sign σ * (-1:ℤˣ)^k.val = (-1:ℤˣ)^w * (-1:ℤˣ)^ℓ.val * Perm.sign τ := by
  rw [sign_delete_direction σ τ _ _ hi h,Fin.val_natAdd,pow_add,pow_add]
  have hsq : (-1:ℤˣ)^k.val * (-1:ℤˣ)^k.val=1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1:ℤˣ)^w * (-1:ℤˣ)^ℓ.val * Perm.sign τ) * ((-1:ℤˣ)^k.val * (-1:ℤˣ)^k.val) := by simp only [mul_assoc,mul_left_comm,mul_comm]
    _ = _ := by rw [hsq,mul_one]

end BinomialPowerSums.CrossingResidue
