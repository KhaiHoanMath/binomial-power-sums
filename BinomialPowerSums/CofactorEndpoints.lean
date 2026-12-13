import BinomialPowerSums.OrdinaryOrders
import BinomialPowerSums.AlternatingOrders

/-! # End coefficients at the minimal shift width

Reverse a forward relation and translate its argument by the width.
Reverse transfer puts all independent companion germs in its kernel.
The common-relation dimension bound then forces both end coefficients
to be nonzero. For the alternating family the row variable is `2n`
and each shift contributes an additional sign.
-/

namespace BinomialPowerSums.Cofactor

open Filter Polynomial Companions

/-- The endpoint criterion for common forward relations on all rows. -/
private theorem forward_endpoints {m : ℕ} (p : Fin (m+1) → ℚ[X])
    (hp : ∃ i, p i ≠ 0) (u : Fin m → ℕ → ℚ)
    (hu : ∀ j (n : ℕ), ∑ i, (p i).eval (n:ℚ) * u j (n+i.val) = 0)
    (hi : LinearIndependent ℂ (fun j ↦
      ((fun n ↦ (u j n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))) :
    p 0 ≠ 0 ∧ p (Fin.last m) ≠ 0 := by
  let Q (i : Fin (m+1)) := (p i.rev).comp (X + C (-(m:ℚ)))
  have hback (j : Fin m) : CommonBasis.SolvesBackward Q (u j) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← hu j k]
    apply Fintype.sum_equiv Fin.revPerm _ _
    intro i
    have hv : k + m - i.val = k + i.rev.val := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    simp [Q, Fin.revPerm_apply, hv]
  obtain ⟨i, hpi⟩ := hp
  have hQ : Q i.rev ≠ 0 := by
    simpa [Q] using (comp_X_add_C_ne_zero_iff (t := -(m:ℚ))).mpr hpi
  have hends := CommonBasis.common_endpoints (fun a ↦ (Q a).map (Rat.castHom ℂ))
    ⟨i.rev, Polynomial.map_ne_zero hQ⟩ _
    (fun j ↦ CompanionSolutionSpaces.solves_cast (hback j)) hi
  constructor
  · intro h
    exact hends.2 (by simp [Q, h])
  · intro h
    exact hends.1 (by simp [Q, h])

/-- Every nonzero polynomial relation of the indicated width for the
ordinary family has both end coefficients nonzero. -/
theorem ordinary_endpoints {r m : ℕ} (hr : 0 < r) (hm : m = (r+1)/2)
    (p : Fin (m+1) → ℚ[X]) (hp : ∃ i, p i ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ) * (ordinary r (n+i.val) : ℚ) = 0) :
    p 0 ≠ 0 ∧ p (Fin.last m) ≠ 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  apply forward_endpoints p hp (fun j n ↦ ordinaryCompanion (s+1) j.val n) _
    (ordinaryCompanion_linearIndependent s m)
  intro j
  exact ordinary_reverse_transfer hr p h j.val (by have := j.isLt; omega)

/-- The signed normalization and the substitution `X ↦ 2X` preserve the
nonzero coefficients of a relation of the alternating family. -/
theorem alternating_endpoints {r m : ℕ} (hr : 2 ≤ r) (hm : m = r/2)
    (p : Fin (m+1) → ℚ[X]) (hp : ∃ i, p i ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(n:ℚ)) *
      (alternating r (n+i.val) : ℚ) = 0) :
    p 0 ≠ 0 ∧ p (Fin.last m) ≠ 0 := by
  subst m
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let Q (i : Fin ((s+1)/2+1)) := (-1:ℚ[X])^i.val * (p i).comp (C 2 * X)
  have hQ : ∃ i, Q i ≠ 0 := by
    obtain ⟨i, hpi⟩ := hp
    refine ⟨i, mul_ne_zero (pow_ne_zero _ (by simp)) ?_⟩
    intro hz
    have hc : (C 2 * X : ℚ[X]).comp (C (1/2:ℚ) * X) = X := by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
      norm_num
    have hv := congrArg (fun f : ℚ[X] ↦ f.comp (C (1/2:ℚ) * X)) hz
    rw [comp_assoc, hc, comp_X, zero_comp] at hv
    exact hpi hv
  have hrec : ∀ᶠ n : ℕ in atTop, ∑ i, (Q i).eval (n:ℚ) *
      (alternating (s+1) (n+i.val) : ℚ) = 0 := by
    filter_upwards [h] with n hn
    simpa [Q, eval_comp] using hn
  have hends := forward_endpoints Q hQ (fun j n ↦ alternatingCompanion (s+1) j.val n)
    (fun j ↦ alternating_reverse_transfer hr Q hrec j.val (by have := j.isLt; omega))
    (alternatingCompanion_linearIndependent s)
  exact ⟨fun hz ↦ hends.1 (by simp [Q, hz]), fun hz ↦ hends.2 (by simp [Q, hz])⟩

end BinomialPowerSums.Cofactor
