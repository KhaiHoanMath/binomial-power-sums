import BinomialPowerSums.CompanionSolutionSpaces
import BinomialPowerSums.RecurrenceDescent

/-! # Least order from independent companion solutions

Suppose a rational sequence admits a recurrence of width at most `q`.
If every recurrence of the sequence also annihilates `q` independent
companion germs, then the least width is exactly `q`.
-/

namespace BinomialPowerSums.CommonBasis

open Filter Finset Polynomial

/-- Reverse the shifts and translate the parameter, so a forward recurrence at
`n` becomes a backward recurrence at `n + m`. -/
private theorem solvesBackward_of_forward {m : ℕ} (P : Fin (m + 1) → ℚ[X])
    (v : ℕ → ℚ) (h : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * v (n + i.val) = 0) :
    SolvesBackward (fun i ↦ (P i.rev).comp (X + C (-(m : ℚ)))) v := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N + m)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ n by omega)
  rw [← hN k (by omega)]
  apply Fintype.sum_equiv Fin.revPerm _ _
  intro i
  have hi : k + m - i.val = k + i.rev.val := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp [Fin.revPerm_apply, hi]

/-- An upper bound is attained if every rational recurrence also annihilates
that many complex-linearly independent rational companion germs. -/
theorem leastOrder_of_transfer {q : ℕ} (f : ℕ → ℚ) (v : Fin q → ℕ → ℚ)
    (hupper : ∃ d ≤ q, HasPolynomialRecurrence f d)
    (hind : LinearIndependent ℂ (fun j ↦
      ((fun n ↦ (v j n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))
    (htransfer : ∀ {m : ℕ} (P : Fin (m + 1) → ℚ[X]),
      (∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * f (n + i.val) = 0) →
      ∀ j, ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * v j (n + i.val) = 0) :
    HasLeastRecurrenceOrder (fun n ↦ (f n : ℂ)) q := by
  apply (leastRecurrenceOrder_rational_iff_complex f q).mp
  have lower (m : ℕ) (h : HasPolynomialRecurrence f m) : q ≤ m := by
    obtain ⟨A, hfirst, _, N, hA⟩ := h
    let P (i : Fin (m + 1)) := A i.val
    have hP : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * f (n + i.val) = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ (A i).eval (n : ℚ) * f (n + i)) _).trans (hA n hn)
    let Q (i : Fin (m + 1)) := (P i.rev).comp (X + C (-(m : ℚ)))
    have hlast : Q (Fin.last m) ≠ 0 := by
      simpa [Q, P] using (comp_X_add_C_ne_zero_iff (t := -(m : ℚ))).mpr hfirst
    exact card_le_of_common_backward (fun i ↦ (Q i).map (Rat.castHom ℂ))
      ⟨Fin.last m, Polynomial.map_ne_zero hlast⟩ _
      (fun j ↦ CompanionSolutionSpaces.solves_cast (solvesBackward_of_forward P (v j) (htransfer P hP j)))
      hind
  obtain ⟨d, hd, h⟩ := hupper
  exact ⟨le_antisymm hd (lower d h) ▸ h, lower⟩

end BinomialPowerSums.CommonBasis
