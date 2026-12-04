import BinomialPowerSums.Characteristic
import BinomialPowerSums.TorusSymbol

/-! # Values of the signed symbol on its stationary torus tuples -/

namespace BinomialPowerSums.TorusSymbol

open Finset Characteristic
open scoped BigOperators

noncomputable section

/-- For `r = d+1`, the spectral image of the roots of `z^r = s` is exactly
the indicated image of the angular stationary tuples on the unit torus.
The parameters `(s,t,m) = (1,1,1)` and `(-1,-1,2)` give the ordinary
and alternating values. -/
theorem stationary_values (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (s t : ℤ) (hs : ‖(s : ℂ)‖ = 1) (m : ℕ) (hm : 0 < m) (x : ℂ) :
    x ∈ spectrum ℂ (Fintype.card ι + 1) ((Fintype.card ι+1)*m) s t ↔
    x ≠ 0 ∧ ∃ z : ι → ℂ, (∀ i, ‖z i‖ = 1) ∧ AngularStationary (s : ℂ) z ∧
      (t : ℂ) * symbol (s : ℂ) z ^ m = x := by
  let r := Fintype.card ι + 1
  have hr : 0 < r := Nat.succ_pos _
  have he : 0 < r*m := Nat.mul_pos hr hm
  constructor
  · intro hx
    obtain ⟨hx0,w,hw,hval⟩ := (mem_spectrum hr).mp hx
    have hnorm : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg w) hr.ne').mp
      (by rw [← norm_pow, hw, hs])
    have hw0 : w ≠ 0 := by intro h; simp [h] at hnorm
    have ha : 1 + w ≠ 0 := by
      intro h
      apply hx0
      rw [← hval, h, zero_pow he.ne', mul_zero]
    refine ⟨hx0, fun _ ↦ w, fun _ ↦ hnorm, ?_, ?_⟩
    · apply (angularStationary_iff _ _ (fun _ ↦ hw0)).mpr
      exact (stationary_iff_diagonal _ _ (fun _ ↦ hw0) (fun _ ↦ ha)).mpr ⟨w, fun _ ↦ rfl, hw⟩
    · rw [symbol_diagonal _ _ hw0 hw, ← pow_mul]
      exact hval
  · rintro ⟨hx0, z, hnorm, hstat, hval⟩
    have hz (i : ι) : z i ≠ 0 := by
      intro h
      simpa [h] using hnorm i
    have hsymbol : symbol (s : ℂ) z ≠ 0 := by
      intro h
      apply hx0
      rw [← hval, h, zero_pow hm.ne', mul_zero]
    have hprod : (∏ j, (1 + z j)) ≠ 0 := left_ne_zero_of_mul hsymbol
    have ha (i : ι) : 1 + z i ≠ 0 := prod_ne_zero_iff.mp hprod i (mem_univ i)
    have h := (angularStationary_iff _ _ hz).mp hstat
    obtain ⟨w,hconst,hw⟩ := (stationary_iff_diagonal _ _ hz ha).mp h
    have hw0 : w ≠ 0 := by
      rw [← hconst (Classical.choice ‹Nonempty ι›)]
      exact hz _
    have hfun : z = fun _ ↦ w := funext hconst
    refine (mem_spectrum hr).mpr ⟨hx0, w, hw, ?_⟩
    rw [hfun, symbol_diagonal _ _ hw0 hw, ← pow_mul] at hval
    exact hval

end
end BinomialPowerSums.TorusSymbol
