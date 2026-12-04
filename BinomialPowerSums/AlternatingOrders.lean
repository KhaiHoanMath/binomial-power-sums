import BinomialPowerSums.SignedReverseTransfer
import BinomialPowerSums.CompanionSolutionSpaces
import BinomialPowerSums.RecurrenceDescent

/-! # The unrestricted alternating recurrence order -/

namespace BinomialPowerSums

open Filter Finset Polynomial Companions

private theorem alternating_rational_germ_independent (s : ℕ) :
    LinearIndependent ℚ (fun j : Fin ((s+1)/2) ↦
      (alternatingCompanion (s+1) j.val : Germ (atTop : Filter ℕ) ℚ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := (ArithmeticTransfer.germ_sum_eq_zero_iff _ c).mp hc
  have h' : ∀ᶠ n : ℕ in atTop, ∑ j, (c j:ℂ)*(alternatingCompanion (s+1) j.val n:ℂ)=0 := by
    filter_upwards [h] with n hn
    exact_mod_cast hn
  have hh := Fintype.linearIndependent_iff.mp (alternatingCompanion_linearIndependent s)
    (fun j ↦ (c j:ℂ)) ((ArithmeticTransfer.germ_sum_eq_zero_iff
      (fun (j:Fin ((s+1)/2)) n ↦ (alternatingCompanion (s+1) j.val n:ℂ)) _).mpr h') i
  exact_mod_cast hh

/-- The alternating normalized sum has least shift width ⌊r/2⌋ over ℂ(n) for every
exponent r≥2, with a rational telescoper attaining that width. -/
theorem alternating_least_order {r : ℕ} (hr : 2 ≤ r) :
    HasLeastRecurrenceOrder (fun n ↦ (alternating r n:ℂ)) (r/2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let r := s+1
  let q := r/2
  have lower (m : ℕ) (h : HasPolynomialRecurrence (fun n ↦ (alternating r n:ℚ)) m) : q ≤ m := by
    obtain ⟨P,h0,_,N,hh⟩ := h
    have hrec : ∀ᶠ n : ℕ in atTop, ∑ i : Fin (m+1), (P i.val).eval (n:ℚ)*(alternating r (n+i.val):ℚ)=0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (P i).eval (n:ℚ)*(alternating r (n+i):ℚ)) _).trans (hh n hn)
    let Q (i : Fin (m+1)) := (P (m-i.val)).comp (X+C (-(m:ℚ)))
    have hQ : Q (Fin.last m) ≠ 0 := by simpa [Q] using (comp_X_add_C_ne_zero_iff (t := -(m:ℚ))).mpr h0
    apply CommonBasis.card_le_of_common_backward Q ⟨_,hQ⟩ (fun j : Fin q ↦ alternatingCompanion r j.val) _ (alternating_rational_germ_independent s)
    intro j
    have hj : 2*j.val+1<r := by have := j.isLt; dsimp [q] at this; omega
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hrow := alternating_reverse_transfer hr (fun i : Fin (m+1) ↦ P i.val) hrec _ hj k
    have he := (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (P i).eval (k:ℚ)*alternatingCompanion r j.val (k+i)) (m+1)).symm.trans hrow
    let f (i : ℕ) := (P i).eval (k:ℚ)*alternatingCompanion r j.val (k+i)
    calc
      ∑ i, (Q i).eval ((k+m:ℕ):ℚ)*alternatingCompanion r j.val (k+m-i.val) =
          ∑ i : Fin (m+1), f (m-i.val) := by
        apply sum_congr rfl
        intro i _
        have hi := i.isLt
        simp [Q,f,show k+m-i.val=k+(m-i.val) by omega]
      _ = ∑ i ∈ range (m+1), f (m-i) := Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (m-i)) (m+1)
      _ = ∑ i ∈ range (m+1), f i := by simpa using sum_range_reflect f (m+1)
      _ = 0 := he
  have hupper := alternating_order_upper_bound hr
  obtain ⟨m,hm,h⟩ := hupper
  have he : m=q := le_antisymm hm (lower m h)
  have hleast : HasLeastRecurrenceOrder (fun n ↦ (alternating r n:ℚ)) q :=
    ⟨he ▸ h,fun m hrec ↦ lower m hrec⟩
  simpa using (leastRecurrenceOrder_rational_iff_complex (fun n ↦ (alternating r n:ℚ)) q).mp hleast

end BinomialPowerSums
