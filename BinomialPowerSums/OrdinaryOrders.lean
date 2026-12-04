import BinomialPowerSums.OrdinaryDigitCoefficients
import BinomialPowerSums.OrdinaryDigitExpansion
import BinomialPowerSums.ReverseTransfer
import BinomialPowerSums.CompanionSolutionSpaces
import BinomialPowerSums.RecurrenceDescent

/-! # The unrestricted minimal ordinary recurrence order

Prime digit expansion of an arbitrary polynomial recurrence gives one
homogeneous residual in each degree below the exponent. Independence of
the centered binomial moments forces every such residual to vanish. Its
coefficient on the pure second axis is precisely the recurrence applied
to the deformation companion. The independent companions now give the
lower bound for the original sequence.
-/

namespace BinomialPowerSums

open Filter Finset Polynomial Companions OrdinaryDigitExpansion

/-- Every rational polynomial recurrence satisfied eventually by the ordinary
seed annihilates every admissible companion, already from the first row. -/
theorem ordinary_reverse_transfer {r m : ℕ} (hr : 0<r) (P : Fin (m+1) → ℚ[X])
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ)=0)
    (J : ℕ) (hJ : 2*J < r) (b : ℕ) :
    ∑ i, (P i).eval (b:ℚ)*ordinaryCompanion r J (b+i.val)=0 :=
  reverse_transfer_from_digit_identities hr P b (digitResidual_homogeneous P r b)
    (fun a d ha hd ↦ weighted_digit_residual_zero P hrec a b d ha hd) J hJ

private theorem ordinary_rational_germ_independent (s q : ℕ) :
    LinearIndependent ℚ (fun j : Fin q ↦
      (ordinaryCompanion (s+1) j.val : Germ (atTop : Filter ℕ) ℚ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := (ArithmeticTransfer.germ_sum_eq_zero_iff _ c).mp hc
  have h' : ∀ᶠ n : ℕ in atTop, ∑ j, (c j:ℂ)*(ordinaryCompanion (s+1) j.val n:ℂ)=0 := by
    filter_upwards [h] with n hn
    exact_mod_cast hn
  have hh := Fintype.linearIndependent_iff.mp (ordinaryCompanion_linearIndependent s q)
    (fun j ↦ (c j:ℂ)) ((ArithmeticTransfer.germ_sum_eq_zero_iff
      (fun (j:Fin q) n ↦ (ordinaryCompanion (s+1) j.val n:ℂ)) _).mpr h') i
  exact_mod_cast hh

/-- The ordinary binomial power sum Fᵣ has least shift width ⌊(r+1)/2⌋ over
ℂ(n) for every positive exponent, with a rational telescoper attaining it. -/
theorem ordinary_least_order (r : ℕ) (hr : 0<r) :
    HasLeastRecurrenceOrder (fun n ↦ (ordinary r n:ℂ)) ((r+1)/2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let r := s+1
  let q := (r+1)/2
  have lower (m : ℕ) (h : HasPolynomialRecurrence (fun n ↦ (ordinary r n:ℚ)) m) : q ≤ m := by
    obtain ⟨P,h0,_,N,hh⟩ := h
    have hrec : ∀ᶠ n : ℕ in atTop, ∑ i : Fin (m+1), (P i.val).eval (n:ℚ)*(ordinary r (n+i.val):ℚ)=0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (P i).eval (n:ℚ)*(ordinary r (n+i):ℚ)) _).trans (hh n hn)
    let Q (i : Fin (m+1)) := (P (m-i.val)).comp (X+C (-(m:ℚ)))
    have hQ : Q (Fin.last m) ≠ 0 := by simpa [Q] using (comp_X_add_C_ne_zero_iff (t := -(m:ℚ))).mpr h0
    apply CommonBasis.card_le_of_common_backward Q ⟨_,hQ⟩ (fun j : Fin q ↦ ordinaryCompanion r j.val) _ (ordinary_rational_germ_independent s q)
    intro j
    have hj : 2*j.val<r := by have := j.isLt; dsimp [q] at this; omega
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hrow := ordinary_reverse_transfer hr (fun i : Fin (m+1) ↦ P i.val) hrec _ hj k
    have he := (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (P i).eval (k:ℚ)*ordinaryCompanion r j.val (k+i)) (m+1)).symm.trans hrow
    let f (i : ℕ) := (P i).eval (k:ℚ)*ordinaryCompanion r j.val (k+i)
    calc
      ∑ i, (Q i).eval ((k+m:ℕ):ℚ)*ordinaryCompanion r j.val (k+m-i.val) =
          ∑ i : Fin (m+1), f (m-i.val) := by
        apply sum_congr rfl
        intro i _
        have hi := i.isLt
        simp [Q,f,show k+m-i.val=k+(m-i.val) by omega]
      _ = ∑ i ∈ range (m+1), f (m-i) := Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (m-i)) (m+1)
      _ = ∑ i ∈ range (m+1), f i := by simpa using sum_range_reflect f (m+1)
      _ = 0 := he
  have hupper := ordinary_order_upper_bound hr
  obtain ⟨m,hm,h⟩ := hupper
  have he : m=q := le_antisymm hm (lower m h)
  have hleast : HasLeastRecurrenceOrder (fun n ↦ (ordinary r n:ℚ)) q :=
    ⟨he ▸ h,fun m hrec ↦ lower m hrec⟩
  simpa using (leastRecurrenceOrder_rational_iff_complex (fun n ↦ (ordinary r n:ℚ)) q).mp hleast

end BinomialPowerSums
