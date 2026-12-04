import BinomialPowerSums.FactorCriterion
import BinomialPowerSums.RecurrenceTrimming

/-! # Inclusion of solution spaces for a minimal annihilator

Polynomial pseudo-division eliminates the highest shift by a translate of the minimal
relation. This gives the inclusion on sequence germs even before the order of the
minimal operator has been determined.
-/

namespace BinomialPowerSums.MinimalAnnihilator

open Polynomial Filter Finset
noncomputable section

abbrev Coefficients := ℕ → ℂ[X]

def action (k : ℕ) (P : Coefficients) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), (P i).eval (n:ℂ) * v (n+i)

def Vanishes (k : ℕ) (P : Coefficients) (v : ℕ → ℂ) : Prop :=
  ∀ᶠ n in atTop, action k P v n = 0

/-- Independence of all shorter initial shift windows. -/
def MinimalWidth (d : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ k < d, ∀ P, Vanishes k P f → ∀ i ≤ k, P i = 0

def translated (P : Coefficients) (t i : ℕ) : ℂ[X] :=
  if t ≤ i then (P (i-t)).comp (X+C (t:ℂ)) else 0

theorem action_translated (P : Coefficients) (d t : ℕ) (v : ℕ → ℂ) (n : ℕ) :
    action (t+d) (translated P t) v n = action d P v (n+t) := by
  unfold action
  rw [show t+d+1=t+(d+1) by omega, sum_range_add]
  have hz : ∑ i ∈ range t, (translated P t i).eval (n:ℂ) * v (n+i) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [translated, Nat.not_le.mpr (mem_range.mp hi)]
  rw [hz, zero_add]
  apply sum_congr rfl
  intro i _
  simp [translated, Nat.add_assoc]

theorem action_remainder (P Q : Coefficients) (a b : ℂ[X]) (k : ℕ) (v : ℕ → ℂ)
    (n : ℕ) : action k (fun i ↦ a * P i - b * Q i) v n =
      a.eval (n:ℂ) * action k P v n - b.eval (n:ℂ) * action k Q v n := by
  simp only [action, eval_sub, eval_mul, sub_mul, mul_assoc, mul_sum, sum_sub_distrib]

theorem action_drop (Q : Coefficients) (k : ℕ) (v : ℕ → ℂ) (n : ℕ)
    (h : Q (k+1)=0) : action (k+1) Q v n = action k Q v n := by
  simp [action, sum_range_succ (n:=k+1), h]

/-- Every annihilator of the original sequence vanishes on every solution of
its minimal relation. The hypotheses quantify over polynomial coefficients
and allow arbitrary finite exceptional sets. -/
theorem solution_inclusion {f v : ℕ → ℂ} {d : ℕ} (M : Coefficients)
    (hlast : M d ≠ 0) (hm : MinimalWidth d f) (hf : Vanishes d M f)
    (hv : Vanishes d M v) (k : ℕ) (P : Coefficients) (hP : Vanishes k P f) :
    Vanishes k P v := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hkd : k < d
    · have hz := hm k hkd P hP
      filter_upwards with n
      apply sum_eq_zero
      intro i hi
      simp [hz i (by have := mem_range.mp hi; omega)]
    let t := k-d
    have htd : t+d = k := Nat.sub_add_cancel (by omega)
    let Q := translated M t
    let a := (M d).comp (X+C (t:ℂ))
    have hQk : Q k = a := by
      dsimp [Q, translated, a]
      rw [if_pos (by omega), show k-t=d by omega]
    have ha : a ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hlast
    have hQ (u : ℕ → ℂ) (hu : Vanishes d M u) : Vanishes k Q u := by
      obtain ⟨N,hN⟩ := eventually_atTop.mp hu
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [← htd, action_translated]
      exact hN (n+t) (by omega)
    let R : Coefficients := fun i ↦ a * P i - P k * Q i
    have hRk : R k = 0 := by simp [R, hQk, mul_comm]
    have hR : Vanishes k R f := by
      filter_upwards [hP,hQ f hf] with n hp hq
      rw [action_remainder, hp, hq, mul_zero, mul_zero, sub_self]
    have hRv : Vanishes k R v := by
      cases k with
      | zero =>
        filter_upwards with n
        simp [action, hRk]
      | succ j =>
        have hdrop : Vanishes j R f :=
          hR.mono (fun n hn ↦ (action_drop R j f n hRk).symm.trans hn)
        exact (ih j (by omega) R hdrop).mono (fun n hn ↦ (action_drop R j v n hRk).trans hn)
    filter_upwards [hRv,hQ v hv,ArithmeticTransfer.eventually_eval_ne_zero ha] with n hr hq hn
    rw [action_remainder, hq, mul_zero, sub_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hn

/-- Forward and backward presentations of the same polynomial operator differ
by translation of the evaluation point and reversal of the shifts. -/
def forward (k : ℕ) (Q : Coefficients) (i : ℕ) : ℂ[X] :=
  (Q (k-i)).comp (X+C (k:ℂ))

def backwardAction (k : ℕ) (Q : Coefficients) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), (Q i).eval (n:ℂ) * u (n-i)

theorem backward_eq_forward (k : ℕ) (Q : Coefficients) (u : ℕ → ℂ) (n : ℕ) :
    backwardAction k Q u (n+k) = action k (forward k Q) u n := by
  unfold backwardAction action
  rw [← sum_range_reflect (fun j ↦ (Q j).eval ((n+k:ℕ):ℂ) * u (n+k-j)) (k+1)]
  apply sum_congr rfl
  intro i hi
  have hik := mem_range.mp hi
  simp [forward, show n+k-(k-i)=n+i by omega]

theorem backward_iff_forward (k : ℕ) (Q : Coefficients) (u : ℕ → ℂ) :
    (∀ᶠ n in atTop, backwardAction k Q u n = 0) ↔ Vanishes k (forward k Q) u := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← backward_eq_forward]
    exact hN (n+k) (by omega)
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (N+k)] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
    rw [backward_eq_forward]
    exact hN j (by omega)

/-- The usual endpoint-nonzero definition of least recurrence order implies
linear independence over the rational functions of every shorter window. -/
theorem minimalWidth_of_least {f : ℕ → ℂ} {d : ℕ} (h : HasLeastRecurrenceOrder f d) :
    MinimalWidth d f := by
  intro k hk P hv i hi
  by_contra hne
  let Q (a : ℕ) := (P (k-a)).comp (X+C (-(k:ℂ)))
  have hQ (a : ℕ) (ha : a ≤ k) : forward k Q a = P a := by
    simp [forward,Q,show k-(k-a)=a by omega,comp_assoc]
  have hf : Vanishes k (forward k Q) f := hv.mono fun n hn ↦ by
    rw [← hn]
    apply sum_congr rfl
    intro a ha
    rw [hQ a (by have := mem_range.mp ha; omega)]
  have hb := (backward_iff_forward k Q f).mpr hf
  have hq : Q (k-i) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr (by simpa [show k-(k-i)=i by omega] using hne)
  obtain ⟨b,hb',hr⟩ := trim_backward f (fun a : Fin (k+1) ↦ Q a.val)
    ⟨⟨k-i,by omega⟩,hq⟩ (by
      filter_upwards [hb] with n hn
      exact (Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ (Q a).eval (n:ℂ)*f (n-a)) (k+1)).trans hn)
  have := h.2 hr
  omega

/-- A solution of a least-order annihilator of the seed solves every given
common backward recurrence of that seed. -/
theorem solves_backward_of_minimal {f v : ℕ → ℂ} {d : ℕ} (M : Coefficients)
    (hlast : M d ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d M f)
    (hv : Vanishes d M v) (k : ℕ) (Q : Coefficients)
    (hq : ∀ᶠ n in atTop, backwardAction k Q f n = 0) :
    ∀ᶠ n in atTop, backwardAction k Q v n = 0 :=
  (backward_iff_forward k Q v).mpr
    (solution_inclusion M hlast (minimalWidth_of_least hm) hf hv k _ ((backward_iff_forward k Q f).mp hq))

end
end BinomialPowerSums.MinimalAnnihilator
