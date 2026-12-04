import Std

/-!
# Initial values for a finite recurrence

A normalized recurrence of width `d` gives the value at `n + d` as a
function of the preceding block of length `d`. The coefficients may depend on
`n`. A solution on a nonsingular tail is uniquely determined by its initial
block. If the corresponding transitions are also bijective, every eventual
solution agrees eventually with a unique solution on the entire tail.

These are the initial-value arguments used in the corollary to the manuscript's
transfer proposition. All statements are valid for arbitrary value types.
The first index of a chosen nonsingular tail is numbered zero here.
-/

namespace BinomialPowerSums.Recurrence

universe u

variable {K : Type u} {d : Nat}

/-- A block of `d` consecutive values, in increasing index order. -/
def window (v : Nat → K) (n : Nat) : Fin d → K := fun i => v (n + i.val)

/-- A normalized recurrence solved forward from the preceding block. -/
abbrev Rule (K : Type u) (d : Nat) := Nat → (Fin d → K) → K

/-- The recurrence holds at every index of the chosen tail. -/
def Solves (R : Rule K d) (v : Nat → K) : Prop :=
  ∀ n, v (n + d) = R n (window v n)

/-- Extend arbitrary initial values by the recurrence. -/
def extend (R : Rule K d) (a : Fin d → K) (n : Nat) : K :=
  if h : n < d then a ⟨n, h⟩
  else R (n - d) (fun i => extend R a (n - d + i.val))
termination_by n
decreasing_by have := i.isLt; omega

theorem extend_initial (R : Rule K d) (a : Fin d → K) (i : Fin d) :
    extend R a i.val = a i := by
  rw [extend]
  simp only [i.isLt, dite_true]

theorem extend_solves (R : Rule K d) (a : Fin d → K) :
    Solves R (extend R a) := by
  intro n
  have h : ¬ n + d < d := by omega
  rw [extend, dif_neg h, Nat.add_sub_cancel]
  rfl

/-- Evaluation on the first block distinguishes all solutions. -/
theorem eq_of_initial (R : Rule K d) {v w : Nat → K}
    (hv : Solves R v) (hw : Solves R w)
    (h : ∀ i : Fin d, v i.val = w i.val) : v = w := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < d
    · exact h ⟨n, hn⟩
    · have hnd : n - d + d = n := by omega
      calc
        v n = R (n-d) (window v (n-d)) := by
          simpa only [hnd] using hv (n-d)
        _ = R (n-d) (window w (n-d)) := by
          apply congrArg (R (n-d))
          funext i
          exact ih (n-d+i.val) (by have := i.isLt; omega)
        _ = w n := by simpa only [hnd] using (hw (n-d)).symm

/-- Prescribing a block of length `d` gives exactly one solution. -/
theorem initial_value (R : Rule K d) (a : Fin d → K) :
    ∃ v : Nat → K, (Solves R v ∧ ∀ i : Fin d, v i.val = a i) ∧
      ∀ w : Nat → K, (Solves R w ∧ ∀ i : Fin d, w i.val = a i) → w = v := by
  refine ⟨extend R a, ⟨extend_solves R a, extend_initial R a⟩, ?_⟩
  intro w hw
  exact eq_of_initial R hw.1 (extend_solves R a)
    (fun i => (hw.2 i).trans (extend_initial R a i).symm)

/-- Move a block forward one step by dropping its first entry and adjoining
the value predicted by the recurrence. -/
def step (R : Rule K d) (n : Nat) (a : Fin d → K) (i : Fin d) : K :=
  if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else R n a

theorem window_step (R : Rule K d) {v : Nat → K} {n : Nat}
    (h : v (n+d) = R n (window v n)) :
    window (d := d) v (n+1) = step R n (window v n) := by
  funext i
  unfold step window
  by_cases hi : i.val + 1 < d
  · rw [dif_pos hi]
    apply congrArg v
    change n + 1 + i.val = n + (i.val + 1)
    omega
  · rw [dif_neg hi]
    have hi' : n + 1 + i.val = n+d := by have := i.isLt; omega
    rw [hi']
    exact h

/-- The state reached at time `n` from the initial block `a`. -/
def evolve (R : Rule K d) (a : Fin d → K) : Nat → (Fin d → K)
  | 0 => a
  | n+1 => step R n (evolve R a n)

theorem evolve_eq_window (R : Rule K d) (a : Fin d → K) (n : Nat) :
    evolve R a n = window (extend R a) n := by
  induction n with
  | zero =>
    funext i
    simpa [evolve, window] using (extend_initial R a i).symm
  | succ n ih =>
    simpa only [evolve, ih] using (window_step R (extend_solves R a n)).symm

/-- Each nonsingular transition can be uniquely inverted. For a linear
recurrence over a field this is the nonvanishing of the trailing coefficient,
after the leading coefficient has been normalized. -/
def Reversible (R : Rule K d) : Prop :=
  ∀ n b, ∃ a, step R n a = b ∧ ∀ c, step R n c = b → c = a

theorem reversible_step_injective (R : Rule K d) (hR : Reversible R)
    (n : Nat) {a b : Fin d → K} (h : step R n a = step R n b) : a = b := by
  obtain ⟨c, _, hc⟩ := hR n (step R n b)
  exact (hc a h).trans (hc b rfl).symm

/-- Inverting `n` transitions uniquely recovers the initial block. -/
theorem reversible_evolve (R : Rule K d) (hR : Reversible R) (n : Nat)
    (b : Fin d → K) :
    ∃ a, evolve R a n = b ∧ ∀ c, evolve R c n = b → c = a := by
  induction n generalizing b with
  | zero =>
    exact ⟨b, rfl, fun _ h => h⟩
  | succ n ih =>
    obtain ⟨s, hs, hs_unique⟩ := hR n b
    obtain ⟨a, ha, ha_unique⟩ := ih s
    refine ⟨a, ?_, ?_⟩
    · simpa only [evolve, ha] using hs
    · intro c hc
      exact ha_unique c (hs_unique (evolve R c n) hc)

/-- Germ equality on the natural numbers. -/
def SameGerm (v w : Nat → K) : Prop := ∃ N, ∀ n, N ≤ n → v n = w n

/-- The recurrence holds from some index onward. -/
def EventuallySolves (R : Rule K d) (v : Nat → K) : Prop :=
  ∃ N, ∀ n, N ≤ n → v (n+d) = R n (window v n)

private theorem eq_after_window (R : Rule K d) {v w : Nat → K}
    (N : Nat) (hv : ∀ n, N ≤ n → v (n+d) = R n (window v n))
    (hw : ∀ n, N ≤ n → w (n+d) = R n (window w n))
    (h : window (d := d) v N = window w N) :
    ∀ n, N ≤ n → v n = w n := by
  have ht : (fun t => v (N+t)) = (fun t => w (N+t)) := by
    apply eq_of_initial (fun k => R (N+k))
    · intro n
      change v (N+(n+d)) = R (N+n) (window (fun t => v (N+t)) n)
      rw [← Nat.add_assoc, hv (N+n) (by omega)]
      apply congrArg (R (N+n))
      funext i
      exact congrArg v (Nat.add_assoc N n i.val)
    · intro n
      change w (N+(n+d)) = R (N+n) (window (fun t => w (N+t)) n)
      rw [← Nat.add_assoc, hw (N+n) (by omega)]
      apply congrArg (R (N+n))
      funext i
      exact congrArg w (Nat.add_assoc N n i.val)
    · intro i
      exact congrFun h i
  intro n hn
  have ht' := congrFun ht (n - N)
  simpa only [show N + (n-N) = n by omega] using ht'

private theorem window_initial (v : Nat → K) (R : Rule K d)
    (hv : Solves R v) (n : Nat) :
    evolve R (window v 0) n = window v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [evolve, ih] using (window_step R (hv n)).symm

/-- The restriction from actual to eventual solutions is injective. -/
theorem eq_of_sameGerm (R : Rule K d) (hR : Reversible R)
    {v w : Nat → K} (hv : Solves R v) (hw : Solves R w)
    (h : SameGerm v w) : v = w := by
  obtain ⟨N, hN⟩ := h
  have hb : window (d := d) v N = window w N := by
    funext i
    exact hN (N+i.val) (by omega)
  obtain ⟨a, _, ha⟩ := reversible_evolve R hR N (window w N)
  have hv0 := ha (window v 0) ((window_initial v R hv N).trans hb)
  have hw0 := ha (window w 0) (window_initial w R hw N)
  apply eq_of_initial R hv hw
  intro i
  simpa [window] using congrFun (hv0.trans hw0.symm) i

/-- Every eventual solution has a unique exact representative on the entire
nonsingular tail. -/
theorem germ_representative (R : Rule K d) (hR : Reversible R)
    {v : Nat → K} (hv : EventuallySolves R v) :
    ∃ u : Nat → K, (Solves R u ∧ SameGerm u v) ∧
      ∀ w : Nat → K, (Solves R w ∧ SameGerm w v) → w = u := by
  obtain ⟨N, hN⟩ := hv
  obtain ⟨a, ha, _⟩ := reversible_evolve R hR N (window v N)
  have h : window (extend R a) N = window v N :=
    (evolve_eq_window R a N).symm.trans ha
  have htail := eq_after_window R N (fun n _ => extend_solves R a n) hN h
  refine ⟨extend R a, ⟨extend_solves R a, N, htail⟩, ?_⟩
  rintro w ⟨hw, M, hM⟩
  apply eq_of_sameGerm R hR hw (extend_solves R a)
  refine ⟨max M N, fun n hn => ?_⟩
  exact (hM n (by omega)).trans (htail n (by omega)).symm

end BinomialPowerSums.Recurrence
