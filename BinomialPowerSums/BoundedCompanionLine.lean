import BinomialPowerSums.BoundedDenominators
import BinomialPowerSums.RationalCompanionBasis
import BinomialPowerSums.CompanionSolutionSpaces

/-! # Bounded rational germs in the complex companion span -/

namespace BinomialPowerSums.CompanionBasis

open Filter Finset Companions

private theorem collapse {u : ℕ → ℚ} (T : ℕ → ℕ → ℚ) (c : ℕ → ℚ) {q : ℕ}
    (h : ∀ J < q, c J ≠ 0 →
      (∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * T j n) → J = 0)
    (m : ℕ) (hm : m ≤ q) (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range m, c j * T j n) :
    ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * T 0 n := by
  induction m with
  | zero => exact ⟨0, by simpa using hu⟩
  | succ m ih =>
    by_cases hc : c m = 0
    · apply ih (by omega)
      simpa [sum_range_succ,hc] using hu
    · obtain rfl := h m (by omega) hc hu
      exact ⟨c 0, by simpa using hu⟩

private theorem bounds_of_line (f : ℕ → ℤ) {u : ℕ → ℚ}
    (hl : ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (f n : ℚ)) :
    HasBoundedDenominators u ∧ (denominatorPrimes u).Finite ∧ GloballyBounded u := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hb : HasBoundedDenominators u := by
    apply bounded_denominators_of_tail (N := N) (B := a.den)
    intro n hn
    rw [hN n hn]
    apply Nat.le_of_dvd a.den_pos
    simpa using Rat.mul_den_dvd a (f n : ℚ)
  refine ⟨hb, finite_denominatorPrimes_of_bounded hb, a.den, 1, N,
    a.den_pos, by decide, fun n hn => ⟨a.num*f n, ?_⟩⟩
  rw [hN n hn]
  simp [← mul_assoc, Rat.den_mul_eq_num]

private theorem bounded_line {q : ℕ} (T : ℕ → ℕ → ℚ) (f : ℕ → ℤ)
    (hzero : ∀ n, T 0 n = (f n : ℚ)) (u : ℕ → ℚ)
    (hclass : ∀ J < q, ∀ (c : ℕ → ℚ), c J ≠ 0 → ∀ {N : ℕ},
      (∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * T j n) →
        (HasBoundedDenominators u ↔ J = 0) ∧ ((denominatorPrimes u).Finite ↔ J = 0) ∧
        (GloballyBounded u ↔ J = 0))
    (hi : LinearIndependent ℂ (fun j : Fin q =>
      ((fun n => (T j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))
    (hs : ((fun n => (u n : ℂ)) : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ
      (Set.range (fun j : Fin q => ((fun n => (T j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))) :
    (HasBoundedDenominators u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (f n : ℚ)) ∧
    ((denominatorPrimes u).Finite ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (f n : ℚ)) ∧
    (GloballyBounded u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (f n : ℚ)) := by
  obtain ⟨a,ha,_⟩ := rational_coordinates (fun j : Fin q => T j.val) u hi hs
  let c (j : ℕ) := if h : j < q then a ⟨j,h⟩ else 0
  have hc : ∀ᶠ n in atTop, u n = ∑ j ∈ range q, c j * T j n := by
    filter_upwards [ha] with n hn
    rwa [← Fin.sum_univ_eq_sum_range (fun j => c j * T j n), show
      (fun j : Fin q => c j.val * T j.val n) = (fun j : Fin q => a j * T j.val n) by
      funext j; simp [c, j.isLt]]
  have hforward (hh : HasBoundedDenominators u ∨ (denominatorPrimes u).Finite ∨ GloballyBounded u) :
      ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (f n : ℚ) := by
    have h := collapse T c (q := q) (fun J hJ hn hsum => by
      obtain ⟨N,hN⟩ := eventually_atTop.mp hsum
      obtain ⟨hb,hf,hg⟩ := hclass J hJ c hn hN
      exact hh.elim hb.mp (fun h => h.elim hf.mp hg.mp)) q le_rfl hc
    simpa only [hzero] using h
  exact ⟨⟨fun hb => hforward (.inl hb), fun h => (bounds_of_line f h).1⟩,
    ⟨fun hf => hforward (.inr (.inl hf)), fun h => (bounds_of_line f h).2.1⟩,
    ⟨fun hg => hforward (.inr (.inr hg)), fun h => (bounds_of_line f h).2.2⟩⟩

/-- In every finite complex ordinary companion span, the bounded rational
germs are exactly the rational multiples of the ordinary power sum. The
same line is characterized by finite denominator-prime support or global
boundedness. -/
theorem ordinary_bounded_line (s q : ℕ) (u : ℕ → ℚ)
    (hs : ((fun n => (u n : ℂ)) : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ
      (Set.range (fun j : Fin q =>
        ((fun n => (ordinaryCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))) :
    (HasBoundedDenominators u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (ordinary (s+1) n : ℚ)) ∧
    ((denominatorPrimes u).Finite ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (ordinary (s+1) n : ℚ)) ∧
    (GloballyBounded u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (ordinary (s+1) n : ℚ)) := by
  simpa only [Int.cast_natCast] using bounded_line (ordinaryCompanion (s+1))
    (fun n => (ordinary (s+1) n : ℤ)) (by simp) u
    (fun J _ c hc _ hu => ordinary_bounded_denominators_iff (s+1) J (by omega) c hc u hu)
    (ordinaryCompanion_linearIndependent s q) hs

/-- The three boundedness conditions on rational germs pick out the
normalized alternating binomial sum in its full complex companion span. -/
theorem alternating_bounded_line (s : ℕ) (u : ℕ → ℚ)
    (hs : ((fun n => (u n : ℂ)) : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ
      (Set.range (fun j : Fin ((s+1)/2) =>
        ((fun n => (alternatingCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)))) :
    (HasBoundedDenominators u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (alternating (s+1) n : ℚ)) ∧
    ((denominatorPrimes u).Finite ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (alternating (s+1) n : ℚ)) ∧
    (GloballyBounded u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * (alternating (s+1) n : ℚ)) := by
  exact bounded_line (alternatingCompanion (s+1)) (alternating (s+1)) (by simp) u
    (fun J hJ c hc _ hu => alternating_bounded_denominators_iff (s+1) J (by omega) c hc u hu)
    (alternatingCompanion_linearIndependent s) hs

/-- Three arithmetic descriptions of the rational line generated by `f`. -/
def BoundedLine (f u : ℕ → ℚ) : Prop :=
  (HasBoundedDenominators u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * f n) ∧
  ((denominatorPrimes u).Finite ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * f n) ∧
  (GloballyBounded u ↔ ∃ a : ℚ, ∀ᶠ n in atTop, u n = a * f n)

/-- A common ordinary recurrence of the stated width has a rational
companion basis, with one bounded rational direction among all its rational
solution germs. -/
theorem ordinary_rational_solution_space (s : ℕ) :
    ∃ P : Fin (((s+1)+1)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧
      (∀ j : Fin (((s+1)+1)/2), CommonBasis.SolvesBackward P (ordinaryCompanion (s+1) j.val)) ∧
      ∀ u : ℕ → ℚ, CommonBasis.SolvesBackward P u →
        (∃! c : Fin (((s+1)+1)/2) → ℚ,
            ∀ᶠ n in atTop, u n = ∑ j, c j * ordinaryCompanion (s+1) j.val n) ∧
          BoundedLine (fun n => (ordinary (s+1) n : ℚ)) u := by
  obtain ⟨P,hP,h,hs⟩ := CompanionSolutionSpaces.ordinary_common_basis s
  refine ⟨P,hP,h,fun u hu => ?_⟩
  have hspan := hs _ (CompanionSolutionSpaces.solves_cast hu)
  exact ⟨rational_coordinates _ _ (ordinaryCompanion_linearIndependent s _) hspan,
    ordinary_bounded_line s _ u hspan⟩

/-- The corresponding rational basis and three equivalent descriptions
of the bounded line for the normalized alternating recurrence. -/
theorem alternating_rational_solution_space (s : ℕ) :
    ∃ P : Fin ((s+1)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧
      (∀ j : Fin ((s+1)/2), CommonBasis.SolvesBackward P (alternatingCompanion (s+1) j.val)) ∧
      ∀ u : ℕ → ℚ, CommonBasis.SolvesBackward P u →
        (∃! c : Fin ((s+1)/2) → ℚ,
            ∀ᶠ n in atTop, u n = ∑ j, c j * alternatingCompanion (s+1) j.val n) ∧
          BoundedLine (fun n => (alternating (s+1) n : ℚ)) u := by
  obtain ⟨P,hP,h,hs⟩ := CompanionSolutionSpaces.alternating_common_basis s
  refine ⟨P,hP,h,fun u hu => ?_⟩
  have hspan := hs _ (CompanionSolutionSpaces.solves_cast hu)
  exact ⟨rational_coordinates _ _ (alternatingCompanion_linearIndependent s) hspan,
    alternating_bounded_line s u hspan⟩

end BinomialPowerSums.CompanionBasis
