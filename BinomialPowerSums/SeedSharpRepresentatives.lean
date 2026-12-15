import BinomialPowerSums.SeedSharpTaylor

/-!
# Exact orders for every rational representative

A single least recurrence with complex rational-function coefficients
may be chosen arbitrarily. The exact expansion records the polynomial
of finite changes, including all exceptional indices. The order jump is
determined by this polynomial and the last nonzero companion coefficient.
-/

namespace BinomialPowerSums.SeedSharp

open DifferentialBound DifferentialEquation Polynomial Companions FactorCriterion Filter
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def Canonical {q : ℕ} (p : (Fin q → ℚ) × ℚ[X]) (b : ℕ) : Prop :=
  p.2 = 0 ∧ ∀ j, p.1 j ≠ 0 → j.val ≤ b

theorem canonical_iff {q : ℕ} {p : (Fin q → ℚ) × ℚ[X]} {J : Fin q}
    (hJ : p.1 J ≠ 0) (hm : ∀ j, p.1 j ≠ 0 → j.val ≤ J.val) (b : ℕ) :
    Canonical p b ↔ p.2 = 0 ∧ J.val ≤ b :=
  ⟨fun h => ⟨h.1,h.2 J hJ⟩,fun h => ⟨h.1,fun j hj => (hm j hj).trans h.2⟩⟩

theorem output_criterion {q m b : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    {f : Series} {L : Fin (m+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula f (PowerSeries.mk u) m L z)
    (hs : SeedSolutionSpan A L b) (hu : ∃! p, ExactExpansion A u p)
    {p : (Fin q → ℚ) × ℚ[X]} (hp : ExactExpansion A u p) :
    z = 0 ↔ Canonical p b := by
  constructor
  · intro hz
    obtain ⟨c,hc,he⟩ := (hs u).mp (h.homogeneous hz).2
    have hpc : p = (c,0) := hu.unique hp (by intro n; simpa using he n)
    rw [hpc]
    exact ⟨rfl,hc⟩
  · rintro ⟨h0,hb⟩
    have he : operatorValue L (PowerSeries.mk u) = 0 := by
      apply (hs u).mpr
      exact ⟨p.1,hb,fun n => by simpa [h0] using hp n⟩
    exact (map_eq_zero_iff _ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).mp
      (h.residual.symm.trans he)

/-- Includes existence and uniqueness of the complete expansion.
The same seed operator gives the rational output on the representative. -/
def RepresentativeResult {q : ℕ} (A : Fin q → ℕ → ℚ) (u : ℕ → ℚ)
    (f : Series) (m b : ℕ) : Prop :=
  (∃! p, ExactExpansion A u p) ∧
  ∃ (L : Fin (m+1) → RatFunc ℚ) (z : RatFunc ℚ),
    InhomogeneousFormula f (PowerSeries.mk u) m L z ∧
    ∀ p, ExactExpansion A u p →
      (z = 0 ↔ Canonical p b) ∧
      IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)}
        (if Canonical p b then m else m+1) ∧
      IsLeast {k | HasComplexOrderAtMost k (PowerSeries.mk u)}
        (if Canonical p b then m else m+1)

theorem representative_result {q m b : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    {f : Series} {L : Fin (m+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula f (PowerSeries.mk u) m L z)
    (hs : SeedSolutionSpan A L b) (hu : ∃! p, ExactExpansion A u p) :
    RepresentativeResult A u f m b := by
  refine ⟨hu,L,z,h,?_⟩
  intro p hp
  have iff0 := output_criterion h hs hu hp
  refine ⟨iff0,?_⟩
  rw [least_complex_order_iff,and_self]
  split_ifs with hc
  · exact (h.homogeneous (iff0.mpr hc)).1
  · exact (h.inhomogeneous (mt iff0.mp hc)).1

/-- The ordinary order dichotomy for every nonzero rational recurrence germ. -/
theorem ordinary_representative {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (ordinary r n : ℂ)) d)
    (hf : Ann Q (fun n => (ordinary r n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RepresentativeResult (fun j : Fin ((r+1)/2) => ordinaryCompanion r j.val)
      u (primary r) ((r+1)^2/8) ((r-2)/4) := by
  obtain ⟨m,L,z,h⟩ := ordinary_inhomogeneous_formula hr Q hl hm hf u hu hn
  have he := h.seedOrder.unique (ordinary_least r hr)
  have hs := ordinary_seedSolutionSpan hr L
    ⟨_,h.seedMonic.trans_ne one_ne_zero⟩ h.seedEquation he
  rw [← he]
  exact representative_result h hs (ordinary_exactExpansion hr Q hl hm hf u hu)

/-- The alternating order dichotomy for every nonzero rational recurrence germ. -/
theorem alternating_representative {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating r n : ℂ)) d)
    (hf : Ann Q (fun n => (alternating r n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RepresentativeResult (fun j : Fin (r/2) => alternatingCompanion r j.val)
      u (signedPrimary r) (r^2/4) ((r-2)/4) := by
  obtain ⟨m,L,z,h⟩ := alternating_inhomogeneous_formula hr Q hl hm hf u hu hn
  have he := h.seedOrder.unique (alternating_least r hr)
  have hs := alternating_seedSolutionSpan hr L
    ⟨_,h.seedMonic.trans_ne one_ne_zero⟩ h.seedEquation he
  rw [← he]
  exact representative_result h hs (alternating_exactExpansion hr Q hl hm hf u hu)

end
end BinomialPowerSums.SeedSharp
