import BinomialPowerSums.SeedFirstOrder
import BinomialPowerSums.InhomogeneousConsequences
import BinomialPowerSums.PrimeJetRows
import BinomialPowerSums.MiddleConstituent

/-! # Excluding first-order equations for both families of seeds

A least recurrence also annihilates the first companion whenever its
index is admissible. In the ordinary case the denominator first jumps
at the prime itself, so the full valuation two is essential. In the
alternating case the positive jump at the half-prime suffices. The sole
missing companion at exponents at least three is the alternating cubic,
where the Dixon equation already gives the exact order.
-/

namespace BinomialPowerSums.LucasRelations

open PowerSeries Filter DifferentialEquation DifferentialBound FactorCriterion OreProduct
open AperySpace CompanionJets PrimeJet Companions

private theorem least_recurrence {f : ℕ → ℂ} {d : ℕ} (hm : HasLeastRecurrenceOrder f d) :
    ∃ Q : Fin (d+1) → RatFunc ℂ, Q (Fin.last d) ≠ 0 ∧ Ann Q f := by
  obtain ⟨P,_,hd,N,h⟩ := hm.1
  refine ⟨ofPolynomial d P, ?_, (ann_ofPolynomial_iff d P f).mpr ?_⟩
  · exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  · exact eventually_atTop.mpr ⟨N,h⟩

private theorem jump_nonzero {M : ℕ → ℕ} {k : ℕ} {u : ℕ → ℚ}
    (hm : Tendsto M atTop atTop) (hj : Jump M k (mk u)) :
    ¬∀ᶠ n in atTop, u n = 0 := by
  intro he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hj.and (hm.eventually he))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes N
  obtain ⟨h₁,h₂⟩ := hN p hp
  have h := (h₁ hprime).2
  change u (M p) = 0 at h₂
  simp [h₂,denExponent] at h

private theorem ordinary_first_transfer (s : ℕ) :
    RationalOutputTransfer (mk fun n ↦ (ordinary (s+3) n : ℚ)) (mk (ordinaryCompanion (s+3) 1)) := by
  let f := Label.ordinary s
  let j : Fin f.width := ⟨1,by simp only [f,Label.width]; omega⟩
  have hm := ordinary_least_order (s+3) (by omega)
  obtain ⟨Q,hl,hf⟩ := least_recurrence hm
  have hj := (companion_row f j).jump Nat.one_pos
  have hu := (ordinary_minimal_solution_iff (s := s+2) Q hl hm hf (f.companion j)).mpr
    (f.companion_mem j)
  exact ordinary_rationalOutput_transfer (by omega) Q hl hm hf (f.companion j) hu
    (jump_nonzero (tendsto_front f) hj)

private theorem alternating_first_transfer (s : ℕ) (hs : 0 < s) :
    RationalOutputTransfer (mk fun n ↦ (alternating (s+3) n : ℚ))
      (mk (alternatingCompanion (s+3) 1)) := by
  let f := Label.alternating s
  let j : Fin f.width := ⟨1,by simp only [f,Label.width]; omega⟩
  have hm := alternating_least_order (r := s+3) (by omega)
  obtain ⟨Q,hl,hf⟩ := least_recurrence hm
  have hj := (companion_row f j).jump Nat.one_pos
  have hu := (alternating_minimal_solution_iff (s+1) Q hl hm hf (f.companion j)).mpr
    (f.companion_mem j)
  exact alternating_rationalOutput_transfer (by omega) Q hl hm hf (f.companion j) hu
    (jump_nonzero (tendsto_front f) hj)

/-- The first ordinary companion has valuation jump exactly two at `p`.
The extra unit beyond one survives taking a derivative in characteristic `p`. -/
theorem ordinary_first_jump (s : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (∀ i < p, denExponent p (ordinaryCompanion (s+3) 1 i) = 0) ∧
      denExponent p (ordinaryCompanion (s+3) 1 p) = 2 := by
  let f := Label.ordinary s
  let j : Fin f.width := ⟨1,by simp only [f,Label.width]; omega⟩
  have hj := (companion_row f j).jump Nat.one_pos
  let B := 2 * ((s+2)+2*1).choose (s+2)
  have hb : 0 < B := Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  filter_upwards [hj, eventually_gt_atTop B] with p hp hg pp
  have hgood : ¬ p ∣ B := fun hd ↦ hg.not_ge (Nat.le_of_dvd hb hd)
  constructor
  · intro i hi
    have h := (hp pp).1 i hi
    rw [coeff_mk] at h
    exact h
  · simpa using ordinaryCompanion_primePower_exponent pp (s+2) 1 1 hgood

/-- For alternating sums of exponent at least four the first jump occurs
strictly before `p`. -/
theorem alternating_first_jump (s : ℕ) (hs : 0 < s) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (∀ i < (p+1)/2, denExponent p (alternatingCompanion (s+3) 1 i) = 0) ∧
      0 < denExponent p (alternatingCompanion (s+3) 1 ((p+1)/2)) := by
  let f := Label.alternating s
  let j : Fin f.width := ⟨1,by simp only [f,Label.width]; omega⟩
  have hj := (companion_row f j).jump Nat.one_pos
  filter_upwards [hj] with p hp pp
  have h := hp pp
  simp only [coeff_mk] at h
  exact h

/-- No first-order rational differential equation annihilates the ordinary seed. -/
theorem ordinary_no_order_one {r : ℕ} (hr : 3 ≤ r) :
    ¬ HasRationalOrderAtMost 1 (mk fun n ↦ (ordinary r n : ℚ)) := by
  obtain ⟨s,rfl⟩ := (show ∃ s, r = s+3 from ⟨r-3,by omega⟩)
  refine no_order_one _ _ (by simp) ?_ ?_ (ordinary_first_transfer s)
  · intro n
    exact ⟨ordinary (s+3) n,by simp⟩
  · filter_upwards [ordinary_first_jump s] with p hp pp
    refine ⟨p,pp.pos,le_rfl,?_,?_⟩
    · simp only [coeff_mk]
      exact (hp pp).1
    · simp [(hp pp).2]

/-- The corresponding exclusion for the normalized alternating seed. -/
theorem alternating_no_order_one {r : ℕ} (hr : 3 ≤ r) :
    ¬ HasRationalOrderAtMost 1 (mk fun n ↦ (alternating r n : ℚ)) := by
  obtain ⟨s,rfl⟩ := (show ∃ s, r = s+3 from ⟨r-3,by omega⟩)
  by_cases hs : s = 0
  · subst s
    exact fun h ↦ (show ¬ 2 ≤ 1 by decide) (DixonElliptic.least_rational_order_two.2 h)
  refine no_order_one _ _ (by simp) ?_ ?_ (alternating_first_transfer s (by omega))
  · intro n
    exact ⟨alternating (s+3) n,by simp⟩
  · filter_upwards [alternating_first_jump s (by omega)] with p hp pp
    have h := pp.one_lt
    refine ⟨(p+1)/2,by omega,by omega,?_,?_⟩
    · simp only [coeff_mk]
      exact (hp pp).1
    · rw [if_neg (by omega),coeff_mk]
      exact (hp pp).2

/-- Rational descent excludes complex first-order equations as well. -/
theorem ordinary_no_complex_order_one {r : ℕ} (hr : 3 ≤ r) :
    ¬ HasComplexOrderAtMost 1 (mk fun n ↦ (ordinary r n : ℚ)) :=
  fun h ↦ ordinary_no_order_one hr ((hasComplexOrderAtMost_iff ..).mp h)

theorem alternating_no_complex_order_one {r : ℕ} (hr : 3 ≤ r) :
    ¬ HasComplexOrderAtMost 1 (mk fun n ↦ (alternating r n : ℚ)) :=
  fun h ↦ alternating_no_order_one hr ((hasComplexOrderAtMost_iff ..).mp h)

end BinomialPowerSums.LucasRelations
