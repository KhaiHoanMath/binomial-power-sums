import BinomialPowerSums.CompanionSolutionSpaces
import BinomialPowerSums.FactorCriterion
import BinomialPowerSums.RationalOreDivision

/-!
# Annihilators of nonzero solutions of a minimal recurrence

For each binomial family, the finite difference division argument puts every
solution of a minimal recurrence of the binomial sum in the full companion
space. The prime-congruence transfer then applies to this solution.
-/

namespace BinomialPowerSums.MinimalSolutionTransfer

open Polynomial Filter Finset FactorCriterion MinimalAnnihilator CommonBasis
open Companions CompanionSolutionSpaces

private theorem inherits_common {m d : ℕ} (P : Fin (m+1) → Polynomial ℂ)
    (M : Coefficients) {f v : ℕ → ℂ}
    (hlast : M d ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d M f)
    (hv : Vanishes d M v) (hp : SolvesBackward P f) : SolvesBackward P v := by
  let Q (i : ℕ) : Polynomial ℂ := if h : i < m+1 then P ⟨i,h⟩ else 0
  have hQ (x : ℕ → ℂ) (n : ℕ) : backwardAction m Q x n =
      ∑ i, (P i).eval (n:ℂ) * x (n-i.val) := by
    unfold backwardAction
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => by rw [show Q i.val = P i from dif_pos i.isLt])
  have hn := solves_backward_of_minimal M hlast hm hf hv m Q (by simpa only [hQ, SolvesBackward] using hp)
  simpa only [hQ, SolvesBackward] using hn

/-- Annihilator transfer for finite combinations extends to every nonzero germ in their span. -/
theorem transfer_from_span {q k : ℕ} (f : ℕ → ℂ) (u : Fin q → ℕ → ℚ)
    (Q : Fin (k+1) → RatFunc ℂ) {v : ℕ → ℂ}
    (hs : (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ
      (Set.range (fun j => ((fun n => (u j n:ℂ)) : Germ (atTop : Filter ℕ) ℂ))))
    (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) (hv : Ann Q v)
    (ht : ∀ c : Fin q → ℂ, (∃ i, c i ≠ 0) →
      Ann Q (fun n => ∑ i, c i * (u i n:ℂ)) → Ann Q f) : Ann Q f := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  have hne : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hn (by simpa [h] using hc.symm)
  have heq : Germ.ofFun (fun n => ∑ i, c i * (u i n : ℂ)) =
      (v : Germ (atTop : Filter ℕ) ℂ) := (germ_combo c u).symm.trans hc
  exact ht c hne (ann_of_eventuallyEq Q (Germ.coe_eq.mp heq).symm hv)

/-- Every complex solution germ of any least ordinary binomial-sum
recurrence lies in the complex span of its admissible companions. -/
theorem ordinary_mem_span {s d : ℕ} (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)))
    {v : ℕ → ℂ} (hv : Vanishes d M v) :
    (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ (Set.range
      (fun j : Fin (((s+1)+1)/2) =>
        ((fun n => (ordinaryCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))) := by
  obtain ⟨P,_,hu,hspan⟩ := ordinary_common_basis s
  let j0 : Fin (((s+1)+1)/2) := ⟨0,by omega⟩
  have hp : SolvesBackward (fun i => (P i).map (Rat.castHom ℂ))
      (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) := by
    simpa [j0] using solves_cast (hu j0)
  exact hspan v (inherits_common _ M hlast hm hf hv hp)

/-- Every complex solution germ of any least alternating binomial-sum
recurrence lies in the complex span of its admissible companions. -/
theorem alternating_mem_span {s d : ℕ} (hs : 0 < s) (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)))
    {v : ℕ → ℂ} (hv : Vanishes d M v) :
    (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ (Set.range
      (fun j : Fin ((s+1)/2) =>
        ((fun n => (alternatingCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))) := by
  obtain ⟨P,_,hu,hspan⟩ := alternating_common_basis s
  let j0 : Fin ((s+1)/2) := ⟨0,by omega⟩
  have hp : SolvesBackward (fun i => (P i).map (Rat.castHom ℂ))
      (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) := by
    simpa [j0] using solves_cast (hu j0)
  exact hspan v (inherits_common _ M hlast hm hf hv hp)

/-- Any rational-function annihilator of any nonzero complex solution of a
minimal recurrence of an ordinary binomial power sum annihilates the original
binomial power sum. The assertion is uniform in the positive exponent. -/
theorem ordinary {s d k : ℕ} (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)))
    {v : ℕ → ℂ} (hv : Vanishes d M v) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0)
    (Q : Fin (k+1) → RatFunc ℂ) (hQ : Ann Q v) :
    Ann Q (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) := by
  exact transfer_from_span _ _ Q (ordinary_mem_span M hlast hm hf hv) hn hQ
    (fun c hc => ordinaryCompanion_annihilator_transfer s _ c hc Q Fin.val)

/-- The corresponding assertion for normalized alternating binomial sums of
exponent at least two. -/
theorem alternating {s d k : ℕ} (hs : 0 < s) (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)))
    {v : ℕ → ℂ} (hv : Vanishes d M v) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0)
    (Q : Fin (k+1) → RatFunc ℂ) (hQ : Ann Q v) :
    Ann Q (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) := by
  exact transfer_from_span _ _ Q (alternating_mem_span hs M hlast hm hf hv) hn hQ
    (fun c hc => alternatingCompanion_annihilator_transfer s c hc Q Fin.val)

/-- A rational-function shift operator can be represented on every solution
germ by one polynomial operator of the same support. -/
theorem clear_operator {k : ℕ} (Q : Fin (k+1) → RatFunc ℂ) :
    ∃ P : Coefficients, (∀ i : Fin (k+1), P i.val ≠ 0 ↔ Q i ≠ 0) ∧
      ∀ u : ℕ → ℂ, Vanishes k P u ↔ Ann Q u := by
  obtain ⟨D,P,hD,hs,he⟩ := clear_rational_relation Q
  let ι := algebraMap ℂ[X] (RatFunc ℂ)
  have hinj := RatFunc.algebraMap_injective ℂ
  have hn : ι D ≠ 0 := (map_ne_zero_iff ι hinj).mpr hD
  refine ⟨P,fun i => ?_,fun u => (he u).symm⟩
  rw [← map_ne_zero_iff ι hinj, ← hs i]
  exact (mul_ne_zero_iff).trans (and_iff_right hn)

/-- Every rational annihilator of a sequence annihilates every solution of
its minimal recurrence. -/
theorem inherited {d k : ℕ} {f v : ℕ → ℂ} (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d M f) (hv : Vanishes d M v)
    (Q : Fin (k+1) → RatFunc ℂ) : Ann Q f → Ann Q v := by
  obtain ⟨P,_,hP⟩ := clear_operator Q
  intro hQ
  exact (hP v).mp (solution_inclusion M hlast (minimalWidth_of_least hm) hf hv k P ((hP f).mpr hQ))

/-- The annihilators over ℂ(n) agree for all nonzero solution germs. -/
theorem ordinary_ann_iff {s d k : ℕ} (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)))
    {v : ℕ → ℂ} (hv : Vanishes d M v) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0)
    (Q : Fin (k+1) → RatFunc ℂ) :
    Ann Q v ↔ Ann Q (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) :=
  ⟨ordinary M hlast hm hf hv hn Q, inherited M hlast hm hf hv Q⟩

/-- The alternating family's annihilators agree for all nonzero solution germs. -/
theorem alternating_ann_iff {s d k : ℕ} (hs : 0 < s) (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)))
    {v : ℕ → ℂ} (hv : Vanishes d M v) (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0)
    (Q : Fin (k+1) → RatFunc ℂ) :
    Ann Q v ↔ Ann Q (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) :=
  ⟨alternating hs M hlast hm hf hv hn Q, inherited M hlast hm hf hv Q⟩

/-- A positive-width operator below the stated width has a solution which
fails the stated recurrence. Every right factor must satisfy the reverse
containment of solution spaces. -/
def NoProperRightFactor (d : ℕ) (M : Coefficients) : Prop :=
  ∀ (k : ℕ), k+1 < d → ∀ Q : Fin ((k+1)+1) → RatFunc ℂ,
    Q 0 ≠ 0 → Q (Fin.last (k+1)) ≠ 0 →
      ∃ v : ℕ → ℂ, Ann Q v ∧ ¬ Vanishes d M v

private theorem noProper_of_transfer {d : ℕ} {f : ℕ → ℂ} (M : Coefficients)
    (hm : HasLeastRecurrenceOrder f d)
    (ht : ∀ {k : ℕ} {v : ℕ → ℂ}, Vanishes d M v → (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0 →
      ∀ Q : Fin (k+1) → RatFunc ℂ, Ann Q v → Ann Q f) : NoProperRightFactor d M := by
  intro k hk Q h0 hl
  obtain ⟨v,hn,hv⟩ := exists_nonzero_solution Q h0 hl
  refine ⟨v,hv,fun hM => ?_⟩
  obtain ⟨P,hP,he⟩ := clear_operator Q
  have hvan := (he f).mpr (ht hM hn Q hv)
  exact ((hP 0).mpr h0) (minimalWidth_of_least hm (k+1) hk P hvan 0 (Nat.zero_le _))

/-- No proper positive-width rational-function right factor of a minimal
ordinary binomial-sum recurrence can have its solution space contained in
that of the recurrence. -/
theorem ordinary_irreducible {s d : ℕ} (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ))) :
    NoProperRightFactor d M :=
  noProper_of_transfer M hm (fun hv hn Q => ordinary M hlast hm hf hv hn Q)

/-- The same right-factor exclusion holds for every alternating exponent at
least two. -/
theorem alternating_irreducible {s d : ℕ} (hs : 0 < s) (M : Coefficients) (hlast : M d ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) d)
    (hf : Vanishes d M (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ))) :
    NoProperRightFactor d M :=
  noProper_of_transfer M hm (fun hv hn Q => alternating hs M hlast hm hf hv hn Q)

end BinomialPowerSums.MinimalSolutionTransfer
