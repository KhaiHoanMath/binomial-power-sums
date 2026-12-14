import BinomialPowerSums.MixedVariableFamilies
import BinomialPowerSums.MixedVariableSeptic
import BinomialPowerSums.MixedVariableSepticExtension

/-! # Explicit contracts for the prescribed mixed theorems

These separately written conclusions name the actual ordinary and
normalized alternating companion generating series. They check the
manuscript's canonical companion ranges, the distinct-exponent
conditions, the coefficient field, and the order of cutoff quantifiers.
Every statement is proved from a public endpoint; there are no challenge
axioms or omitted proof bodies. This is a Lean statement audit, not a
claim that an external comparator has been run.

One positive companion is selected at each distinct exponent within
each sign. The ordinary family may be infinite. No distinctness between
an ordinary exponent and an alternating exponent is required.
-/

namespace BinomialPowerSums.Verification.PrescribedStatements
open PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Exact seven-exponent contract over every derivative of every seed. -/
theorem exact_mixed {ι : Type*} {n : ℕ}
    (hn : n ≤ 7)
    (r : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hrDistinct : Function.Injective r)
    (j : ι → ℕ) (hj : ∀ i,0 < j i ∧ j i < (r i+1)/2)
    (e : Fin n → ℕ) (heDistinct : Function.Injective e)
    (k : Fin n → ℕ) (hk : ∀ i,0 < k i ∧ k i < e i/2) :
    AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
      (Sum.elim
        (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun i ↦ series (ordinaryCompanion (r i) (j i)))) := by
  exact Coincident.MixedVariable.actual_at_most_seven hn r j hr hrDistinct
    (fun i ↦ (hj i).1) e heDistinct k (fun i ↦ (hk i).1) (fun i ↦ (hk i).2)

/-- Exact contract after retaining all seed values over `ℂ(z)`. -/
theorem exact_mixed_with_seeds {ι : Type*} {n : ℕ}
    (hn : n ≤ 7)
    (r : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hrDistinct : Function.Injective r)
    (j : ι → ℕ) (hj : ∀ i,0 < j i ∧ j i < (r i+1)/2)
    (e : Fin n → ℕ) (heDistinct : Function.Injective e)
    (k : Fin n → ℕ) (hk : ∀ i,0 < k i ∧ k i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim
        (Sum.elim
          (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun i ↦ series (ordinaryCompanion (r i) (j i))))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  exact Coincident.MixedVariable.actual_at_most_seven_with_seeds hn r j hr hrDistinct
    (fun i ↦ (hj i).1) e heDistinct k (fun i ↦ (hk i).1) (fun i ↦ (hk i).2)

universe u

/-- The cutoff precedes every ordinary family, every alternating
exponent choice, and both independently chosen companion-index families. -/
theorem uniform_mixed (n : ℕ) :
    ∃ N : ℕ,∀ {ι : Type u} (r : ι → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r →
      ∀ j : ι → ℕ,(∀ i,0 < j i ∧ j i < (r i+1)/2) →
      ∀ e : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
      ∀ k : Fin n → ℕ,(∀ i,0 < k i ∧ k i < e i/2) →
      AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
        (Sum.elim
          (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun i ↦ series (ordinaryCompanion (r i) (j i)))) := by
  obtain ⟨N,hN⟩ := Coincident.MixedVariable.uniform_prescribed.{u} n
  refine ⟨N,fun {ι} r hr hrDistinct j hj e heDistinct hE k hk ↦ ?_⟩
  exact hN r j hr hrDistinct (fun i ↦ (hj i).1) e heDistinct hE k
    (fun i ↦ (hk i).1) (fun i ↦ (hk i).2)

/-- The same uniform contract includes every ordinary and alternating
seed value over the original rational-function field. -/
theorem uniform_mixed_with_seeds (n : ℕ) :
    ∃ N : ℕ,∀ {ι : Type u} (r : ι → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r →
      ∀ j : ι → ℕ,(∀ i,0 < j i ∧ j i < (r i+1)/2) →
      ∀ e : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
      ∀ k : Fin n → ℕ,(∀ i,0 < k i ∧ k i < e i/2) →
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim
          (Sum.elim
            (fun i ↦ series (alternatingCompanion (e i) (k i)))
            (fun i ↦ series (ordinaryCompanion (r i) (j i))))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨N,hN⟩ := Coincident.MixedVariable.uniform_prescribed_with_seeds.{u} n
  refine ⟨N,fun {ι} r hr hrDistinct j hj e heDistinct hE k hk ↦ ?_⟩
  exact hN r j hr hrDistinct (fun i ↦ (hj i).1) e heDistinct hE k
    (fun i ↦ (hk i).1) (fun i ↦ (hk i).2)

/-- Seven fixed signed exponents receive no largeness condition. The
cutoff for an arbitrary finite signed tail is uniform over the complete
ordinary family and all companion-index assignments on both signs. -/
theorem seven_core_uniform_tail
    (e : Fin 7 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ {ι : Type u} (r : ι → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r →
      ∀ j : ι → ℕ,(∀ i,0 < j i ∧ j i < (r i+1)/2) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      ∀ k : Fin 7 ⊕ Fin n → ℕ,(∀ i,0 < k i ∧ k i < Sum.elim e t i/2) →
      AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
        (Sum.elim
          (fun i ↦ series (alternatingCompanion (Sum.elim e t i) (k i)))
          (fun i ↦ series (ordinaryCompanion (r i) (j i)))) := by
  obtain ⟨N,hN⟩ := Coincident.MixedVariable.actual_septuple_uniform_tail.{u} e he hmin n
  refine ⟨N,fun {ι} r hr hrDistinct j hj t ht hT k hk ↦ ?_⟩
  exact hN r j hr hrDistinct (fun i ↦ (hj i).1) t ht hT k
    (fun i ↦ (hk i).1) (fun i ↦ (hk i).2)

/-- The seven-core and uniform-tail contract retains all seed values. -/
theorem seven_core_uniform_tail_with_seeds
    (e : Fin 7 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0) (n : ℕ) :
    ∃ N : ℕ,∀ {ι : Type u} (r : ι → ℕ),
      (∀ i,5 ≤ r i) → Function.Injective r →
      ∀ j : ι → ℕ,(∀ i,0 < j i ∧ j i < (r i+1)/2) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      ∀ k : Fin 7 ⊕ Fin n → ℕ,(∀ i,0 < k i ∧ k i < Sum.elim e t i/2) →
      AlgebraicIndependent (RatFunc ℂ)
        (Sum.elim
          (Sum.elim
            (fun i ↦ series (alternatingCompanion (Sum.elim e t i) (k i)))
            (fun i ↦ series (ordinaryCompanion (r i) (j i))))
          (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨N,hN⟩ :=
    Coincident.MixedVariable.actual_septuple_uniform_tail_with_seeds.{u} e he hmin n
  refine ⟨N,fun {ι} r hr hrDistinct j hj t ht hT k hk ↦ ?_⟩
  exact hN r j hr hrDistinct (fun i ↦ (hj i).1) t ht hT k
    (fun i ↦ (hk i).1) (fun i ↦ (hk i).2)

end
end BinomialPowerSums.Verification.PrescribedStatements
