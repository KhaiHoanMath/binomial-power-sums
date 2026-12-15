import BinomialPowerSums.GeneralCompanionAnchorTower
import BinomialPowerSums.GeneralCompanionAnchorFirst

/-! # The initial stage for arbitrary positive prescribed indices -/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem positive_initial {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds)
      (fun z => rationalLift (family anchor r j 1 z)) := by
  classical
  let s : Set ι := {i | j i=1}
  let t : Set ι := sᶜ
  let v : t ⊕ Unit → ℚ⟦X⟧ :=
    Sum.elim (fun i => affineHarmonic (r i.val)) (fun _ => affineHarmonic anchor)
  let es : s ⊕ (t ⊕ Unit) ≃ ι ⊕ Unit :=
    (Equiv.sumAssoc s t Unit).symm.trans
      (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl Unit))
  let q : ι ⊕ Unit → ι ⊕ Fin 2 := Sum.map id (fun _ => 1)
  have hq : Function.Injective q :=
    Sum.map_injective.mpr ⟨Function.injective_id,fun _ _ _ => Subsingleton.elim _ _⟩
  have hold : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : s => rationalLift (affineHarmonic (r i.val)))
        (fun z => rationalLift (v z))) := by
    convert ((harmonic_start anchor hanchor r hr hinj hne).comp q hq).comp es es.injective using 1
    funext z
    rcases z with i | (i | u) <;> rfl
  have hv (z : t ⊕ Unit) : WeightedPrimeBlocks.First 1 (v z) 0 := by
    cases z with
    | inl i =>
      exact WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first (r i.val) (by have := hr i.val; omega))
    | inr u =>
      exact WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first anchor (by omega))
  have hnew := First.recover_first anchor hanchor (fun i : s => r i.val)
    (fun i => hr i.val) v ⟨Sum.inr (),rfl⟩ hv hold
  let f : Fin 1 ⊕ ((s ⊕ t) ⊕ Fin 2) → Option (Option s) ⊕ (t ⊕ Unit) :=
    Sum.elim (fun _ => Sum.inl none)
      (Sum.elim (Sum.elim (fun i => Sum.inl (some (some i))) (fun i => Sum.inr (Sum.inl i)))
        (fun q => if q=0 then Sum.inl (some none) else Sum.inr (Sum.inr ())))
  have hf : Function.Injective f := by
    intro x y h
    rcases x with a | ((i | i) | a)
      <;> rcases y with b | ((k | k) | b)
      <;> (try fin_cases a)
      <;> (try fin_cases b)
      <;> simp_all [f]
  let e : Fin 1 ⊕ ((s ⊕ t) ⊕ Fin 2) ≃ Fin 1 ⊕ (ι ⊕ Fin 2) :=
    Equiv.sumCongr (Equiv.refl (Fin 1))
      (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl (Fin 2)))
  apply (algebraicIndependent_equiv e).mp
  convert hnew.comp f hf using 1
  funext z
  rcases z with n | ((i | i) | q)
  · fin_cases n
    rfl
  · change rationalLift (stage r j 1 i.val) = rationalLift (U (r i.val-1) 1)
    have hi : j i.val=1 := i.property
    simp only [stage,hi,le_refl,if_true]
  · change rationalLift (stage r j 1 i.val) = rationalLift (affineHarmonic (r i.val))
    have hi : j i.val ≠ 1 := i.property
    have hnot : ¬ j i.val ≤ 1 := by have := hj i.val; omega
    rw [stage,if_neg hnot]
  · fin_cases q <;> rfl

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor
