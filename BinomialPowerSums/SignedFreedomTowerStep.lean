import BinomialPowerSums.SignedFreedomTowerStart

/-!
# Adjoining an extra signed row at a higher index

At index `k ≥ 2` all the remaining velocities are fixed by the
half-prime operation of weight `2k-1`. The velocity of an exponent
with final index greater than `k` belongs to the algebra of fixed
coordinates. It can therefore supply one more row without consuming
any of the velocities assigned to later indices.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

private theorem reduced_ne (s : ℕ) : halfReduced s ≠ 0 := by
  intro h
  have hx := congrArg constantCoeff h
  rw [half_reduced_zero,map_zero] at hx
  norm_num at hx

/-- Replace all the scheduled coordinates at this index. Optionally
retain one additional companion whose exponent is scheduled later. -/
theorem advance (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (n : ℕ) (hn : 0 < n) (v : ν → ℚ⟦X⟧)
    (hv : ∀ i, First (2*(n+1)-1) (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j n i))
      (fun i => rationalLift (v i)))) :
    let f := Sum.elim (fun i => rationalLift (stage s j (n+1) i))
      (fun i => rationalLift (v i))
    AlgebraicIndependent E f ∧ ∀ a, n+1 < j a →
      AlgebraicIndependent E (fun o : Option (ι ⊕ ν) =>
        o.elim (rationalLift (coordinate (s a) (n+1))) f) := by
  classical
  let A : Set ι := {i | j i = n+1}
  let B : Set ι := Aᶜ
  let e := split A ν
  let w : B ⊕ ν → ℚ⟦X⟧ := Sum.elim (fun i => stage s j n i.val) v
  let x : A → ℚ⟦X⟧ := fun i => coordinate (s i.val) (n+1)
  let u : A → ℚ⟦X⟧ := fun i => halfReduced (s i.val)
  let D := halfOperation (2*(n+1)-1) (by omega)
  have hD : D.Silent FullPrimeBlocks.seedCoefficientRing := halfOperation_silent _ (by omega)
  have hred (i) : First (2*(n+1)-1) (halfReduced (s i)) 0 :=
    reduced_invariant (s i) (n+1) (by omega)
  have hx (i : A) : D.graph (x i) (u i) := by
    have hji : j i.val = n+1 := i.property
    exact coordinate_first _ _ (by have := hs i.val; omega) (by omega)
      (hji ▸ hw i.val)
  have hu (i : A) : D.graph (u i) 0 := hred i.val
  have hw0 (i : B ⊕ ν) : D.graph (w i) 0 := by
    cases i with
    | inl i =>
      change First (2*(n+1)-1) (stage s j n i.val) 0
      rw [stage]
      split
      · exact (coordinate_first _ _ (by have := hs i.val; omega) (hj i.val)
          (hw i.val)).raise (by omega)
      · exact hred i.val
    | inr i => exact hv i
  have hold : AlgebraicIndependent E
      (Sum.elim (fun i => (liftQ (u i) : L)) (fun i => (liftQ (w i) : L))) := by
    convert hi.comp e e.injective using 1
    funext z
    rcases z with i|(i|i)
    · have hji : j i.val = n+1 := i.property
      change rationalLift (halfReduced (s i.val)) = rationalLift (stage s j n i.val)
      rw [stage,if_neg (by omega)]
    · rfl
    · rfl
  let f := Sum.elim (fun i => rationalLift (stage s j (n+1) i))
    (fun i => rationalLift (v i))
  have hfun : f ∘ e = Sum.elim (fun i => (liftQ (x i) : L)) (fun i => (liftQ (w i) : L)) := by
    funext z
    rcases z with i|(i|i)
    · have hji : j i.val = n+1 := i.property
      change rationalLift (stage s j (n+1) i.val) = rationalLift (coordinate (s i.val) (n+1))
      rw [stage,hji,if_pos le_rfl]
    · have hji : j i.val ≠ n+1 := i.property
      change rationalLift (stage s j (n+1) i.val) = rationalLift (stage s j n i.val)
      simp only [stage,show j i.val ≤ n+1 ↔ j i.val ≤ n by omega]
    · rfl
  constructor
  · apply (algebraicIndependent_equiv e).mp
    rw [hfun]
    exact GradedPrimeFlow.replace D hD x u w hx hu hw0 hold
  intro a ha
  have hmem : liftQ (halfReduced (s a)) ∈ SeedInvariantScalars.coefficientRing w := by
    let b : B := ⟨a,show j a ≠ n+1 from ha.ne'⟩
    have he : w (Sum.inl b) = halfReduced (s a) := by
      change stage s j n a = _
      rw [stage,if_neg (by omega)]
    rw [← he]
    exact SeedInvariantScalars.invariant_mem w _
  have hx0 : D.graph (coordinate (s a) (n+1)) (halfReduced (s a)) :=
    coordinate_first _ _ (by have := hs a; omega) (by omega) (ha.trans (hw a))
  have h := GradedPrimeFlow.affine_replace D hD (coordinate (s a) (n+1))
    (halfReduced (s a)) x u w hx0 (hred a) hx hu hw0 hmem (reduced_ne _) hold
  let q : Option A ⊕ (B ⊕ ν) → Option (ι ⊕ ν) :=
    Sum.elim (Option.map (fun i => e (Sum.inl i))) (fun z => some (e (Sum.inr z)))
  have hsurj : Function.Surjective q := by
    rintro (_|i)
    · exact ⟨Sum.inl none,rfl⟩
    obtain ⟨j|k,rfl⟩ := e.surjective i
    · exact ⟨Sum.inl (some j),rfl⟩
    · exact ⟨Sum.inr k,rfl⟩
  have hq : Function.Injective q := by
    rintro ((_ | i) | j) ((_ | k) | l) h
    all_goals simp only [q, Sum.elim_inl, Sum.elim_inr, Option.map_none, Option.map_some,
      Option.some.injEq,e.injective.eq_iff] at h
    all_goals first | rfl | cases h <;> rfl
  apply (algebraicIndependent_equiv (Equiv.ofBijective q ⟨hq,hsurj⟩)).mp
  convert h using 1
  funext z
  rcases z with (_|i)|i
  · rfl
  · exact congrFun hfun (Sum.inl i)
  · exact congrFun hfun (Sum.inr i)


end
end BinomialPowerSums.SignedFreedom.Tower
