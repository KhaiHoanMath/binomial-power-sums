import BinomialPowerSums.SignedFreedomTowerElimination
import BinomialPowerSums.SignedFreedomTowerCross
import BinomialPowerSums.SignedFreedomTowerFactors

/-!
# Two additional signed rows in one step

Adjoin the cross term first. Apply the single-extra-row step with
that term fixed, then replace the cross term by the second row. The
necessary harmonic quotients are still among the future coordinates.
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

private theorem reorder {K A : Type*} [Field K] [Field A] [Algebra K A]
    (f : ι → A) (g : ν → A) (x y : A)
    (h : AlgebraicIndependent K (fun o : Option (ι ⊕ Option ν) =>
      o.elim x (Sum.elim f (fun z => z.elim y g)))) :
    AlgebraicIndependent K (fun o : Option (Option (ι ⊕ ν)) =>
      o.elim y (fun z => z.elim x (Sum.elim f g))) := by
  let e : Option (Option (ι ⊕ ν)) → Option (ι ⊕ Option ν)
    | none => some (Sum.inr none)
    | some none => none
    | some (some (Sum.inl i)) => some (Sum.inl i)
    | some (some (Sum.inr i)) => some (Sum.inr (some i))
  have he : Function.Injective e := by
    rintro (_|(_|(i|i))) (_|(_|(j|j))) h <;> simp [e] at h ⊢ <;> exact h
  convert h.comp e he using 1
  funext z
  rcases z with _|(_|(i|i)) <;> rfl

/-- Include both extra coordinates of the current index, together with
all terminal rows scheduled now and all retained velocities. -/
theorem advance_pair (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (n : ℕ) (hn : 0 < n) (v : ν → ℚ⟦X⟧)
    (hv : ∀ i,∃ u,First (2*n-1) (v i) u)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j n i))
      (fun i => rationalLift (v i)))) (a b : ι) (hab : s a < s b)
    (ha : n+1 < j a) (hb : n+1 < j b) :
    let f := Sum.elim (fun i => rationalLift (stage s j (n+1) i))
      (fun i => rationalLift (v i))
    AlgebraicIndependent E (fun o : Option (Option (ι ⊕ ν)) =>
      o.elim (rationalLift (coordinate (s b) (n+1)))
        (fun z => z.elim (rationalLift (coordinate (s a) (n+1))) f)) := by
  let c := HalfBlocks.cross (s a) (s b) (n+1)
  let U : Option ν → ℚ⟦X⟧ := fun o => o.elim c v
  have hv' := hv
  have hlow (i) : ∃ u, First (2*n-1) (stage s j n i) u := by
    rw [stage]
    split
    next h =>
      have hx := coordinate_first _ _ (by have := hs i; omega) (hj i) (hw i)
      rcases h.eq_or_lt with he|hl
      · rw [he] at hx ⊢
        exact ⟨_,hx⟩
      · exact ⟨0,hx.raise (by omega)⟩
    next =>
      have hx := First.of_half (half_reduced_first (s i))
      by_cases he : 2*n-1=1
      · rw [he]
        exact ⟨_,hx⟩
      · exact ⟨0,hx.raise (by omega)⟩
  have hsup (z) : Supported HalfBlocks.edge (2*(n+1)-3)
      (Sum.elim (fun i => rationalLift (stage s j n i)) (fun i => rationalLift (v i)) z) := by
    rw [show 2*(n+1)-3 = 2*n-1 by omega]
    rcases z with i|i
    · exact supported_of_first (hlow i).choose_spec
    · exact supported_of_first (hv' i).choose_spec
  have hc := adjoin_cross (hs a) hab (show 2 ≤ n+1 by omega) (ha.trans (hw a))
    _ hsup hi
  have hu : AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (stage s j n i)) (fun i => rationalLift (U i))) := by
    have hc' := (swap_option _ _ _).mpr hc
    suffices hfun : (fun i => rationalLift (U i)) = (fun i : Option ν => i.elim (rationalLift c) (fun k => rationalLift (v k))) by
      rw [hfun]
      exact hc'
    funext z
    cases z <;> rfl
  have hu0 (i) : First (2*(n+1)-1) (U i) 0 := by
    cases i with
    | none => exact cross_fixed (hs a) hab (by omega)
    | some i => exact (hv' i).choose_spec.raise (by omega)
  have hx := (advance s j hs hj hw n hn U hu0 hu).2 a ha
  let f := fun i => rationalLift (stage s j (n+1) i)
  let g := fun i => rationalLift (v i)
  have hx' : AlgebraicIndependent E (fun o : Option (ι ⊕ Option ν) =>
      o.elim (rationalLift (coordinate (s a) (n+1)))
        (Sum.elim f (fun z => z.elim (rationalLift c) g))) := by
    convert hx using 1
    funext z
    rcases z with _|(i|(_|i)) <;> rfl
  have hcross := reorder f g _ _ hx'
  refine replace_one _ _ _ hcross ?_
  intro B hy hB
  have hmem (i) (hi : n+1 < j i) : rationalLift (halfReduced (s i)) ∈ B := by
    have h : rationalLift (stage s j (n+1) i) ∈ B := hB (some (Sum.inl i))
    rwa [stage,if_neg hi.not_ge] at h
  exact cross_mem B _ _ _ (hs a) hab (by omega) (ha.trans (hw a))
    (hB none) hy (hmem a ha) (hmem b hb)

end
end BinomialPowerSums.SignedFreedom.Tower
