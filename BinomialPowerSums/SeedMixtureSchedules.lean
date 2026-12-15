import BinomialPowerSums.SeedMixtureOddRelative
import BinomialPowerSums.SignedFreedomSchedule
import BinomialPowerSums.SignedFreedomMixed

/-!
# Simultaneous derivatives and prescribed companions

Keep the first two seed jets of every odd ordinary exponent, the ordinary
quartic and the alternating cubic. At all other labels choose one arbitrary
derivative. We can adjoin a whole signed schedule, or the mixed family
of ordinary pairs and individually prescribed signed rows.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open Coincident PrimeJet CompanionJets LucasRelations Companions SignedFreedom CompanionBlocks.Rotating
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

def selected (d : Label → ℕ) : (ℕ × Fin 2) ⊕ ↥((Set.range labels)ᶜ) → L :=
  Sum.elim (fun p : ℕ × Fin 2 =>
    jet ((labels p.1).companion (labels p.1).seedIndex) p.2.val)
    (fun f : ↥((Set.range labels)ᶜ) =>
      jet (f.val.companion f.val.seedIndex) (d f.val))

theorem with_selected {ι : Type*} {y : ι → L} (hy : AlgebraicIndependent (field seeds) y)
    (d : Label → ℕ) : AlgebraicIndependent K (Sum.elim y (selected d)) := by
  let : Algebra K (field seeds) := (field seeds).toSubalgebra.algebra
  let : IsScalarTower K (field seeds) L :=
    .of_algebraMap_eq (R := K) (S := field seeds) (A := L) fun _ => rfl
  apply (pairs_with_remaining_jets d).sumElim_of_tower (S := field seeds) _ hy
  rintro _ ⟨i,rfl⟩
  rcases i with i|i
  · exact ⟨⟨_,IntermediateField.subset_adjoin _ _
      ⟨labels i.1,(labels i.1).seedIndex,rfl,i.2.val,rfl⟩⟩,rfl⟩
  · exact ⟨⟨_,IntermediateField.subset_adjoin _ _
      ⟨i.val,i.val.seedIndex,rfl,d i.val,rfl⟩⟩,rfl⟩

theorem with_schedule {S : Set (ℕ × ℕ)} (hs : Schedule S) (d : Label → ℕ) :
    AlgebraicIndependent K (Sum.elim
      (fun z : S => series (alternatingCompanion z.val.1 z.val.2)) (selected d)) :=
  with_selected (signed_schedule hs) d

theorem through_nine (u : ℕ → ℕ) (d : Label → ℕ) :
    AlgebraicIndependent K (Sum.elim
      (fun z : throughNine u => series (alternatingCompanion z.val.1 z.val.2)) (selected d)) :=
  with_schedule (schedule_throughNine u) d

theorem mixed_rows {σ τ : Type*} (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)
    (e j : τ → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) (k : Label → ℕ) :
    AlgebraicIndependent K (Sum.elim
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) (selected k)) :=
  with_selected (SignedFreedom.mixed P Q hP hPQ r d hr hinj hne hd hc e j he hj hje) k

end
end BinomialPowerSums.SeedMixture.OddSeeds
