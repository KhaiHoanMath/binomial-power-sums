import BinomialPowerSums.SignedPrescribedSextic
import BinomialPowerSums.PrescribedMixedTower

/-! # Six prescribed alternating companions with the ordinary tower

The exact six-exponent certificate survives adjoining the entire ordinary
base stage and every prescribed pair at each higher ordinary index.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open OddInvariantTower PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Six completely prescribed signed companions coexist with the whole
ordinary base stage and any prescribed ordinary pair at every higher index. -/
theorem sextuple_with_ordinary_tower
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (e : Fin 6 → ℕ) (he : StrictMono e) (hmin : 3 ≤ e 0)
    (k : ℕ) (hk : 0 < k) (hke : k < (e 0+1)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i+1) k))
        (fun i ↦ rationalLift (ordinaryRational b P Q i))) := by
  have hge (i : Fin 6) : e 0 ≤ e i := he.monotone (Fin.zero_le i)
  have h := joint_from_differences b hb P Q hpq (e 0) (fun i : Fin 5 ↦ e i.succ)
    k hk (by omega) (by intro i; have := hge i.succ; omega) hke
    (by intro i; have := hge i.succ; omega)
    (differences_of_reduced_independence e (reduced_sextuple_independent e he (by omega)))
  let q := Equiv.sumCongr (finSuccEquiv 5) (Equiv.refl OrdinaryIndex)
  convert h.comp q q.injective using 1
  funext z
  cases z with
  | inl i =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact (lift_mk (alternatingCompanion (e 0+1) k)).symm
    · exact (lift_mk (alternatingCompanion (e i.succ+1) k)).symm
  | inr i => rfl

/-- The mixed six-exponent theorem in actual exponent notation. -/
theorem actual_sextuple_with_ordinary_tower
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (e : Fin 6 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0)
    (k : ℕ) (hk : 0 < k) (hke : k < e 0/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) k))
        (fun i ↦ rationalLift (ordinaryRational b P Q i))) := by
  have hge (i : Fin 6) : 4 ≤ e i := le_trans hmin (he.monotone (Fin.zero_le i))
  have hm : StrictMono (fun i ↦ e i-1) := by
    intro i j hij
    have h := he hij
    have hi := hge i
    have hj := hge j
    change e i-1 < e j-1
    omega
  have h := sextuple_with_ordinary_tower b hb P Q hpq (fun i ↦ e i-1) hm
    (by omega) k hk (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ e 0)] using hke)
  have hs (i : Fin 6) : e i-1+1=e i := Nat.sub_add_cancel (by have := hge i; omega)
  simpa only [hs] using h

end
end BinomialPowerSums.Coincident.SignedPrescribed
