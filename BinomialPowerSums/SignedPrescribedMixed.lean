import BinomialPowerSums.SignedPrescribedQuartic
import BinomialPowerSums.PrescribedMixedTower

/-! # Prescribed signed families retained with the ordinary tower

The exact four-exponent result and the uniform finite-cardinality result
both survive adjoining every ordinary companion at a fixed base index,
and an arbitrary prescribed ordinary pair at every higher index.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open OddInvariantTower PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Four completely prescribed signed companions coexist with the
entire ordinary base stage and every prescribed ordinary pair above it. -/
theorem quadruple_with_ordinary_tower
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s t u v k : ℕ) (hk : 0 < k) (hs : 3 ≤ s)
    (hst : s < t) (htu : t < u) (huv : u < v) (hks : k < (s+1)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim ![series (alternatingCompanion (s+1) k),
          series (alternatingCompanion (t+1) k),series (alternatingCompanion (u+1) k),
          series (alternatingCompanion (v+1) k)]
        (fun i ↦ rationalLift (ordinaryRational b P Q i))) := by
  have h := joint_from_differences b hb P Q hpq s ![t,u,v] k hk (by omega)
    (by intro i; fin_cases i <;> dsimp <;> omega) hks
    (by intro i; fin_cases i <;> dsimp <;> omega)
    (reduced_three_differences_independent (by omega) hst htu huv)
  let e := Equiv.sumCongr (finSuccEquiv 3) (Equiv.refl OrdinaryIndex)
  convert h.comp e e.injective using 1
  funext z
  cases z with
  | inl i =>
    fin_cases i
    · change series (alternatingCompanion (s+1) k) =
        (liftQ (mk (alternatingCompanion (s+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (s+1) k)).symm
    · change series (alternatingCompanion (t+1) k) =
        (liftQ (mk (alternatingCompanion (t+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (t+1) k)).symm
    · change series (alternatingCompanion (u+1) k) =
        (liftQ (mk (alternatingCompanion (u+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (u+1) k)).symm
    · change series (alternatingCompanion (v+1) k) =
        (liftQ (mk (alternatingCompanion (v+1) k)) : LaurentSeries ℂ)
      exact (lift_mk (alternatingCompanion (v+1) k)).symm
  | inr i => rfl

private theorem independent_of_family_eq {κ : Type*} {K : Type*} {A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] {f g : κ → A}
    (hfg : f=g) (hf : AlgebraicIndependent K f) : AlgebraicIndependent K g := by
  cases hfg
  exact hf

private theorem actual_row_eq (s k : ℕ) :
    rationalLift (HalfBlocks.row s k) = series (alternatingCompanion (s+1) k) := by
  exact (rationalLift_apply (HalfBlocks.row s k)).trans
    (lift_mk (alternatingCompanion (s+1) k))

private theorem sum_elim_eq {α : Type*} {β : Type*} {A : Type*}
    (f g : α → A) (h : β → A) (hf : ∀ a,f a=g a) :
    Sum.elim f h = Sum.elim g h :=
  congrArg (fun v : α → A ↦ Sum.elim v h) (funext hf)

private theorem actual_joint_family_eq {ι : Type*}
    (b : ℕ) (P Q : ℕ → ℕ) (s : ℕ) (t : ι → ℕ) (k : ℕ) :
    Sum.elim (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) k))
        (fun i ↦ rationalLift (ordinaryRational b P Q i)) =
      Sum.elim (fun o ↦ series (alternatingCompanion (parameters s t o+1) k))
        (fun i ↦ rationalLift (ordinaryRational b P Q i)) := by
  exact sum_elim_eq _ _ _ (fun o ↦ actual_row_eq (parameters s t o) k)

-- The equality transport is checked once over abstract ring instances;
-- the concrete application remains subject to the declaration-body audit.
set_option maxHeartbeats 0 in
/-- The actual-series conversion is separated from the cutoff proof so
its field and power-series transports are checked only once. -/
private theorem actual_joint_from_differences {ι : Type*} [Finite ι]
    (b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s : ℕ) (t : ι → ℕ) (k : ℕ) (hk : 0 < k)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (hks : k < (s+1)/2) (hkt : ∀ i,k < (t i+1)/2)
    (hl : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o ↦ series (alternatingCompanion (parameters s t o+1) k))
        (fun i ↦ rationalLift (ordinaryRational b P Q i))) := by
  exact independent_of_family_eq (actual_joint_family_eq b P Q s t k)
    (joint_from_differences b hb P Q hpq s t k hk hs ht hks hkt hl)

/-- At each finite cardinality a single cutoff works for every signed
tuple, jointly with its fixed reference and the whole ordinary tower. -/
theorem uniform_with_ordinary_tower
    (n b : ℕ) (hb : 0 < b) (P Q : ℕ → ℕ) (hpq : ∀ i,P i < Q i)
    (s k : ℕ) (hk : 0 < k) (hs : 2 ≤ s) (hks : k < (s+1)/2) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,Function.Injective t → (∀ i,N ≤ t i) →
      AlgebraicIndependent (field seeds)
        (Sum.elim (fun o ↦ series (alternatingCompanion (parameters s t o+1) k))
          (fun i ↦ rationalLift (ordinaryRational b P Q i))) := by
  obtain ⟨N,hN⟩ := uniform_differences n s
  refine ⟨max N (2*k+3),fun t ht hT ↦ ?_⟩
  exact actual_joint_from_differences b hb P Q hpq s t k hk hs
    (fun i ↦ by have := hT i; omega) hks (fun i ↦ by have := hT i; omega)
    (hN t ht (fun i ↦ le_trans (le_max_left _ _) (hT i)))

end
end BinomialPowerSums.Coincident.SignedPrescribed
