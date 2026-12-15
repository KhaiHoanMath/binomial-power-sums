import BinomialPowerSums.SeedMixtureOddQuotient
import BinomialPowerSums.SeedMixtureOddDisk

/-!
# Separation of logarithmic derivatives at all odd ordinary exponents

If a logarithmic derivative were algebraic over a differential field,
so would be the quotient of any Euler derivative by the seed. For
r = 2m+3 ≥ 5, the quotient for (1+θ)^m rules this out over every
outer seed derivative.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open PrimeJet CompanionJets LucasRelations PowerSeries
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private theorem euler_step (r m : ℕ) :
    emb (euler r (m+1)) = emb (euler r m) + emb X * laurentD (emb (euler r m)) := by
  rw [deriv_emb,← map_mul,← map_add]
  apply congrArg emb
  ext n
  cases n with
  | zero => simp [euler]
  | succ n =>
    simp only [map_add,coeff_succ_X_mul,coeff_derivative,euler,coeff_mk,Nat.cast_succ,pow_succ]
    ring

private theorem next (r m : ℕ) (h : emb (euler r 0) ≠ 0) :
    emb (euler r (m+1)) / emb (euler r 0) =
      emb (euler r m) / emb (euler r 0) + emb X *
        (laurentD (emb (euler r m) / emb (euler r 0)) +
          emb (euler r m) / emb (euler r 0) * (laurentD (emb (euler r 0)) / emb (euler r 0))) := by
  rw [euler_step,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

private theorem stable (t : Set Label) {y : L}
    (hy : IsAlgebraic (seedDifferentialField t) y) :
    IsAlgebraic (seedDifferentialField t) (laurentD y) := by
  let E := seedDifferentialField t
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L := .of_algebraMap_eq (R := K) (S := E) (A := L) fun _ => rfl
  let B := (algebraicClosure E L).restrictScalars K
  have hle : E ≤ B := fun z hz => (algebraicClosure E L).algebraMap_mem ⟨z,hz⟩
  have hm : ∀ z ∈ E, laurentD z ∈ B :=
    fun _ hz => hle (derivative_mem_seedDifferentialField _ hz)
  exact mem_algebraicClosure_iff.mp
    (deriv_mem_of_isAlgebraic laurentD hle hm (mem_algebraicClosure_iff.mpr hy) hy)

private theorem lift_log (r : ℕ) (t : Set Label)
    (hn : emb (euler r 0) ≠ 0)
    (h : IsAlgebraic (seedDifferentialField t)
      (laurentD (emb (euler r 0)) / emb (euler r 0))) (m : ℕ) :
    IsAlgebraic (seedDifferentialField t) (emb (euler r m) / emb (euler r 0)) := by
  have hX : emb X ∈ seedDifferentialField t := by
    have hx := (seedDifferentialField t).algebraMap_mem (((Polynomial.X : Polynomial ℂ) : K))
    change (((Polynomial.X : Polynomial ℂ) : K) : L) ∈ seedDifferentialField t at hx
    rw [← RatFunc.coe_coe,Polynomial.coe_X] at hx
    exact hx
  have ha : IsAlgebraic (seedDifferentialField t) (emb X) :=
    isAlgebraic_algebraMap (A := L) (⟨_,hX⟩ : seedDifferentialField t)
  induction m with
  | zero => rw [div_self hn]; exact isAlgebraic_one
  | succ m ih =>
    rw [next r m hn]
    exact ih.add (ha.mul ((stable t ih).add (ih.mul h)))

theorem log_transcendental (m : ℕ) (hm : 0 < m) :
    Transcendental (seedDifferentialField (outer (2*m+3)))
      (projectiveSeedJet (.ordinary (2*m)) 1) := by
  let f := Label.ordinary (2*m)
  have he : series (f.companion f.seedIndex) = emb (euler (2*m+3) 0) := by
    change emb (mk fun n => (f.companion f.seedIndex n:ℂ)) = _
    apply congrArg emb
    ext n
    simp [f,Label.companion,Label.seedIndex,Companions.ordinaryCompanion_zero,euler]
  have hn := seed_series_ne_zero f
  rw [he] at hn
  have hd : jet (f.companion f.seedIndex) 1 = laurentD (emb (euler (2*m+3) 0)) := by
    rw [← he]
    exact (laurentD_jet _ 0).symm
  intro ha
  change IsAlgebraic _ (jet (f.companion f.seedIndex) 1 / series (f.companion f.seedIndex)) at ha
  rw [hd,he] at ha
  refine over_outer_field (2*m+3) ?_ (lift_log _ _ hn ha m)
  rw [map_div₀,dilate_emb,dilate_emb]
  exact quotient m hm

end
end BinomialPowerSums.SeedMixture.OddSeeds
