import BinomialPowerSums.SeedDualRelations

/-!
# Detection of a nonzero value of the concomitant

Send the reduced vector to the image of the top corner. Its correction
vanishes at the origin while the original reduced vector starts at the
bottom corner. The two corners have bracket one.
-/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance] constantsTower
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {r : ℕ} [NeZero r] {F : Type} [Field F] [Algebra K F]
local notation "t" => (emb PowerSeries.X)

def corner (r : ℕ) [NeZero r] : Space ℂ r :=
  fun i j => if i.rev = 0 ∧ j.rev = 0 then 1 else 0

theorem corner_symmetric : corner r ∈ symmetric ℂ r := by
  rw [mem_symmetric]
  intro i j
  simp [corner,and_comm]

theorem corner_bracket : bracket (bottom ℂ (0 : Fin r)) (corner r) = 1 := by
  simp [bracket,corner,mul_ite,ite_and,bottom]

omit [NeZero r] in
theorem at_identity (U : ℕ → Space ℂ r) (i j : Fin r) :
    At (value (LinearMap.id : L →ₗ[K] L) U i j) (U 0 i j) := by
  refine ⟨seriesOf U (coord i j),rfl,?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,seriesOf,PowerSeries.coeff_mk]
  rfl

theorem at_moments (a : ℂ) (hr : 2 ≤ r) (w : Space ℂ r) (φ : L →ₗ[K] L)
    (hf : ∀ f, φ (pairing (reduced a r) f) = algebraMap ℂ L (f w))
    (i j : Fin r) :
    At (value φ (moments a r) i j) (w i j) := by
  have hw : At (value φ (reduced a r) i j) (w i j) := by
    change At (φ (pairing _ (coord i j))) _
    rw [hf,← emb_C]
    exact ⟨_,rfl,PowerSeries.constantCoeff_C _⟩
  have hg (f) : Reg (φ (pairing (reduced a r) f)) :=
    ⟨_, (hf f).trans (emb_C _).symm⟩
  have hc : At (correction (fun i => value φ (flux a r i)) r i j) 0 := by
    have h := atCompatible.correction_rel (r := r)
      (D := fun i => value φ (flux a r i)) (H := fun _ => 0)
      (fun k p q => regular_flux a hr φ hg k (coord p q)) r i j
    simpa [correction] using h
  rw [moments_correction,map_add,value_correction,Pi.add_apply,Pi.add_apply]
  simpa using atCompatible.add _ _ _ _ hw hc

theorem raw_nonzero (a : ℂ) (hr : 2 ≤ r) (U : ℕ → Space ℂ r)
    (hu : ∀ n, (lower ℂ r ^ r) (U n) = reduced a r n) (φ : L →ₗ[K] L)
    (hf : ∀ f, φ (pairing (reduced a r) f) =
      algebraMap ℂ L (f ((lower ℂ r ^ r) (corner r)))) :
    raw a U (LinearMap.id : L →ₗ[K] L) φ ≠ 0 := by
  let w := (lower ℂ r ^ r) (corner r)
  have hg (f) : Reg (φ (pairing (reduced a r) f)) :=
    ⟨_, (hf f).trans (emb_C _).symm⟩
  have h : At (raw a U (LinearMap.id : L →ₗ[K] L) φ)
      (pair w (fun k => restore a U k 0) (fun _ => 0)) :=
    atCompatible.pair_rel (at_moments a hr w φ hf)
      (fun k => at_identity (restore a U k))
      (fun k p q => regular_flux a hr φ hg k (coord p q))
  apply h.ne
  have h0 := lower_pow_adj (U 0) (corner r) r
  rw [hu,reduced,moments_zero,corner_bracket] at h0
  have h1 : bracket (U 0) w ≠ 0 := by
    intro he
    change bracket (U 0) ((lower ℂ r ^ r) (corner r)) = 0 at he
    rw [he,mul_zero] at h0
    exact one_ne_zero h0
  simpa [pair,term,restore_zero,show ∀ z : Space ℂ r, bracket z 0 = 0 by
    intro z; simp [bracket]] using h1

end
end BinomialPowerSums.SeedDual
