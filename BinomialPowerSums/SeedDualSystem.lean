import BinomialPowerSums.SeedDualValue

/-! # Evaluation of the concomitant on the differential span of a seed -/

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

def clipped (a : ℂ) (r : ℕ) (n : ℕ) := clip ℂ r (moments a r n)

def flux (a : ℂ) (r : ℕ) [NeZero r] (k n : ℕ) :=
  (n : ℂ)^k • shift (fun m => wrap a r (moments a r m)) n

theorem flux_zero (a : ℂ) :
    flux a r 0 = shift (fun m => wrap a r (moments a r m)) := by
  funext n
  simp [flux]

theorem flux_step (a : ℂ) (k : ℕ) : flux a r (k+1) = weight (flux a r k) := by
  funext n
  simp [flux,weight,pow_succ',mul_smul]

theorem wrap_clip (a : ℂ) (n : ℕ) :
    wrap a r (clipped a r n) = wrap a r (moments a r n) := by
  ext i j
  simp [wrap,clipped,clip_apply,i.isLt,j.isLt]

theorem pairing_flux (a : ℂ) (k : ℕ) (f : Dual ℂ (Space ℂ r)) :
    pairing (flux a r k) f = Eul k (t * pairing (clipped a r) ((wrap a r).dualMap f)) := by
  induction k with
  | zero =>
    rw [flux_zero,pairing_shift]
    simp_rw [← wrap_clip]
    rfl
  | succ k ih =>
    rw [flux_step,pairing_weight,ih,Eul,Eul,pow_succ',End.mul_apply]

theorem moments_weight (a : ℂ) :
    weight (moments a r) = (fun n => lower ℂ r (moments a r n)) + flux a r r := by
  funext n
  cases n with
  | zero => simp [weight,flux,shift,moments_zero,lower_bottom]
  | succ n => simp only [Pi.add_apply,weight,flux,shift,Nat.cast_succ,moments_step]

theorem moments_correction (a : ℂ) :
    moments a r = reduced a r + (fun n => correction (fun i => flux a r i n) r) := by
  funext n
  cases n with
  | zero => simp [reduced,correction,flux,shift]
  | succ n =>
    rw [Pi.add_apply,reduced]
    simp only [correction,flux,shift,Nat.cast_succ,map_smul]
    exact (sub_add_cancel _ _).symm

theorem transfer_zero (a : ℂ) (hr : 2 ≤ r) : reduced a r 0 = clipped a r 0 :=
  (clip_range _ (reduced_mem_range a r 0 hr)).symm

theorem transfer_step (a : ℂ) (hr : 2 ≤ r) (n : ℕ) :
    reduced a r (n+1) = clipped a r (n+1) - transfer a r (clipped a r n) :=
  reduced_transfer a r n hr

theorem reduced_deriv (a : ℂ) (n : ℕ) :
    ((n : ℂ)+1) • reduced a r (n+1) =
    lower ℂ r (reduced a r (n+1)) + ((lower ℂ r ^ r) * wrap a r) (clipped a r n) := by
  rw [End.mul_apply,wrap_clip,reduced_step]

abbrev spanW (a : ℂ) (r : ℕ) [NeZero r] := coordinates (reduced a r)

theorem clipped_mem (a : ℂ) (hr : 2 ≤ r) (f) : pairing (clipped a r) f ∈ spanW a r :=
  transfer_mem _ _ _ (transfer_zero a hr) (transfer_step a hr) f

theorem stable (a : ℂ) (hr : 2 ≤ r) : ComplexSeed.ambient.Stable (spanW a r) :=
  derivative_stable _ _ _ _ _ (transfer_zero a hr)
    (by rw [reduced,moments_zero,lower_bottom]) (transfer_step a hr) (reduced_deriv a)

theorem flux_mem (a : ℂ) (hr : 2 ≤ r) (k : ℕ) (f) :
    pairing (flux a r k) f ∈ spanW a r := by
  rw [pairing_flux]
  induction k with
  | zero =>
    rw [t_smul]
    exact (spanW a r).smul_mem _ (clipped_mem a hr _)
  | succ k ih =>
    rw [Eul,pow_succ',End.mul_apply]
    change t * laurentD _ ∈ _
    rw [t_smul]
    exact (spanW a r).smul_mem _ (stable a hr _ ih)

def prefixSum (a : ℂ) (r : ℕ) [NeZero r] (k n : ℕ) : Space ℂ r :=
  correction (fun i => flux a r i n) k

theorem prefix_step (a : ℂ) (k : ℕ) :
    prefixSum a r (k+1) = flux a r k +
      (fun n => lower ℂ r (prefixSum a r k n)) := by
  funext n
  exact correction_step _ _

omit [NeZero r] in
theorem pairing_add (U V : ℕ → Space ℂ r) (f : Dual ℂ (Space ℂ r)) :
    pairing (U+V) f = pairing U f + pairing V f := by
  change emb (seriesOf (U+V) f) = emb (seriesOf U f) + emb (seriesOf V f)
  rw [← map_add]
  congr 1
  ext
  simp [seriesOf]

theorem prefix_mem (a : ℂ) (hr : 2 ≤ r) (k : ℕ) (f) :
    pairing (prefixSum a r k) f ∈ spanW a r := by
  induction k generalizing f with
  | zero =>
    have hz : seriesOf (prefixSum a r 0) f = 0 := by
      ext n
      simp [seriesOf,prefixSum,correction]
    change emb (seriesOf (prefixSum a r 0) f) ∈ _
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [prefix_step,pairing_add]
    exact (spanW a r).add_mem (flux_mem a hr _ _) (ih ((lower ℂ r).dualMap f))

theorem moments_mem (a : ℂ) (hr : 2 ≤ r) (f) : pairing (moments a r) f ∈ spanW a r := by
  rw [moments_correction,pairing_add]
  exact (spanW a r).add_mem (pairing_mem _ _) (prefix_mem a hr _ _)

theorem exists_lift (a : ℂ) (hr : 2 ≤ r) :
    ∃ U : ℕ → Space ℂ r, (∀ n, (lower ℂ r ^ r) (U n) = reduced a r n) ∧
      ∀ f, pairing U f ∈ spanW a r := by
  let A := lower ℂ r ^ r
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨R,hR⟩ := g.exists_extend
  refine ⟨fun n => R (reduced a r n), fun n => ?_, fun f => pairing_mem _ (R.dualMap f)⟩
  let v : LinearMap.range A := ⟨_,reduced_mem_range a r n hr⟩
  change A ((R.comp (LinearMap.range A).subtype) v) = v.val
  rw [hR]
  exact congrArg Subtype.val (LinearMap.congr_fun hg v)

def restore (a : ℂ) (U : ℕ → Space ℂ r) (k : ℕ) :=
  (fun n => (lower ℂ r ^ k) (U n)) + prefixSum a r k

theorem restore_mem (a : ℂ) (hr : 2 ≤ r) (U : ℕ → Space ℂ r)
    (hu : ∀ f, pairing U f ∈ spanW a r) (k : ℕ) (f) :
    pairing (restore a U k) f ∈ spanW a r := by
  rw [restore,pairing_add]
  exact (spanW a r).add_mem (hu ((lower ℂ r ^ k).dualMap f)) (prefix_mem a hr _ _)

theorem restore_zero (a : ℂ) (U : ℕ → Space ℂ r) : restore a U 0 = U := by
  ext
  simp [restore,prefixSum,correction]

theorem restore_top (a : ℂ) (U : ℕ → Space ℂ r)
    (hu : ∀ n, (lower ℂ r ^ r) (U n) = reduced a r n) :
    restore a U r = moments a r := by
  unfold restore
  simp_rw [hu]
  exact (moments_correction _).symm

theorem restore_step (a : ℂ) (U : ℕ → Space ℂ r) (k : ℕ) :
    restore a U (k+1) = (fun n => lower ℂ r (restore a U k n)) + flux a r k := by
  funext n
  simp only [restore,Pi.add_apply,prefix_step,pow_succ',End.mul_apply,map_add]
  abel

theorem restore_formula (φ : L →ₗ[K] F) (a : ℂ) (U : ℕ → Space ℂ r) (k : ℕ) :
    value φ (restore a U k) = (lower F r ^ k) (value φ U) +
      correction (fun i => value φ (flux a r i)) k := by
  rw [restore,map_add,value_pow]
  unfold prefixSum
  rw [value_correction]

theorem regular_flux (a : ℂ) (hr : 2 ≤ r) (φ : L →ₗ[K] L)
    (hf : ∀ f, Reg (φ (pairing (reduced a r) f))) (k : ℕ) (f) :
    At (φ (pairing (flux a r k) f)) 0 := by
  rw [pairing_flux]
  apply shifted
  intro j _
  refine (regular_derivatives φ _ (pairing (clipped a r)) (transfer a r).dualMap
    (lower ℂ r).dualMap ((lower ℂ r ^ r) * wrap a r).dualMap hf ?_ ?_ j).2 _
  · intro g
    rw [t_smul]
    exact transfer_series _ _ _ (transfer_zero a hr) (transfer_step a hr) _
  · intro g
    change t * laurentD _ = _
    rw [t_smul,t_smul]
    exact derivative_series _ _ _ _ (by rw [reduced,moments_zero,lower_bottom])
      (reduced_deriv a) _

end
end BinomialPowerSums.SeedDual
