import BinomialPowerSums.SignedCompleteResidues

/-!
# Nonvanishing for all distinct signed indices

The coefficient of degree three alone is unnecessary. At index `p+2`
the higher of two different weights dominates. The residue would vanish
only if the first seed coefficient were exactly the exponent times
the marked amplitude. The strict binomial bound rules this out.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Filter Companions Coincident SignedHarmonicDigits
  SignedFreedom.Digits ArithmeticTransfer AperyConstants
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 600000

variable {s j k : ℕ}

private theorem two_terms (s j k : ℕ) (hj : 0 < j) (hk : 0 < k) {p : ℕ}
    (hp : p.Prime) (ho : 2 < p) :
    let f := euler (value s (2*j))
    let g := marked s (2*k)
    padicNorm p (coeff (p+2) (f*g) -
      (coeff (p+1) f * coeff 1 g + coeff 2 f * coeff p g)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  intro f g
  have ht : (2,p) ∈ antidiagonal (p+2) := mem_antidiagonal.mpr (by simp [add_comm])
  have ht' : (p+1,1) ∈ (antidiagonal (p+2)).erase (2,p) :=
    mem_erase.mpr ⟨by simp; omega,mem_antidiagonal.mpr (by simp)⟩
  rw [coeff_mul,←sum_erase_add _ _ ht,←sum_erase_add _ _ ht',add_assoc,add_sub_cancel_right]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨a,b⟩ hab
  obtain ⟨h₁,h'⟩ := mem_erase.mp hab
  obtain ⟨h₂,hmem⟩ := mem_erase.mp h'
  have he : a+b=p+2 := mem_antidiagonal.mp hmem
  by_cases ha : a < 2
  · interval_cases a
    · simp [f,coeff_euler]
    · simp [f,coeff_euler,(initial s j hj).2.1]
  by_cases hb : b=0
  · simp [hb,g,(marked_initial s k hk).1]
  have ha' : a≤p := by
    by_contra! h
    exact h₁ (Prod.ext (by dsimp; omega) (by dsimp; omega))
  have hb' : b<p := by
    by_contra! h
    exact h₂ (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rcases ha'.eq_or_lt with h|h
  · obtain ⟨l,hl⟩ := hp.odd_of_ne_two ho.ne'
    unfold f
    rw [coeff_euler,h,←expansion_folded,hl,coeff_evenExpansion_odd,mul_zero,zero_mul]
    simp
  unfold f
  rw [coeff_euler,padicNorm.mul,padicNorm.mul]
  exact mul_le_one₀ (mul_le_one₀ (padicNorm.of_nat a) (padicNorm.nonneg _)
    (before s _ hp a h)) (padicNorm.nonneg _) (marked_before hp _ _ _ hb')

private theorem products (s j k m : ℕ) (hj : 0 < j) (hk : 0 < k) (hm : 0 < m)
    (a b : ℚ)
    (ha : Tracks (fun p ↦ (p:ℚ)^m * coeff (p+1) (euler (value s (2*j)))) a)
    (hb : Tracks (fun p ↦ (p:ℚ)^m * coeff p (marked s (2*k))) b) :
    Tracks (fun p ↦ (p:ℚ)^m * coeff (p+2) (euler (value s (2*j)) * marked s (2*k)))
      (a * HalfBlocks.amp s k + (-2 * alternatingCompanion (s+1) j 1) * b) := by
  have ht := (ha.mul (Tracks.const (coeff 1 (marked s (2*k))))).add
    ((Tracks.const (coeff 2 (euler (value s (2*j))))).mul hb)
  rw [(marked_initial s k hk).2,coeff_euler,(initial s j hj).2.2,Nat.cast_ofNat,
    mul_neg,←neg_mul] at ht
  filter_upwards [ht,eventually_gt_atTop 2] with p h ho hp
  let : Fact p.Prime := ⟨hp⟩
  have hu := scale_small hp hm (two_terms s j k hj hk hp ho)
  have hv := padicNorm.nonarchimedean.trans_lt (max_lt (h hp) hu)
  apply lt_of_eq_of_lt _ hv
  congr 1
  rw [(marked_initial s k hk).2,coeff_euler _ 2,(initial s j hj).2.2,Nat.cast_ofNat]
  ring

theorem det_ne (hs : 3 ≤ s) (hj : 0 < j) (hjk : j < k) (hk : k < (s+1)/2) :
    det s (2*j) (2*k) ≠ 0 := by
  have hk' := hj.trans hjk
  have hw : 2*j-1 < 2*k-1 := by omega
  have hm : 0 < 2*k-1 := by omega
  have he := products s j k _ hj hk' hm _ _
    (Tracks.higher_weight hw (euler_tracks s j (by omega) hj))
    (marked_tracks s k (by omega) hk')
  have hu := products s k j _ hk' hj hm _ _
    (euler_tracks s k (by omega) hk')
    (Tracks.higher_weight hw (marked_tracks s j (by omega) hj))
  intro h
  have heq := sub_eq_zero.mp h
  rw [heq] at he
  have hz := (he.add ((Tracks.const (-1)).mul hu)).zero_of_eventually_zero
    (Filter.Eventually.of_forall fun _ _ ↦ by ring)
  have ha := HalfBlocks.amp_pos hk
  have hb := strict_gap s j hj (by omega)
  nlinarith [mul_lt_mul_of_pos_right hb ha]

end
end BinomialPowerSums.SignedComplete
