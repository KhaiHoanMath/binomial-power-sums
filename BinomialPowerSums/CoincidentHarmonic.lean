import BinomialPowerSums.CoincidentDigitLifting
import BinomialPowerSums.CoincidentOrdinarySquare

/-! # The harmonic correction to the ordinary Lucas block -/

namespace BinomialPowerSums.Coincident
open Finset Filter PowerSeries Companions ArithmeticTransfer LucasRelations
open scoped PowerSeries
noncomputable section

def harmonicRow {R : Type*} [CommRing R] (r n : ℕ) (w : ℕ → R) : R :=
  (r:R) * ∑ k ∈ range (n+1), (n.choose k : R)^r *
    ((∑ i ∈ range n, w i) - ∑ i ∈ range k, w i)

def harmonicCorrection (r n : ℕ) : ℚ := harmonicRow r n reciprocalWeight

theorem harmonicRow_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r n : ℕ) (w : ℕ → R) :
    φ (harmonicRow r n w) = harmonicRow r n (fun i ↦ φ (w i)) := by
  simp only [harmonicRow, map_mul, map_natCast, map_sum, map_pow, map_sub]

theorem harmonicRow_scale {R : Type*} [CommRing R] (c : R) (r n : ℕ) (w : ℕ → R) :
    harmonicRow r n (fun i ↦ c*w i) = c*harmonicRow r n w := by
  simp only [harmonicRow, ← Finset.mul_sum, ← mul_sub, mul_left_comm _ c]

theorem harmonicRow_congr {R : Type*} [CommRing R] (r n : ℕ) (w v : ℕ → R)
    (h : ∀ i < n, w i=v i) : harmonicRow r n w = harmonicRow r n v := by
  have he (k : ℕ) (hk : k ≤ n) : (∑ i ∈ range k, w i) = ∑ i ∈ range k, v i := by
    exact sum_congr rfl fun i hi ↦ h i ((mem_range.mp hi).trans_le hk)
  rw [harmonicRow, harmonicRow, he n le_rfl]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [he k (mem_range_succ_iff.mp hk)]

theorem harmonicRow_clear (r n M : ℕ) (h : ∀ i < n, i+1 ∣ M) :
    (M:ℚ)*harmonicCorrection r n =
      (harmonicRow r n (fun i ↦ ((M/(i+1):ℕ):ℤ)) : ℤ) := by
  have hm := harmonicRow_map (Int.castRingHom ℚ) r n
    (fun i ↦ ((M/(i+1):ℕ):ℤ))
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hm
  rw [hm, harmonicCorrection, ← harmonicRow_scale]
  apply harmonicRow_congr
  intro i hi
  simp only [reciprocalWeight]
  apply mul_right_cancel₀ (show ((i+1:ℕ):ℚ) ≠ 0 by positivity)
  rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, ← Nat.cast_mul,
    Nat.div_mul_cancel (h i hi)]

theorem harmonicCorrection_integral (r n : ℕ) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℚ) * harmonicCorrection r n = z :=
  ⟨_, harmonicRow_clear r n _ (fun _ hi ↦ succ_dvd_rowLCM hi)⟩

private theorem sparse_sum {R : Type*} [CommRing R] {p N k : ℕ}
    (hp : 0 < p) (hk : k ≤ N) (w : ℕ → R)
    (hw : ∀ i < N, i+1 ≠ p → w i=0) :
    (∑ i ∈ range k, w i) = if p ≤ k then w (p-1) else 0 := by
  split_ifs with h
  · apply sum_eq_single_of_mem (p-1) (mem_range.mpr (by omega))
    intro i hi hn
    apply hw i ((mem_range.mp hi).trans_le hk)
    omega
  · apply sum_eq_zero
    intro i hi
    apply hw i ((mem_range.mp hi).trans_le hk)
    have := mem_range.mp hi
    omega

theorem harmonicRow_prime (p b r : ℕ) (hp : p.Prime) (hb : b < p) (hr : 0 < r)
    (w : ℕ → ZMod p) (hw : ∀ i < p+b, i+1 ≠ p → w i=0) :
    harmonicRow r (p+b) w = (r:ZMod p)*(ordinary r b : ZMod p)*w (p-1) := by
  have hs (k : ℕ) (hk : k ≤ p+b) := sparse_sum hp.pos hk w hw
  have hn : p ≤ p+b := Nat.le_add_right _ _
  have hc (k : ℕ) (hk : k < p) : ((p+b).choose k : ZMod p) = (b.choose k : ZMod p) := by
    simpa only [pow_one, mul_one, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      mul_one] using choose_primePower_blocks p 1 1 0 b k hp (by simpa) (by simpa)
  rw [harmonicRow, hs (p+b) le_rfl, if_pos hn]
  have hcut : (∑ k ∈ range (p+b+1), ((p+b).choose k : ZMod p)^r *
      (w (p-1)-∑ i ∈ range k, w i)) =
      ∑ k ∈ range (b+1), (b.choose k : ZMod p)^r*w (p-1) := by
    calc
      _ = ∑ k ∈ range (b+1), ((p+b).choose k : ZMod p)^r *
          (w (p-1)-∑ i ∈ range k, w i) := by
        symm
        apply sum_subset (range_mono (by omega))
        intro k hk hnb
        have hk' := mem_range_succ_iff.mp hk
        rw [hs k hk']
        by_cases hpk : p ≤ k
        · simp [hpk]
        · have hbk : b < k := by simp only [mem_range] at hnb; omega
          rw [hc k (by omega), Nat.choose_eq_zero_of_lt hbk, Nat.cast_zero,
            zero_pow hr.ne', zero_mul]
      _ = _ := by
        apply sum_congr rfl
        intro k hk
        have hkb := mem_range_succ_iff.mp hk
        rw [hs k (by omega), if_neg (by omega), sub_zero, hc k (by omega)]
  rw [hcut, ← Finset.sum_mul]
  simp only [ordinary, Nat.cast_sum, Nat.cast_pow]
  ring

theorem harmonicCorrection_prime (p b r : ℕ) (hp : p.Prime) (hb : b < p)
    (hr : 0 < r) :
    padicNorm p ((p:ℚ)*harmonicCorrection r (p+b) - (r:ℚ)*(ordinary r b : ℚ)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let M := Nat.lcmUpto (p+b)
  let D := M/p
  have hM : p*D = M := Nat.mul_div_cancel' (Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b)))
  have hD : ¬p ∣ D := by
    have hh := primePower_lcm_unit (a := 1) (N := p+b) hp (by simp) (by
      rw [show 1+1=2 by rfl]; nlinarith [hp.two_le])
    simpa only [pow_one] using hh
  let u (i : ℕ) : ℤ := (M/(i+1):ℕ)
  let w (i : ℕ) : ZMod p := (M/(i+1):ℕ)
  have hw : ∀ i < p+b, i+1 ≠ p → w i=0 := by
    intro i hi hn
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply primePower_lcm_weight_vanishes (a := 1) hp (by simp) hi
    simp only [pow_one]
    intro hh
    have ht := Nat.le_of_dvd (Nat.succ_pos i) hh
    have he : i+1=p := by
      obtain ⟨a, ha⟩ := hh
      have hapos : 0 < a := by nlinarith
      have hale : a < 2 := by nlinarith
      have : a=1 := by omega
      simpa [this] using ha
    exact hn he
  let z := harmonicRow r (p+b) u
  have hz : (M:ℚ)*harmonicCorrection r (p+b) = z :=
    harmonicRow_clear r (p+b) M (fun _ hi ↦ succ_dvd_rowLCM hi)
  have hred : (z : ZMod p) = (r:ZMod p)*(ordinary r b : ZMod p)*(D:ZMod p) := by
    rw [show (z : ZMod p) = harmonicRow r (p+b) w by
      simpa only [z, u, w, Int.coe_castRingHom, Int.cast_natCast] using
        harmonicRow_map (Int.castRingHom (ZMod p)) r (p+b) u]
    rw [harmonicRow_prime p b r hp hb hr w hw]
    simp only [w, D, Nat.sub_add_cancel hp.pos]
  have hdiv : (p:ℤ) ∣ z - (r:ℤ)*(ordinary r b : ℤ)*(D:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero] using hred
  have hh := (padicNorm.int_lt_one_iff _).mpr hdiv
  have he : ((z-(r:ℤ)*(ordinary r b : ℤ)*(D:ℤ):ℤ):ℚ) =
      (D:ℚ)*((p:ℚ)*harmonicCorrection r (p+b)-(r:ℚ)*(ordinary r b : ℚ)) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, ← hz, ← hM, Nat.cast_mul]
    ring
  rwa [he, padicNorm.mul, (padicNorm.nat_eq_one_iff _).mpr hD, one_mul] at hh

theorem harmonicCorrection_tracks (r b : ℕ) (hr : 0 < r) :
    Tracks (fun p ↦ (p:ℚ)*harmonicCorrection r (p+b))
      ((r:ℚ)*(ordinary r b : ℚ)) := by
  filter_upwards [eventually_gt_atTop b] with p hb hp
  exact harmonicCorrection_prime p b r hp hb hr

end
end BinomialPowerSums.Coincident
