import BinomialPowerSums.SignedCompleteMarker

/-!
# Prime residues of the two directions

Division by the seed does not change the first marked residue. The Euler
row starts one index later, with the extra factor given by the first
coefficient of the odd multiplier.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Filter Companions Coincident DigitTangent SignedHarmonicDigits
  SignedFreedom.Digits ArithmeticTransfer AperyConstants
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 550000

variable {p s j : ℕ} {f g : ℚ⟦X⟧}

def Good (p : ℕ) (f : ℚ⟦X⟧) : Prop := ∀ i < p, padicNorm p (coeff i f) ≤ 1

theorem Good.mul (hp : p.Prime) (hf : Good p f) (hg : Good p g) : Good p (f*g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [coeff_mul]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨a,b⟩ hab
  have he : a+b=n := mem_antidiagonal.mp hab
  rw [padicNorm.mul]
  exact mul_le_one₀ (hf _ (by omega)) (padicNorm.nonneg _) (hg _ (by omega))

theorem Good.sub (hp : p.Prime) (hf : Good p f) (hg : Good p g) : Good p (f-g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [map_sub]
  exact padicNorm.sub.trans (max_le (hf _ hn) (hg _ hn))

private theorem mark_before (hp : p.Prime) (r d : ℕ) : Good p (M r d) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  obtain ⟨z,hz,_⟩ := lift_marked hp hn r d
  have hu : padicNorm p ((OrdinarySquare.den p : ℚ)^d) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (OrdinarySquare.den p^d)).mpr
      (fun h ↦ OrdinarySquare.den_unit hp (hp.dvd_of_dvd_pow h))
  have hh := padicNorm.of_int (p:=p) z
  rw [← hz,padicNorm.mul,hu,one_mul] at hh
  rw [M,coeff_mk]
  exact hh

theorem marked_before (hp : p.Prime) (s d : ℕ) : Good p (marked s d) :=
  Good.mul hp (Good.sub hp (mark_before hp _ _)
    (Good.mul hp (mark_before hp _ _) (before s d hp)))
      (fun _ _ ↦ inverse_integral _ _ _ hp)

theorem marked_initial (s j : ℕ) (hj : 0 < j) :
    coeff 0 (marked s (2*j)) = 0 ∧ coeff 1 (marked s (2*j)) = HalfBlocks.amp s j := by
  have hz : constantCoeff (value s (2*j)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,(initial s j hj).1]
  have hm : constantCoeff (M (s+1) (2*j)) = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,M_at_zero,if_neg (by omega)]
  have hm' : constantCoeff (M (s+1) 0) = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,M_at_zero,if_neg (by decide)]
  constructor
  · simp [coeff_zero_eq_constantCoeff_apply,marked,hz,hm]
  · simp only [marked,coeff_one_mul,map_sub,map_mul,hz,hm,hm',inv_zero,marker_one s j hj]
    unfold HalfBlocks.amp
    ring

private theorem residual (hp : p.Prime) (hf : Good p f) (hg : Good p g)
    (hf₀ : coeff 0 f = 0) :
    padicNorm p (coeff p (f*g) - coeff p f * coeff 0 g) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [coeff_mul,← sum_erase_add _ _ (show (p,0) ∈ antidiagonal p from
    mem_antidiagonal.mpr (by simp)),add_sub_cancel_right]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨a,b⟩ hab
  obtain ⟨hne,hmem⟩ := mem_erase.mp hab
  have he : a+b=p := mem_antidiagonal.mp hmem
  by_cases hz : a=0
  · simp [hz,hf₀]
  have ha : a<p := by
    by_contra! h
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [padicNorm.mul]
  exact mul_le_one₀ (hf _ ha) (padicNorm.nonneg _) (hg _ (by omega))

theorem marked_tracks (s j : ℕ) (hs : 1 ≤ s) (hj : 0 < j) :
    Tracks (fun p ↦ (p:ℚ)^(2*j-1) * coeff p (marked s (2*j))) (HalfBlocks.amp s j) := by
  filter_upwards [marked_raw_tracks s j hs hj] with p hh hp
  let : Fact p.Prime := ⟨hp⟩
  have hm := marked_before hp s (2*j)
  have he := residual hp hm (show Good p (seed s) by
    intro i _; rw [coeff_seed]; exact padicNorm.of_int _) (marked_initial s j hj).1
  rw [←S_seed,S_at_zero,if_pos rfl,mul_one,S_seed,mul_comm (marked _ _)] at he
  have ht := residual hp (mark_before hp (s+1) 0) (before s (2*j) hp)
    (by rw [M_at_zero,if_neg (by decide)])
  rw [(initial s j hj).1,mul_zero,sub_zero] at ht
  have hb := scale_small hp (show 0 < 2*j-1 by omega)
    (padicNorm.nonarchimedean.trans (max_le he ht))
  have h := padicNorm.sub.trans_lt (max_lt (hh hp) hb)
  rw [seed_marked s (2*j),map_add] at h
  apply lt_of_eq_of_lt _ h
  congr 1
  ring

theorem euler_tracks (s j : ℕ) (hs : 1 ≤ s) (hj : 0 < j) :
    Tracks (fun p ↦ (p:ℚ)^(2*j-1) * coeff (p+1) (euler (value s (2*j))))
      (-2*((s:ℚ)+1)*HalfBlocks.amp s j) := by
  have h₁ : Tracks (fun p ↦ (p:ℚ)^(2*j-1) * coeff (p+1) (value s (2*j)))
      (-2*((s:ℚ)+1)*HalfBlocks.amp s j) := by
    filter_upwards [eventually_gt_atTop 2] with p ho hp
    have hb : 1 < p := by omega
    have hh := (corrected hp ho hs (2*j)).error (p*1+1) (by nlinarith)
    have hn : ¬p ∣ p*1+1 := by
      rw [mul_one]
      intro h
      have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_right (dvd_refl p)).mp h)
      omega
    rw [map_sub,coeff_C_mul,map_sub,coeff_C_mul,coeff_expand_of_not_dvd _ _ _ hn,sub_zero,
      map_add,first_block (a:=1) hp hb _ _ (by
        intro n hn; rw [coeff_euler,show n=0 by omega,Nat.cast_zero,zero_mul]),
      first_block (a:=1) hp hb _ _ (by
        intro n hn; rw [show n=0 by omega,(marked_initial s j hj).1]),
      coeff_euler,(initial s j hj).2.1,mul_zero,mul_zero,zero_add,
      factor_coeff _ hp _ hb,(marked_initial s j hj).2,mul_one] at hh
    have hp' : coeff 1 (inverse s * profile s true) = -2*((s:ℚ)+1) := by
      norm_num [profile,coeff_one_mul,inv_zero,coeff_zero_eq_constantCoeff_apply,
        oddH,SignedFreedom.Digits.harmonic,reciprocalWeight,sum_range_succ]
      ring
    rw [hp',show (p:ℚ)^(2*j) = p * (p:ℚ)^(2*j-1) by
      rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*j)],
      mul_assoc (p:ℚ),inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne_zero)] at hh
    exact hh
  simpa only [coeff_euler,Nat.cast_add,Nat.cast_one,zero_add,one_mul,mul_left_comm] using
    (Tracks.prime.add (Tracks.const 1)).mul h₁

end
end BinomialPowerSums.SignedComplete
