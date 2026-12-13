import BinomialPowerSums.HalfPairDrop

/-! # Distinct slopes force a strict jump in the cancelling combination -/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries PrimeJet Filter Finset ArithmeticTransfer
open scoped PowerSeries
noncomputable section

def leading (s j : ℕ) := amp s j * coeff 0 (H s)

def Slope (s j : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    padicNorm p (((p:ℚ)^(2*j-1)*coeff (edge p) (row s j) -
      signAt p * leading s j * (1+(p:ℚ)*s/2)) / p) < 1

def leadCross (s t j p : ℕ) :=
  leading t j * coeff (edge p) (row s j) - leading s j * coeff (edge p) (row t j)

theorem coeff_edge (x h : ℚ⟦X⟧) (N : ℕ) :
    coeff N (x*h) = coeff N (cut N x*h) + coeff N x * coeff 0 h := by
  have hm : (N,0) ∈ antidiagonal N := mem_antidiagonal.mpr (Nat.add_zero _)
  rw [coeff_mul,coeff_mul,← sum_erase_add _ _ hm,← sum_erase_add _ _ hm]
  simp only [coeff_cut,lt_self_iff_false,if_false,zero_mul,add_zero]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  obtain ⟨hne,hh⟩ := mem_erase.mp hij
  have he : i+j=N := mem_antidiagonal.mp hh
  have hi : i < N := by
    by_contra! h
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  simp only [if_pos hi]

theorem coeff_cross (s t j p : ℕ) :
    coeff (edge p) (cross s t j) =
      coeff (edge p) (smallCross s t j (edge p)) + leadCross s t j p := by
  simp only [cross,smallCross,leadCross,leading,map_sub,coeff_C_mul]
  rw [coeff_edge (row s j),coeff_edge (row t j)]
  ring

private theorem lead_norm {p : ℕ} {a b x y u v z q : ℚ} (hp : p.Prime)
    (ha : padicNorm p a ≤ 1) (hb : padicNorm p b ≤ 1)
    (hx : padicNorm p ((p*q*x-z*a*(1+p*u/2))/p) < 1)
    (hy : padicNorm p ((p*q*y-z*b*(1+p*v/2))/p) < 1) :
    padicNorm p (q*(b*x-a*y)-z*(a*b*(u-v)/2)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show q*(b*x-a*y)-z*(a*b*(u-v)/2) =
      b*((p*q*x-z*a*(1+p*u/2))/p)+(-a)*((p*q*y-z*b*(1+p*v/2))/p) by field_simp; ring]
  apply lt_of_le_of_lt padicNorm.nonarchimedean
  rw [padicNorm.mul,padicNorm.mul,padicNorm.neg]
  exact max_lt ((mul_le_of_le_one_left (padicNorm.nonneg _) hb).trans_lt hx)
    ((mul_le_of_le_one_left (padicNorm.nonneg _) ha).trans_lt hy)

variable {s t j : ℕ}

theorem leading_ne (hj : j < (s+1)/2) : leading s j ≠ 0 := by
  rw [leading,coeff_zero_eq_constantCoeff,H_zero]
  exact mul_ne_zero (amp_pos hj).ne' (mul_ne_zero (by norm_num) (by positivity))

private theorem lead_peak (hst : s < t) (hj : 2 ≤ j) (hjs : j < (s+1)/2)
    (hu : Slope s j) (hv : Slope t j) :
    ∀ᶠ p in atTop, Nat.Prime p → 2*j-3 < denExponent p (leadCross s t j p) := by
  let c := leading s j * leading t j * ((s:ℚ)-t)/2
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero
    (mul_ne_zero (leading_ne hjs) (leading_ne (by omega)))
    (sub_ne_zero.mpr (by exact_mod_cast hst.ne))) (by norm_num)
  filter_upwards [hu,hv,(Tracks.const (leading s j)).integral,
    (Tracks.const (leading t j)).integral,(Tracks.const c⁻¹).integral]
    with p hs ht ha hb hd hp
  let : Fact p.Prime := ⟨hp⟩
  specialize hs hp
  specialize ht hp
  have hq : (p:ℚ)^(2*j-1) = p*(p:ℚ)^(2*j-2) := by
    rw [show 2*j-1=2*j-2+1 by omega,pow_succ']
  rw [hq] at hs ht
  have h : padicNorm p ((p:ℚ)^(2*j-2) * leadCross s t j p - signAt p*c) < 1 :=
    lead_norm hp (ha hp) (hb hp) hs ht
  by_contra! hle
  have hl := (scale_lt_iff hp (show 0 < 2*j-2 by omega) _).mpr
    (show denExponent p (leadCross s t j p) < 2*j-2 by omega)
  have hh : padicNorm p (signAt p*c) < 1 := by
    have hn := max_lt h hl
    rw [← padicNorm.neg,show -(signAt p*c) = ((p:ℚ)^(2*j-2)*leadCross s t j p-signAt p*c)
      + -((p:ℚ)^(2*j-2)*leadCross s t j p) by ring]
    apply lt_of_le_of_lt padicNorm.nonarchimedean
    rw [padicNorm.neg]
    exact hn
  have hh' := (mul_le_of_le_one_right (padicNorm.nonneg _) (hd hp)).trans_lt hh
  rw [← padicNorm.mul,mul_assoc,mul_inv_cancel₀ hc,mul_one,norm_sign p hp] at hh'
  exact (lt_irrefl _) hh'

theorem cross_jump (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j) (hjs : j < (s+1)/2)
    (hu : Slope s j) (hv : Slope t j) : WeakJump edge (2*j-3) (cross s t j) := by
  filter_upwards [lead_peak hst hj hjs hu hv,small_cross_bound hs hst hj hjs 0]
    with p h₁ h₂ hp
  have ho : 3*0 < edge p := by have := hp.two_le; simp only [edge,front]; omega
  specialize h₂ hp ho
  constructor
  · intro n hn
    rw [before_cross _ _ _ _ _ hn]
    exact (h₂ n hn.le).trans (by unfold allowance; split <;> omega)
  · have hx := h₂ (edge p) le_rfl
    have hd : allowance (edge p) 1 (edge p) ≤ 2*j-3 := by unfold allowance; split <;> omega
    rw [coeff_cross,denExponent_add_eq p (hx.trans_lt (hd.trans_lt (h₁ hp)))]
    exact h₁ hp

end
end BinomialPowerSums.HalfBlocks
