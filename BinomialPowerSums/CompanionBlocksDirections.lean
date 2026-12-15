import BinomialPowerSums.GeneralCompanionAnchorFirst
import BinomialPowerSums.CoincidentOrdinaryTriple
import BinomialPowerSums.CoincidentMixedInvariants

/-!
# A second operation on normalized companion coordinates

The Leibniz direction obtained from twice the second full-prime block
minus the iterated first block kills the harmonic velocities. On the
normalized first-companion differences it measures a strictly increasing
function of the exponent. Thus it detects information that the first
operation alone loses.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

open Filter OrdinaryBlocks CoincidentConvexity

/-- Only the second Leibniz direction is used as the output of this
partial operation. The first direction may vary with the input. -/
def second : PartialPrimeFlow.Operation where
  graph x b := ∃ a, Directions x a b
  zero := ⟨_, Directions.const (zero_mem _)⟩
  add := by
    rintro x a y b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.add hv⟩
  mul := by
    rintro x a y b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.mul hv⟩
  zero_image := by
    rintro a ⟨u,hu⟩
    exact hu.zero.2

theorem second_silent : second.Silent seedCoefficientRing := by
  intro c hc φ
  exact ⟨_,Directions.const (project_mem (seedCoefficientRing_le hc) φ)⟩

theorem second_constant (q : ℚ) : second.graph (C q) 0 :=
  ⟨_,Directions.const (FullPrimeBlocks.rational_constant_mem q)⟩

theorem second_sub {x y a b : ℚ⟦X⟧}
    (hx : second.graph x a) (hy : second.graph y b) :
    second.graph (x-y) (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,zero_mul,zero_add,sub_eq_add_neg] using
    second.add hx (second.mul (second_constant (-1)) hy)

/-- The harmonic digit law has weight at most one even in the second
block. -/
theorem second_harmonic {f : ℚ⟦X⟧} {q : ℚ} (hf : EventualDigitLaw f)
    (hf₀ : FullPrimeBlocks.First f (C q)) : second.graph f 0 := by
  refine ⟨C q,0,0,⟨hf₀,?_⟩,FullPrimeBlocks.First.rational_constant q,by simp⟩
  intro n
  filter_upwards [hf,rational_norm_le_one (coeff 2 f),eventually_gt_atTop (n+4)]
    with p h h₂ ho hp
  let : Fact p.Prime := ⟨hp⟩
  have hh := h hp (2*p+n) (by nlinarith)
  have hd : (2*p+n)/p=2 := by
    rw [Nat.mul_comm 2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega),add_zero]
  rw [hd] at hh
  have ht : padicNorm p (if p ∣ 2*p+n then coeff 2 f else 0) ≤ 1 := by
    split_ifs
    · exact h₂ hp
    · simp
  have hm : padicNorm p ((p:ℚ)*coeff (2*p+n) f) ≤ 1 := by
    simpa only [sub_add_cancel] using padicNorm.nonarchimedean.trans (max_le hh.le ht)
  simp only [w,m,map_zero,sub_zero,sq,mul_assoc]
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hm).trans_lt (w_small hp)

/-- Zero-constant odd harmonic invariants also survive this operation. -/
theorem second_odd {f : ℚ⟦X⟧} (hf : OddDigitLaw.EventualLaw f)
    (hz : coeff 0 f=0) : second.graph f 0 := by
  refine ⟨0,0,0,⟨CrossConstants.odd_full_constant hf hz,?_⟩,
    (Both.const (zero_mem _)).toFirst,by simp⟩
  intro n
  filter_upwards [hf,eventually_gt_atTop (2*n+6)] with p h ho hp
  let : Fact p.Prime := ⟨hp⟩
  have hh := h hp (2*p+n) (by nlinarith)
  have hd : ¬p ∣ 2*(2*p+n)+1 := by
    intro hdiv
    rw [show 2*(2*p+n)+1=p*4+(2*n+1) by ring] at hdiv
    have := Nat.le_of_dvd (by omega : 0 < 2*n+1)
      ((Nat.dvd_add_right (dvd_mul_right p 4)).mp hdiv)
    omega
  simp only [if_neg hd,mul_zero,sub_zero] at hh
  simp only [w,m,map_zero,sub_zero,sq,mul_assoc]
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hh.le).trans_lt (w_small hp)

/-- Height after correcting the iterated first derivative. -/
def response (r : ℕ) : ℚ := 2*height r-r

theorem response_strict {r s : ℕ} (hr : 3 ≤ r) (hrs : r < s) :
    response r < response s := by
  have h : StrictMono (fun i : ℕ => response (i+3)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hv := slope_lt (m:=1) (n:=n+3) (by decide) (by omega)
    have : height (1+1)-height 1=1/2 := by norm_num [height]
    change response (n+3) < response (n+3+1)
    unfold response
    rw [Nat.cast_add (n+3) 1,Nat.cast_one]
    linarith
  simpa only [Nat.sub_add_cancel hr,Nat.sub_add_cancel (by omega : 3 ≤ s)] using
    h (by omega : r-3<s-3)

private theorem second_scaling (s : ℕ) :
    second.graph (HarmonicDigits.scaling s) 0 :=
  ⟨0,0,0,scaling_const s,(Both.const (zero_mem _)).toFirst,by simp⟩

theorem second_coordinate (s : ℕ) (hs : 1 ≤ s) :
    second.graph (coordinate 1 s) (C (response (s+1)-response 3)) := by
  have hw : second.graph (W 2 s 1) (C (2*γ 2 s-δ 2 s)*(F 2*F s)) :=
    ⟨_,W_directions 2 s (by decide) hs⟩
  have hc : coordinate 1 s = Y s := by
    unfold coordinate HigherIndex.scaling Y HarmonicDigits.scaling
    have he (i : ℕ) : HigherIndex.amplitude i 1=α i := rfl
    rw [he,he]
    norm_num
  have hx : 4*α 2*α s ≠ 0 := by rw [alpha_formula,alpha_formula]; positivity
  have hv : (4*α 2*α s)⁻¹*(2*γ 2 s-δ 2 s) = response (s+1)-response 3 := by
    rw [inv_mul_eq_iff_eq_mul₀ hx]
    simp only [γ,δ,first_alpha,beta_height,response,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have h3 : inverse 3*F 2=1 := by rw [seed_eq]; exact inverse_seed 3
  have ht : inverse (s+1)*F s=1 := by rw [seed_eq]; exact inverse_seed (s+1)
  rw [hc]
  convert second.mul (second_scaling s) hw using 1
  · rfl
  rw [zero_mul,zero_add,HarmonicDigits.scaling,← hv,map_mul C ((4*α 2*α s)⁻¹)]
  calc
    _ = C ((4*α 2*α s)⁻¹)*C (2*γ 2 s-δ 2 s)*
          ((inverse 3*F 2)*(inverse (s+1)*F s)) := by rw [h3,ht,mul_one,mul_one]
    _ = _ := by ring

end
end BinomialPowerSums.Coincident.CompanionBlocks
