import BinomialPowerSums.CompleteMixedExpansion
import BinomialPowerSums.CompleteMixedProfiles

/-!
# A common second digit for both signs

Even coefficients of a putative relation amongst the multipliers give
a relation on the mixed logarithmic profiles. Having eliminated the
ordinary part, we use the signed profile theorem on the remaining sum.
This keeps a separate ordinary direction and two signed directions at
each index. It also separates the ordinary exponent `s` from the
signed exponent `s+1`, even when both occur at the same digit.
-/

namespace BinomialPowerSums.CompleteMixed

open Finset Filter PowerSeries Coincident DigitTangent SignedFreedom.Digits AperyConstants
open SignedHarmonicDigits (inverse)
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 560000

abbrev Slots (ι : Type*) := ι ⊕ (ι × Bool)

variable {ι : Type*} {e : ι → Exponent}

def symbol (e : ι → Exponent) : Slots ι → ℚ⟦X⟧
  | .inl i => evenExpansion (HarmonicDigits.normalized (e i).val)
  | .inr (i,b) => inverse (e i).val * SignedComplete.profile (e i).val b

def kernel (e : ι → Exponent) (p : ℕ) (hp : p ≠ 0) : Slots ι → ℚ⟦X⟧
  | .inl i => evenExpansion (multiplier (e i).val p hp)
  | .inr (i,b) => SignedComplete.factor (e i).val p hp (SignedComplete.profile (e i).val b)

theorem kernel_coeff {p b : ℕ} (hp : p.Prime) (hb : b < p) (i : Slots ι) :
    coeff b (kernel e p hp.ne_zero i) = coeff b (symbol e i) := by
  rcases i with i|⟨i,k⟩
  · exact ordinary_factor hp.ne_zero hb _
  · exact SignedComplete.factor_coeff _ hp _ hb

variable [Fintype ι]

theorem symbol_independent (he : Function.Injective e) : LinearIndependent ℚ (symbol e) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  rw [Fintype.sum_sum_type] at h
  have hlow : ∀ i, a (.inl i) = 0 := by
    let v : ι × Bool → Tag := fun z ↦ (e z.1,z.2)
    have hv : Function.Injective v := fun _ _ h ↦
      Prod.ext (he (congrArg Prod.fst h)) (congrArg (fun t : Tag ↦ t.2) h)
    let c : ι × Bool → ℚ := fun z ↦ if z.2 then a (.inr (z.1,false)) else a (.inl z.1)
    have hc : ∑ z, c z • profile (v z) = 0 := by
      ext n
      apply mul_left_cancel₀ (show (-1:ℚ)^n ≠ 0 by simp)
      have hh := congrArg (coeff (2*n)) h
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,symbol,SignedComplete.profile,if_true,
        Bool.false_eq_true,if_false,map_sum,map_add,coeff_smul,smul_eq_mul,
        SignedComplete.odd_low_even,SignedComplete.log_low_even,coeff_evenExpansion,
        mul_zero,zero_add,map_zero] at hh
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,c,v,profile,if_true,Bool.false_eq_true,
        if_false,map_sum,map_add,coeff_smul,smul_eq_mul,map_zero,mul_zero,mul_sum,mul_add,
        sum_add_distrib]
      simpa only [mul_left_comm,add_comm] using hh
    exact fun i ↦ Fintype.linearIndependent_iff.mp (joint.comp v hv) c hc (i,false)
  simp only [hlow,zero_smul,sum_const_zero,zero_add] at h
  have hs := SignedComplete.profile_independent (fun i ↦ (e i).val)
    (fun i ↦ (e i).property) (fun i j heq ↦ he (Subtype.ext heq))
  rintro (i|i)
  · exact hlow i
  · exact Fintype.linearIndependent_iff.mp hs (fun z ↦ a (.inr z)) h i

def action (e : ι → Exponent) (p : ℕ) (hp : p ≠ 0) (t : Slots ι → ℚ⟦X⟧) :=
  ∑ i, kernel e p hp i * expand p hp (t i)

def Law (e : ι → Exponent) (d : ℕ) (f : ℚ⟦X⟧) (t : Slots ι → ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
    Approx p (C ((p:ℚ)^d)*f) (expand p hp.ne_zero f) (action e p hp.ne_zero t)

variable {t u : Slots ι → ℚ⟦X⟧} {d k : ℕ} {f g : ℚ⟦X⟧}

theorem Law.leading (h : Law e d f t) : Leading d f := by
  filter_upwards [h] with p hh hp
  have hs := (hh hp).first hp
  refine ⟨hs,?_⟩
  simpa only [sub_add_cancel] using hs.bounded.add hp (hh hp).base

theorem action_first {p a b : ℕ} (hp : p.Prime) (hb : b < p)
    (hz : ∀ i n, n < a → coeff n (t i) = 0) :
    coeff (p*a+b) (action e p hp.ne_zero t) =
      coeff b (∑ i, (coeff a (t i)) • symbol e i) := by
  rw [action,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [first_block hp hb _ _ (hz i),kernel_coeff hp hb,coeff_smul,smul_eq_mul,mul_comm]

theorem Law.zero_tangent (he : Function.Injective e) (h : Law e d 0 t) : t = 0 := by
  have hi := symbol_independent he
  have hz (a : ℕ) (i : Slots ι) : coeff a (t i) = 0 := by
    induction a using Nat.strong_induction_on generalizing i with
    | h a ih =>
      have hm : ∑ i, coeff a (t i) • symbol e i = 0 := by
        ext b
        rw [map_zero]
        apply ArithmeticTransfer.Tracks.zero_of_eventually_zero (x := fun _ ↦ 0) _
          (Filter.Eventually.of_forall fun _ _ ↦ rfl)
        filter_upwards [h,eventually_gt_atTop (a+b)] with p hh hbig hp
        have hn : p*a+b < p^2 := by
          have h := OrdinarySquare.digits_le (by omega : a < p) (by omega : b < p)
          have hp2 := pow_pos hp.pos 2
          omega
        have hv := (hh hp).error _ hn
        rw [mul_zero,map_zero,sub_zero,mul_zero,map_sub,map_zero,
          action_first hp (by omega : b < p) (fun j n hlt ↦ ih n hlt j)] at hv
        exact hv
      exact Fintype.linearIndependent_iff.mp hi (fun j ↦ coeff a (t j)) hm i
  funext i
  ext a
  rw [Pi.zero_apply,map_zero,hz]

section
variable [DecidableEq ι]

def ordinaryVector (e : ι → Exponent) (i : ι) (j : ℕ) : Slots ι → ℚ⟦X⟧ :=
  Sum.elim (fun l ↦ if l = i then evenExpansion (euler (ratio (e i).val j)) else 0) 0

def signedVector (e : ι → Exponent) (i : ι) (j : ℕ) : Slots ι → ℚ⟦X⟧ :=
  Sum.elim 0 (SignedComplete.vector (fun i ↦ (e i).val) i (2*j))

theorem Law.ordinary (i : ι) (j : ℕ) :
    Law e (2*j) (evenExpansion (ratio (e i).val j)) (ordinaryVector e i j) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  simp only [action,Fintype.sum_sum_type,ordinaryVector,Sum.elim_inr,Sum.elim_inl,
    Pi.zero_apply,map_zero,mul_zero,sum_const_zero,add_zero]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl]
    exact ordinary_approx (e i).property hp ho j
  · intro k _ h
    rw [if_neg h,map_zero,mul_zero]

theorem Law.signed (i : ι) (j : ℕ) :
    Law e (2*j) (SignedComplete.value (e i).val (2*j)) (signedVector e i j) := by
  have h := SignedComplete.Law.value (e:=fun i ↦ (e i).val) i
    (by have := (e i).property; omega) (2*j)
  filter_upwards [h] with p h' hp
  simp only [action,Fintype.sum_sum_type,signedVector,Sum.elim_inr,Sum.elim_inl,
    Pi.zero_apply,map_zero,mul_zero,sum_const_zero,zero_add]
  exact h' hp

end

end
end BinomialPowerSums.CompleteMixed
