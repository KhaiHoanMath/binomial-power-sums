import BinomialPowerSums.SignedCompleteProfiles

/-!
# Separate signed Jacobian equations

In each weighted homogeneous relation one obtains two independent
equations per exponent. The proof follows the digit argument for
ordinary rows with a pair of multipliers indexed by parity. The
Jacobian `direction` and the leading-weight extraction are shared.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Filter Coincident DigitTangent SignedHarmonicDigits
  SignedFreedom.Digits AperyConstants
open scoped PowerSeries
noncomputable section

variable {ι κ : Type*} [Fintype ι]
variable {e : ι → ℕ} {t u : ι × Bool → ℚ⟦X⟧} {d k : ℕ} {f g : ℚ⟦X⟧}

def action (e : ι → ℕ) (p : ℕ) (hp : p ≠ 0) (t : ι × Bool → ℚ⟦X⟧) :=
  ∑ i : ι × Bool, factor (e i.1) p hp (profile (e i.1) i.2) * expand p hp (t i)

def Law (e : ι → ℕ) (d : ℕ) (f : ℚ⟦X⟧) (t : ι × Bool → ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
    Approx p (C ((p:ℚ)^d)*f) (expand p hp.ne_zero f) (action e p hp.ne_zero t)

theorem Law.leading (h : Law e d f t) : Leading d f := by
  filter_upwards [h] with p hh hp
  have hs := (hh hp).first hp
  refine ⟨hs,?_⟩
  simpa only [sub_add_cancel] using hs.bounded.add hp (hh hp).base

theorem action_first {p a b : ℕ} (hp : p.Prime) (hb : b < p)
    (hz : ∀ i n, n < a → coeff n (t i) = 0) :
    coeff (p*a+b) (action e p hp.ne_zero t) =
      coeff b (∑ i, (coeff a (t i)) • (inverse (e i.1) * profile (e i.1) i.2)) := by
  rw [action,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [first_block hp hb _ _ (hz i),factor_coeff _ hp _ hb,coeff_smul,smul_eq_mul,mul_comm]

theorem Law.zero_tangent (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (h : Law e d 0 t) : t = 0 := by
  classical
  have hi := profile_independent e hr he
  have hz (a : ℕ) (i : ι × Bool) : coeff a (t i) = 0 := by
    induction a using Nat.strong_induction_on generalizing i with
    | h a ih =>
      have hm : ∑ i, coeff a (t i) • (inverse (e i.1) * profile (e i.1) i.2) = 0 := by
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

theorem Law.add (hf : Law e d f t) (hg : Law e d g u) : Law e d (f+g) (t+u) := by
  filter_upwards [hf,hg] with p h₁ h₂ hp
  simpa only [action,map_add,mul_add,Pi.add_apply,sum_add_distrib] using (h₁ hp).add hp (h₂ hp)

theorem Law.mul (hf : Law e d f t) (hg : Law e k g u) :
    Law e (d+k) (f*g) (fun i ↦ t i*g+f*u i) := by
  filter_upwards [hf,hg] with p h₁ h₂ hp
  have hv := (h₁ hp).mul hp (h₂ hp)
  rw [pow_add,map_mul,map_mul,mul_mul_mul_comm (C ((p:ℚ)^d))]
  convert hv using 1
  simp only [action,map_add,map_mul,mul_add,sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    mul_assoc,mul_left_comm]

theorem Law.constant (q : ℚ) : Law e 0 (C q) 0 := by
  filter_upwards [HarmonicDigits.rational_norm_le_one q] with p hh hp
  simpa only [action,Pi.zero_apply,map_zero,mul_zero,sum_const_zero,pow_zero,map_one,
    one_mul,expand_C] using Approx.exact (Bounded.constant q (hh hp))

theorem Law.one : Law e 0 1 0 := by simpa using Law.constant (e:=e) 1

theorem Law.zero (d : ℕ) : Law e d 0 0 := by
  filter_upwards with p hp
  simpa only [action,Pi.zero_apply,map_zero,mul_zero,sum_const_zero] using Approx.exact (Bounded.zero p)

theorem Law.sum (s : Finset κ) (F : κ → ℚ⟦X⟧) (T : κ → ι × Bool → ℚ⟦X⟧)
    (h : ∀ i ∈ s, Law e d (F i) (T i)) :
    Law e d (∑ i ∈ s,F i) (∑ i ∈ s,T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Law.zero (e:=e) d)
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Law.pow (h : Law e d f t) (k : ℕ) :
    Law e (d*k) (f^k) (fun i ↦ k*f^(k-1)*t i) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero,pow_zero,Nat.cast_zero,zero_mul,Pi.zero_def]
      using (Law.one (e:=e))
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    convert ih.mul h using 1
    funext i
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring


def vector (e : ι → ℕ) [DecidableEq ι] (i : ι) (d : ℕ) (k : ι × Bool) : ℚ⟦X⟧ :=
  if k.1 = i then if k.2 then marked (e i) d else euler (value (e i) d) else 0

theorem Law.value [DecidableEq ι] (i : ι) (hs : 1 ≤ e i) (d : ℕ) :
    Law e d (SignedComplete.value (e i) d) (vector e i d) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  rw [action,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simpa only [Fintype.sum_bool,vector,if_true,Bool.false_eq_true,if_false,add_comm] using
      corrected hp ho hs d
  · intro j _ hj
    simp [vector,hj]

section Polynomial

open MvPolynomial
variable {σ : Type*} [Fintype σ]
variable {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {v : σ → ι × Bool → ℚ⟦X⟧}

omit [Fintype ι] in
private theorem direction_mul (P Q : MvPolynomial σ ℚ) :
    direction x v (P*Q) =
      fun i ↦ direction x v P i * aeval x Q + aeval x P * direction x v Q i := by
  funext i
  simp only [direction, pderiv_mul, map_add, map_mul, add_mul, sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring

omit [Fintype ι] in
private theorem direction_pow (P : MvPolynomial σ ℚ) (n : ℕ) :
    direction x v (P^n) = fun i ↦ n * aeval x P ^ (n-1) * direction x v P i := by
  funext i
  simp only [direction, pderiv_pow, map_mul, map_pow, map_natCast, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
private theorem direction_X (j : σ) : direction x v (MvPolynomial.X j) = v j := by
  classical
  funext i
  unfold direction
  rw [sum_eq_single_of_mem j (mem_univ _),pderiv_X_self,map_one,one_mul]
  intro k _ hkj
  rw [pderiv_X_of_ne hkj.symm,map_zero,zero_mul]

omit [Fintype ι] in
private theorem direction_C (q : ℚ) : direction x v (MvPolynomial.C q) = 0 := by
  funext i
  simp [direction]

theorem monomial_law (h : ∀ j, Law e (w j) (x j) (v j)) (m : σ →₀ ℕ) (q : ℚ) :
    Law e (Finsupp.weight w m) (aeval x (monomial m q))
      (direction x v (monomial m q)) := by
  induction m using Finsupp.induction with
  | zero =>
    rw [map_zero, ← MvPolynomial.C_apply, direction_C, aeval_C]
    exact Law.constant q
  | @single_add j a m _ _ ih =>
    rw [add_comm, monomial_add_single, map_add, Finsupp.weight_single, smul_eq_mul,
      mul_comm a, map_mul, map_pow, aeval_X, direction_mul, direction_pow, direction_X,
      map_pow, aeval_X]
    exact ih.mul ((h j).pow a)

omit [Fintype ι] in
private theorem direction_sum {κ : Type*} (s : Finset κ) (F : κ → MvPolynomial σ ℚ) :
    direction x v (∑ k ∈ s, F k) = ∑ k ∈ s,direction x v (F k) := by
  funext i
  simp only [direction,map_sum,Finset.sum_mul,Finset.sum_apply]
  rw [sum_comm]

theorem homogeneous_law (h : ∀ j, Law e (w j) (x j) (v j)) {d : ℕ}
    (P : MvPolynomial σ ℚ) (hd : P.IsWeightedHomogeneous w d) :
    Law e d (aeval x P) (direction x v P) := by
  rw [P.as_sum, map_sum, direction_sum]
  apply Law.sum
  intro m hm
  rw [← hd (mem_support_iff.mp hm)]
  exact monomial_law h m _

end Polynomial
end
end BinomialPowerSums.SignedComplete
