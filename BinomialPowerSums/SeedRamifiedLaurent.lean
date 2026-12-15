import BinomialPowerSums.GeometricObstructionLattice

/-! # Formal ramification and Laurent orders

The substitution `z = t^e` multiplies every Laurent exponent by `e`.
We use the Euler derivative for the chain rule. In particular a regular
entry in a logarithmic connection matrix acts on each graded piece by
its constant coefficient, also for negative lattice indices.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {e : ℕ} (he : 0 < e)

private def dilation (he : 0 < e) : ℤ ↪o ℤ where
  toFun n := e * n
  inj' := mul_right_injective₀ (by exact_mod_cast he.ne')
  map_rel_iff' := Int.mul_le_mul_left (by exact_mod_cast he)

/-- The ramified embedding from Laurent series in `z` to Laurent series in `t`. -/
def pull (he : 0 < e) : L →+* L :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (e : ℤ))
    (dilation he).injective (fun _ _ => (dilation he).le_iff_le)

theorem pull_coeff (a : L) (n : ℤ) :
    (pull he a).coeff ((e : ℤ)*n) = a.coeff n :=
  HahnSeries.embDomain_coeff (f := dilation he) (x := a) (a := n)

theorem pull_coeff_off (a : L) (n : ℤ) (hn : ¬ (e : ℤ) ∣ n) :
    (pull he a).coeff n = 0 :=
  HahnSeries.embDomain_of_notMem_range (f := dilation he) (x := a)
    (by rintro ⟨m,hm⟩; exact hn ⟨m,hm.symm⟩)

theorem pull_parameter :
    pull he x = HahnSeries.single (e : ℤ) 1 := by
  rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X]
  change HahnSeries.embDomain (dilation he) _ = _
  rw [HahnSeries.embDomain_single, show dilation he 1 = e from mul_one _]

theorem pull_base_parameter :
    pull he (baseMap z) = HahnSeries.single (e : ℤ) 1 := by
  rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
  exact pull_parameter he

theorem euler_coeff (a : L) (n : ℤ) :
    (x * a′).coeff n = n * a.coeff n := by
  rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X,
    HahnSeries.coeff_single_mul,FormalLog.Constants.laurent_derivative]
  simp [zsmul_eq_mul]

theorem constant_mul_coeff (c : ℂ) (a : L) (n : ℤ) :
    (algebraMap ℂ L c * a).coeff n = c * a.coeff n := by
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]

theorem nat_mul_coeff (k : ℕ) (a : L) (n : ℤ) :
    ((k : L) * a).coeff n = k * a.coeff n := by
  simpa only [map_natCast] using constant_mul_coeff k a n

theorem rat_mul_coeff (k : ℚ) (a : L) (n : ℤ) :
    ((k : L) * a).coeff n = k * a.coeff n := by
  simpa only [map_ratCast] using constant_mul_coeff k a n

/-- The Euler chain rule at a ramified point. -/
theorem pull_euler (a : L) : x * (pull he a)′ = e * pull he (x * a′) := by
  ext n
  rw [euler_coeff,nat_mul_coeff]
  by_cases hn : (e : ℤ) ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [pull_coeff,pull_coeff,euler_coeff,Int.cast_mul,Int.cast_natCast,mul_assoc]
  · rw [pull_coeff_off he _ _ hn,pull_coeff_off he _ _ hn,mul_zero,mul_zero]

theorem pull_base_euler (a : QK) :
    x * (pull he (baseMap a))′ = e * pull he (baseMap (z * a′)) := by
  rw [pull_euler,map_mul baseMap,show (baseMap a)′ = baseMap a′ from baseMap_derivative a,
    show baseMap z = x by
      rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
      rfl]

/-- The coefficient version of `ord_t a ≥ k`, including `a = 0`. -/
def Above (a : L) (k : ℤ) : Prop := ∀ n < k, a.coeff n = 0

variable {a c : L} {k m : ℤ}

theorem Above.of_order (h : k ≤ a.order) : Above a k :=
  fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le h)

theorem Above.order (h : Above a k) (ha : a ≠ 0) : k ≤ a.order :=
  le_of_not_gt fun hk => ha (HahnSeries.coeff_order_eq_zero.mp (h _ hk))

theorem Above.mul (ha : Above a k) (hc : Above c m) : Above (a*c) (k+m) := by
  by_cases h : a = 0 ∨ c = 0
  · rw [mul_eq_zero.mpr h]
    intro n _
    exact HahnSeries.coeff_zero
  push Not at h
  apply Above.of_order
  rw [HahnSeries.order_mul h.1 h.2]
  exact add_le_add (ha.order h.1) (hc.order h.2)

theorem Above.mul_coeff (ha : Above a k) (hc : Above c m) :
    (a*c).coeff (k+m) = a.coeff k * c.coeff m := by
  by_cases h : a = 0 ∨ c = 0
  · rcases h with rfl | rfl <;> simp
  push Not at h
  rcases (ha.order h.1).eq_or_lt with rfl | hk
  · rcases (hc.order h.2).eq_or_lt with rfl | hm
    · rw [HahnSeries.coeff_mul_order_add_order,HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_eq]
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hm,mul_zero]
      exact (ha.mul (Above.of_order (le_refl c.order))) _ (by omega)
  · rw [HahnSeries.coeff_eq_zero_of_lt_order hk,zero_mul]
    exact ((Above.of_order (le_refl a.order)).mul hc) _ (by omega)

theorem powerSeries_above (p : ℂ⟦X⟧) : Above (emb p) 0 := by
  intro n hn
  change (p : L).coeff n = 0
  rw [PowerSeries.coeff_coe,if_pos hn]

theorem powerSeries_coeff_zero (p : ℂ⟦X⟧) :
    (emb p).coeff 0 = PowerSeries.coeff 0 p := by
  change (p : L).coeff 0 = _
  simp [PowerSeries.coeff_coe]

theorem regular_of_pull {a : QK} (h : Above (pull he (baseMap a)) 0) : Regular a := by
  rw [regular_iff]
  by_contra! hn
  have hv := h _ (mul_neg_of_pos_of_neg (by exact_mod_cast he : (0 : ℤ) < e) hn)
  rw [pull_coeff,HahnSeries.coeff_order_eq_zero] at hv
  rw [hv,HahnSeries.order_zero] at hn
  exact lt_irrefl _ hn

end
end BinomialPowerSums.GeometricObstruction.Ramified
