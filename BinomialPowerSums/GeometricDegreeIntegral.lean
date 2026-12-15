import BinomialPowerSums.GeometricDegreeArithmetic

/-! # Uniform good reduction of finite type rings of rational functions

Every finitely generated ℤ-subalgebra of ℚ(z) has p-integral Laurent
coefficients, simultaneously for every element and every coefficient,
outside finitely many primes. Consequently divisibility in any such
ring suffices for the weak coefficient test on Euler p-curvature.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

variable {P : ℕ → ℕ} {p : ℕ}

theorem Primes.integral (hp : Primes P) (a : ℚ) :
    ∀ᶠ i in atTop, padicNorm (P i) a ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (hp.unit h).mono fun _ hi => hi.le

/-- The copy of the localization of ℤ at p inside ℂ. -/
def Integral (p : ℕ) (x : ℂ) : Prop := ∃ q : ℚ, x = (q : ℂ) ∧ padicNorm p q ≤ 1

theorem Integral.zero : Integral p 0 := ⟨0,by simp⟩

variable [Fact p.Prime] {x y : ℂ}

theorem Integral.add (hx : Integral p x) (hy : Integral p y) : Integral p (x+y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a+b,(Rat.cast_add ..).symm,padicNorm.nonarchimedean.trans (max_le ha hb)⟩

theorem Integral.sub (hx : Integral p x) (hy : Integral p y) : Integral p (x-y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨a-b,(Rat.cast_sub ..).symm,padicNorm.sub.trans (max_le ha hb)⟩

theorem Integral.mul (hx : Integral p x) (hy : Integral p y) : Integral p (x*y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  refine ⟨a*b,(Rat.cast_mul ..).symm,?_⟩
  rw [padicNorm.mul]
  exact mul_le_one₀ ha (padicNorm.nonneg _) hb

theorem Integral.sum {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, Integral p (f i)) :
    Integral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Integral.zero (p := p))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- No uniform lower bound on Laurent orders is part of this condition. -/
def Good (p : ℕ) (a : L) : Prop := ∀ m, Integral p (a.coeff m)

variable {a c : L}

theorem Good.add (ha : Good p a) (hc : Good p c) : Good p (a+c) := by
  intro m
  rw [HahnSeries.coeff_add]
  exact (ha m).add (hc m)

theorem Good.mul (ha : Good p a) (hc : Good p c) : Good p (a*c) := by
  intro m
  rw [HahnSeries.coeff_mul]
  exact Integral.sum _ _ fun j _ => (ha j.1).mul (hc j.2)

theorem Good.int (n : ℤ) : Good p (baseMap (n : QK)) := by
  have h : baseMap (n : QK) = algebraMap ℂ L (n : ℂ) := by rw [map_intCast,map_intCast]
  intro m
  rw [h,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single]
  split
  · exact ⟨n,by simp,padicNorm.of_int n⟩
  · exact Integral.zero

/-- Division by a Laurent series whose initial coefficient is a unit
of the localization at p preserves integrality. The proof takes the
first bad coefficient and separates the leading monomial of the divisor. -/
theorem Good.div (ha : Good p a) (hc : Good p c) (hne : c ≠ 0)
    (hu : Integral p (c.coeff c.order)⁻¹) : Good p (a/c) := by
  let y := a/c
  let bad := {m : ℤ | ¬ Integral p (y.coeff m)}
  have hw : bad.IsWF := by
    apply y.isPWO_support.isWF.mono
    intro m hm
    change y.coeff m ≠ 0
    intro h
    exact hm (h.symm ▸ Integral.zero)
  by_contra h
  have hb : bad.Nonempty := by
    unfold Good at h
    push Not at h
    exact h
  let m := hw.min hb
  let g := HahnSeries.single c.order (c.coeff c.order)
  have ht : Integral p (((c-g)*y).coeff (m+c.order)) := by
    rw [HahnSeries.coeff_mul]
    refine Integral.sum _ _ fun j hj => ?_
    obtain ⟨hj,_,he⟩ := Finset.mem_antidiagonal.mp hj
    change (c-g).coeff j.1 ≠ 0 at hj
    have hlt : c.order < j.1 := by
      by_contra! hle
      apply hj
      rw [HahnSeries.coeff_sub]
      rcases hle.eq_or_lt with heq|hl
      · rw [heq]
        simp [g]
      · rw [HahnSeries.coeff_eq_zero_of_lt_order hl]
        simp [g,hl.ne]
    have hlt' : j.2 < m := by omega
    have hgood : Integral p (y.coeff j.2) := by
      by_contra hbad
      exact hw.not_lt_min hb (a := j.2) hbad hlt'
    rw [HahnSeries.coeff_sub,HahnSeries.coeff_single_of_ne hlt.ne',sub_zero]
    exact (hc _).mul hgood
  have heq : c*y = a := mul_div_cancel₀ a hne
  rw [sub_mul,heq,HahnSeries.coeff_sub,HahnSeries.coeff_single_mul_add] at ht
  have hres := hu.mul ((ha (m+c.order)).sub ht)
  rw [sub_sub_cancel,inv_mul_cancel_left₀ (mt (HahnSeries.coeff_order_eq_zero.mp) hne)] at hres
  exact hw.min_mem hb hres

theorem Primes.polynomial (hp : Primes P) (f : Polynomial ℚ) :
    ∀ᶠ i in atTop, Good (P i) (baseMap (algebraMap (Polynomial ℚ) QK f)) := by
  have ht : ∀ᶠ i in atTop, ∀ k ∈ f.support, padicNorm (P i) (f.coeff k) ≤ 1 :=
    (eventually_all_finset _).mpr fun k _ => hp.integral _
  filter_upwards [ht] with i hi m
  rw [baseMap_polynomial]
  change Integral _ (((f.map (Rat.castHom ℂ) : PowerSeries ℂ) : L).coeff m)
  rw [PowerSeries.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map,Rat.coe_castHom]
  split
  · exact Integral.zero
  · refine ⟨f.coeff m.natAbs,rfl,?_⟩
    by_cases h : f.coeff m.natAbs = 0
    · simp [h]
    · exact hi _ (Polynomial.mem_support_iff.mpr h)

theorem Primes.rational (hp : Primes P) (z : QK) :
    ∀ᶠ i in atTop, Good (P i) (baseMap z) := by
  induction z using RatFunc.induction_on with
  | f f g hg =>
    let c := baseMap (algebraMap (Polynomial ℚ) QK g)
    have hne : c ≠ 0 := (map_ne_zero_iff _ baseMap.injective).mpr (RatFunc.algebraMap_ne_zero hg)
    obtain ⟨i,hi⟩ := (hp.polynomial g).exists
    obtain ⟨q,hq,_⟩ := hi c.order
    rw [map_div₀]
    filter_upwards [hp.polynomial f,hp.polynomial g,hp.integral q⁻¹] with i hf hc hq'
    let : Fact (P i).Prime := ⟨hp.prime i⟩
    exact hf.div hc hne ⟨q⁻¹,by rw [hq,Rat.cast_inv],hq'⟩

theorem Primes.adjoin (hp : Primes P) (s : Finset QK) :
    ∀ᶠ i in atTop, ∀ z ∈ Algebra.adjoin ℤ (s : Set QK), Good (P i) (baseMap z) := by
  have ht : ∀ᶠ i in atTop, ∀ z ∈ s, Good (P i) (baseMap z) :=
    (eventually_all_finset s).mpr fun z _ => hp.rational z
  filter_upwards [ht] with i hi z hz
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact hi z hz
  | algebraMap z => simpa using (Good.int (p := P i) z)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem small_of_adjoin (hp : Primes P) (s : Finset QK) {a : ℕ → QK}
    (h : ∀ᶠ i in atTop, ∃ z ∈ Algebra.adjoin ℤ (s : Set QK), a i = P i • z)
    (m : ℤ) : Small P (fun i => (baseMap (a i)).coeff m) := by
  intro φ
  filter_upwards [h,hp.adjoin s,hp.integral (φ 1)] with i hi hz hφ
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  obtain ⟨z,hz',he⟩ := hi
  obtain ⟨q,hq,hint⟩ := hz z hz' m
  have heq : (q : ℂ) = q • (1 : ℂ) := by simp
  rw [he,map_nsmul,HahnSeries.coeff_smul,hq,heq,map_nsmul,map_smul,smul_eq_mul,nsmul_eq_mul,
    padicNorm.mul,padicNorm.mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (padicNorm.nonneg _)
    padicNorm.padicNorm_p_lt_one_of_prime (mul_le_one₀ hint (padicNorm.nonneg _) hφ)

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
