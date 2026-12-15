import BinomialPowerSums.GeometricObstruction

/-! # A finite logarithmic lattice criterion

For a spanning family over ℚ(z) one only needs to check stability under
the Euler derivative and the indicial relation modulo z on its individual
generators. The coefficient ring is the ring of rational functions regular
at the origin, defined by the Laurent expansion.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)

/-- Rational functions regular at the origin. -/
def Regular (a : QK) : Prop := ∃ p : ℂ⟦X⟧, baseMap a = emb p

theorem regular_iff (a : QK) : Regular a ↔ 0 ≤ (baseMap a).order := by
  constructor
  · rintro ⟨p,hp⟩
    rw [hp]
    by_contra! h
    have hz : (emb p).coeff (emb p).order = 0 := by
      change (p : L).coeff (emb p).order = 0
      rw [PowerSeries.coeff_coe,if_pos h]
    rw [HahnSeries.coeff_order_eq_zero.mp hz,HahnSeries.order_zero] at h
    exact lt_irrefl _ h
  · intro h
    exact ⟨_,(LaurentSeries.X_order_mul_powerSeriesPart
      (f := baseMap a) (Int.toNat_of_nonneg h)).symm⟩

theorem Regular.deriv {a : QK} (h : Regular a) : Regular a′ := by
  obtain ⟨p,hp⟩ := h
  exact ⟨PowerSeries.derivative ℂ p,by rw [← baseMap_derivative,hp,deriv_emb]⟩

theorem Regular.add {a b : QK} (ha : Regular a) (hb : Regular b) : Regular (a+b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p+q,by rw [map_add,hp,hq,map_add]⟩

theorem Regular.neg {a : QK} (ha : Regular a) : Regular (-a) := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨-p,by rw [map_neg,hp,map_neg]⟩

theorem Regular.mul {a b : QK} (ha : Regular a) (hb : Regular b) : Regular (a*b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p*q,by rw [map_mul,hp,hq,map_mul]⟩

theorem regular_rat (a : ℚ) : Regular (a : QK) :=
  ⟨PowerSeries.C (a : ℂ),by
    change baseMap (a : QK) = ((PowerSeries.C (a : ℂ) : ℂ⟦X⟧) : L)
    rw [PowerSeries.coe_C,← LaurentSeries.algebraMap_apply,map_ratCast,map_ratCast]⟩

private theorem base_z : baseMap z = x := by
  rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
  rfl

theorem regular_z : Regular z := ⟨PowerSeries.X,base_z⟩

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module QK V]

/-- Span of the chosen generators over the ring regular at the origin. -/
def lattice (e : ι → V) : AddSubgroup V where
  carrier := {v | ∃ a : ι → QK, (∀ i, Regular (a i)) ∧ ∑ i, a i • e i = v}
  zero_mem' := ⟨fun _ => 0,fun _ => ⟨0,by simp⟩,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨fun i => a i+b i,fun i => (ha i).add (hb i),by simp [add_smul,Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨fun i => -a i,fun i => (ha i).neg,by simp [Finset.sum_neg_distrib]⟩

variable {e : ι → V}

theorem generator_mem (e : ι → V) (i : ι) : e i ∈ lattice e := by
  classical
  refine ⟨fun j => if j = i then 1 else 0,?_,by simp [ite_smul]⟩
  intro j
  change Regular (if j = i then 1 else 0)
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem lattice_smul {v : V} (hv : v ∈ lattice e) {r : QK} (hr : Regular r) :
    r • v ∈ lattice e := by
  obtain ⟨a,ha,rfl⟩ := hv
  exact ⟨fun i => r*a i,fun i => hr.mul (ha i),by simp [Finset.smul_sum,smul_smul]⟩

private theorem polynomial_lower (p : L[X]) :
    ∃ m : ℤ, ∀ i, m ≤ (p.coeff i).order := by
  obtain ⟨m,hm⟩ := (p.support.finite_toSet.image fun i => (p.coeff i).order).bddBelow
  refine ⟨min 0 m,fun i => ?_⟩
  by_cases h : i ∈ p.support
  · exact (min_le_right _ _).trans (hm ⟨i,h,rfl⟩)
  · rw [Polynomial.mem_support_iff,not_ne_iff] at h
    rw [h,HahnSeries.order_zero]
    exact min_le_left _ _

/-- Finite generation gives a uniform Laurent lower bound even for
polynomial-valued linear functionals of arbitrary logarithmic degree. -/
theorem lattice_bounded (e : ι → V) : Bounded (lattice e : Set V) := by
  intro f
  choose m hm using fun i => polynomial_lower (f (e i))
  obtain ⟨r,hr⟩ := (Set.finite_range m).bddBelow
  refine ⟨r,?_⟩
  rintro _ ⟨a,ha,rfl⟩ n hn j
  rw [map_sum,Polynomial.finsetSum_coeff,HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,Polynomial.coeff_smul,Algebra.smul_def]
  change (baseMap (a i) * (f (e i)).coeff j).coeff n = 0
  by_cases h0 : baseMap (a i) = 0
  · rw [h0,zero_mul,HahnSeries.coeff_zero]
  by_cases h1 : (f (e i)).coeff j = 0
  · rw [h1,mul_zero,HahnSeries.coeff_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul h0 h1]
  exact hn.trans_le ((hr ⟨i,rfl⟩).trans ((hm i j).trans
    (le_add_of_nonneg_left ((regular_iff _).mp (ha i)))))

/-- A finite frame spanning over the field clears every pole by a common
power of z for the coordinates of a given vector. -/
theorem lattice_absorbs (he : ∀ v : V, ∃ a : ι → QK, ∑ i, a i • e i = v)
    (v : V) : ∃ k : ℕ, z^k • v ∈ lattice e := by
  obtain ⟨a,rfl⟩ := he v
  obtain ⟨m,hm⟩ := (Set.finite_range fun i => (baseMap (a i)).order).bddBelow
  let k := (-m).toNat
  refine ⟨k,fun i => z^k * a i,?_,by simp [Finset.smul_sum,smul_smul]⟩
  intro i
  rw [regular_iff,map_mul,map_pow,base_z]
  by_cases h : baseMap (a i) = 0
  · rw [h,mul_zero,HahnSeries.order_zero]
  rw [HahnSeries.order_mul (pow_ne_zero _ x_ne) h]
  have hp : (x^k).order = k := by
    rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X,
      HahnSeries.single_pow,one_pow,HahnSeries.order_single one_ne_zero]
    simp
  have hi : m ≤ (baseMap (a i)).order := hm ⟨i,rfl⟩
  rw [hp]
  unfold k
  omega

variable {D : Connection QK V}

private def shiftAdd (D : Connection QK V) (a : ℚ) : V →+ V where
  toFun := shift D a
  map_zero' := by simp [shift]
  map_add' := by
    intro u v
    simp only [shift,map_add,smul_add]
    abel

private theorem shift_smul (a : ℚ) (c : QK) (v : V) :
    shift D a (c • v) = c • shift D a v + z • (c′ • v) := by
  simp only [shift,D.leibniz,smul_add,smul_sub,smul_smul]
  rw [mul_comm z c,mul_comm (a : QK) c]
  abel

private theorem shift_sum (D : Connection QK V) (a : ℚ) (u : ι → V) :
    shift D a (∑ i,u i) = ∑ i, shift D a (u i) :=
  map_sum (shiftAdd D a) u _

private theorem factors_sum (D : Connection QK V) (s : List ℚ) (u : ι → V) :
    factors D s (∑ i,u i) = ∑ i, factors D s (u i) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [factors_cons,ih,shift_sum]

theorem shift_lattice (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (a : ℚ) {v : V} (hv : v ∈ lattice e) : shift D a v ∈ lattice e := by
  obtain ⟨c,hc,rfl⟩ := hv
  rw [shift_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [shift_smul]
  exact (lattice e).add_mem
    (lattice_smul ((lattice e).sub_mem (hθ i)
      (lattice_smul (generator_mem e i) (regular_rat a))) (hc i))
    (lattice_smul (lattice_smul (generator_mem e i) (hc i).deriv) regular_z)

private theorem factors_lattice (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (s : List ℚ) {v : V} (hv : v ∈ lattice e) : factors D s v ∈ lattice e := by
  induction s with
  | nil => exact hv
  | cons a s ih => exact shift_lattice hθ a ih

/-- The indicial polynomial is linear modulo the maximal ideal.
The error is exhibited as z times an actual lattice vector. -/
theorem factors_regular_smul (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (s : List ℚ) {v : V} (hv : v ∈ lattice e) {c : QK} (hc : Regular c) :
    ∃ w ∈ lattice e, factors D s (c • v) = c • factors D s v + z • w := by
  induction s with
  | nil => exact ⟨0,(lattice e).zero_mem,by simp [factors]⟩
  | cons a s ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨c′ • factors D s v + (shift D a w + (z)′ • w),
      (lattice e).add_mem (lattice_smul (factors_lattice hθ s hv) hc.deriv)
        ((lattice e).add_mem (shift_lattice hθ a hw) (lattice_smul hw regular_z.deriv)),?_⟩
    have hadd (u v : V) : shift D a (u+v) = shift D a u + shift D a v :=
      map_add (shiftAdd D a) u v
    simp only [factors_cons,he,hadd,shift_smul,smul_add]
    abel

/-- It suffices to verify the residue polynomial on a finite spanning
family. No conditions on arbitrary solution functionals remain. -/
theorem residueBound_of_generators {b : ℕ}
    (he : ∀ v : V, ∃ c : ι → QK, ∑ i, c i • e i = v)
    (hθ : ∀ i, z • D.deriv (e i) ∈ lattice e)
    (s : List ℚ) (hs : ∀ a ∈ s, ∀ n : ℤ, (n : ℚ) ≠ a)
    (hres : ∀ i, ∃ w ∈ lattice e,
      factors D (List.replicate b 0 ++ s) (e i) = z • w) : ResidueBound D b := by
  refine ⟨lattice e,s,lattice_bounded e,lattice_absorbs he,hs,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  let t := List.replicate b 0 ++ s
  have hterm (i : ι) : ∃ w ∈ lattice e, factors D t (c i • e i) = z • w := by
    obtain ⟨u,hu,heq⟩ := factors_regular_smul hθ t (generator_mem e i) (hc i)
    obtain ⟨w,hw,hwe⟩ := hres i
    refine ⟨c i • w + u,(lattice e).add_mem (lattice_smul hw (hc i)) hu,?_⟩
    rw [heq,show factors D t (e i) = z • w from hwe,smul_add,smul_comm (c i) z]
  choose w hw heq using hterm
  refine ⟨∑ i,w i,(lattice e).sum_mem (fun i _ => hw i),?_⟩
  rw [factors_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => heq i)

end
end BinomialPowerSums.GeometricObstruction
