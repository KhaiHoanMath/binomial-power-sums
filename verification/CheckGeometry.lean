import BinomialPowerSums.QuarticMonodromy
import BinomialPowerSums.HigherLogConstants
import BinomialPowerSums.FrobeniusVariationIndependence
import Mathlib.Tactic.Module
import BinomialPowerSums.FifthFrobeniusBlock

-- SOURCE: BinomialPowerSums/GeometricObstruction.lean

/-! # A residue obstruction on horizontal subquotients over ℚ(z)

Let θ = z∇. Suppose a bounded set spanning after powers of z satisfies
θᵇ ∏ (θ − aᵢ) M ⊆ z M, where the rational aᵢ are nonintegral.
This is the residue polynomial of a normalized logarithmic lattice, with
multiplicity b at zero. Every solution of every horizontal subquotient
in ℂ((z))[log z] then has logarithmic degree strictly below b.

The proof works in the Laurent field used for the ordinary quartic and
fifth-power seeds. It requires neither a full solution field for the
ambient connection nor a lift of an automorphism to such a field.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator Polynomial
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {V W : Type} [AddCommGroup V] [Module QK V] [AddCommGroup W] [Module QK W]

/-- Euler derivative with a rational scalar subtracted. -/
def shift (D : Connection QK V) (a : ℚ) (v : V) : V :=
  (RatFunc.X : QK) • D.deriv v - (a : QK) • v

/-- Application of an indicial polynomial given by its list of roots. -/
def factors (D : Connection QK V) : List ℚ → V → V
  | [] => id
  | a :: s => fun v => shift D a (factors D s v)

/-- Uniform lower bound in Laurent degree under linear tests. -/
def Bounded (M : Set V) : Prop :=
  ∀ f : V →ₗ[QK] L[X], ∃ m : ℤ, ∀ v ∈ M, ∀ n : ℤ, n < m →
    ∀ i : ℕ, ((f v).coeff i).coeff n = 0

/-- The portion of a normalized residue bound needed for the obstruction.
The witnessing set need not be a free lattice or even closed under addition. -/
def ResidueBound (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ (M : Set V) (s : List ℚ), Bounded M ∧
    (∀ v : V, ∃ k : ℕ, (RatFunc.X : QK)^k • v ∈ M) ∧
    (∀ a ∈ s, ∀ n : ℤ, (n : ℚ) ≠ a) ∧
    ∀ v ∈ M, ∃ w ∈ M,
      factors D (List.replicate b 0 ++ s) v = (RatFunc.X : QK) • w

/-- A solution polynomial in the logarithm, with Laurent coefficients. -/
def LogSolution (D : Connection QK V) (f : V →ₗ[QK] L[X]) : Prop :=
  ∀ v, f (D.deriv v) = Differential.implicitDeriv (C x⁻¹) (f v)

variable {D : Connection QK V} {E : Connection QK W} {b : ℕ}

theorem factors_horizontal {π : V →ₗ[QK] W} (hπ : D.Horizontal E π)
    (s : List ℚ) (v : V) : π (factors D s v) = factors E s (π v) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [factors,shift,map_sub,map_smul,hπ _,ih]

theorem ResidueBound.restrict (h : ResidueBound D b) {S : Submodule QK V}
    (hS : D.Stable S) : ResidueBound (D.restrict S hS) b := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  refine ⟨S.subtype ⁻¹' M, s, ?_, fun v => hspan v.val, hs, ?_⟩
  · intro f
    obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    obtain ⟨m,hm⟩ := hM (f.comp p)
    refine ⟨m,fun v hv => ?_⟩
    have he : p (S.subtype v) = v := DFunLike.congr_fun hp v
    simpa only [LinearMap.comp_apply,he] using hm (S.subtype v) hv
  · intro v hv
    obtain ⟨w,hw,he⟩ := hres v.val hv
    have hsub : (D.restrict S hS).Horizontal D S.subtype := fun _ => rfl
    have ht := (factors_horizontal hsub (List.replicate b 0 ++ s) v).trans he
    have hwS : w ∈ S := by
      have hw' : (RatFunc.X : QK) • w ∈ S := by
        rw [← ht]
        exact Subtype.property _
      simpa [smul_smul, RatFunc.X_ne_zero] using S.smul_mem (RatFunc.X : QK)⁻¹ hw'
    exact ⟨⟨w,hwS⟩,hw,Subtype.ext ht⟩

theorem ResidueBound.quotient (h : ResidueBound D b) (π : V →ₗ[QK] W)
    (hπ : D.Horizontal E π) (hsur : Function.Surjective π) : ResidueBound E b := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  refine ⟨π '' M,s,?_,?_,hs,?_⟩
  · intro f
    obtain ⟨m,hm⟩ := hM (f.comp π)
    refine ⟨m,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm v hv
  · intro w
    obtain ⟨v,rfl⟩ := hsur w
    obtain ⟨k,hk⟩ := hspan v
    exact ⟨k,_,hk,map_smul π _ v⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,he⟩ := hres v hv
    exact ⟨π w,⟨w,hw,rfl⟩, by rw [← factors_horizontal hπ,he,map_smul]⟩

/-- This residue bound descends to subquotients without any solution extension. -/
theorem ResidueBound.subquotient (h : ResidueBound D b) (hE : E.IsSubquotientOf D) :
    ResidueBound E b := by
  obtain ⟨S,hS,π,hπ,hsur⟩ := hE
  exact (h.restrict hS).quotient π hπ hsur

private theorem parameter : algebraMap QK L RatFunc.X = x := by
  change baseMap RatFunc.X = x
  rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
  rfl

private theorem parameter_coeff (u : L) (n : ℤ) : (x * u).coeff n = u.coeff (n-1) := by
  rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X,
    HahnSeries.coeff_single_mul,one_mul]

private theorem scalar_coeff (c : ℂ) (u : L) (n : ℤ) :
    (algebraMap ℂ L c * u).coeff n = c * u.coeff n := by
  rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]

variable {f : V →ₗ[QK] L[X]}

theorem LogSolution.coeff_shift (hf : LogSolution D f) (v : V) (a : ℚ) (n : ℤ) (i : ℕ) :
    ((f (shift D a v)).coeff i).coeff n =
      ((n : ℂ) - a) * ((f v).coeff i).coeff n +
        (i+1 : ℂ) * ((f v).coeff (i+1)).coeff n := by
  have hr : algebraMap QK L (a : QK) = algebraMap ℂ L (a : ℂ) := by
    rw [map_ratCast,map_ratCast]
  have hn : (i : L) + 1 = algebraMap ℂ L ((i : ℂ)+1) := by
    rw [map_add,map_natCast,map_one]
  have hθ (u : L) : (x * u′).coeff n = n * u.coeff n := by
    rw [parameter_coeff,FormalLog.Constants.laurent_derivative]
    simp [zsmul_eq_mul]
  have hp (p : L[X]) : (Differential.implicitDeriv (C x⁻¹) p).coeff i =
      (p.coeff i)′ + x⁻¹ * (p.coeff (i+1) * (i+1)) := by
    simp [Differential.implicitDeriv, Polynomial.coeff_derivative]
  rw [shift,map_sub,map_smul,map_smul,hf,Polynomial.coeff_sub,
    Polynomial.coeff_smul,Polynomial.coeff_smul,hp,Algebra.smul_def,Algebra.smul_def,
    parameter,hr,mul_add,← mul_assoc x x⁻¹,mul_inv_cancel₀ x_ne,one_mul,
    mul_comm _ ((i : L) + 1),hn,HahnSeries.coeff_sub,HahnSeries.coeff_add,
    hθ,scalar_coeff,scalar_coeff]
  ring

/-- A Laurent slice with no logarithm powers of degree at least k. -/
private def Below (f : V →ₗ[QK] L[X]) (v : V) (n : ℤ) (k : ℕ) : Prop :=
  ∀ i ≥ k, ((f v).coeff i).coeff n = 0

private theorem below_shift (hf : LogSolution D f) {v : V} {a : ℚ} {n : ℤ} {k : ℕ}
    (ha : (n : ℚ) ≠ a) (h : Below f (shift D a v) n k) : Below f v n k := by
  have hne : (n : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha)
  intro i hi
  let d := (f v).natDegree
  by_cases hd : d < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd,HahnSeries.coeff_zero]
  suffices ∀ j ≤ d+1, k ≤ j → ((f v).coeff j).coeff n = 0 from this i (by omega) hi
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show (f v).natDegree < d+1 from Nat.lt_succ_self _),
      HahnSeries.coeff_zero]
  | of_succ j _ ih =>
    intro hj
    have he := h j hj
    rw [hf.coeff_shift, ih (by omega),mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hne

private theorem below_factors (hf : LogSolution D f) {s : List ℚ} {v : V} {n : ℤ} {k : ℕ}
    (hs : ∀ a ∈ s, (n : ℚ) ≠ a) (h : Below f (factors D s v) n k) : Below f v n k := by
  induction s with
  | nil => exact h
  | cons a s ih =>
    apply ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    rw [factors] at h
    exact below_shift hf (hs a (List.mem_cons_self ..)) h

private theorem below_zeros (hf : LogSolution D f) {s : List ℚ} {v : V} {k : ℕ}
    (h : Below f (factors D (List.replicate b 0 ++ s) v) 0 k) :
    Below f (factors D s v) 0 (k+b) := by
  induction b generalizing k with
  | zero => exact h
  | succ b ih =>
    rw [show k + (b+1) = k+1+b by omega]
    apply ih
    rintro (_|i) hi
    · omega
    have he := h i (by omega)
    rw [List.replicate_succ,List.cons_append,factors,hf.coeff_shift,
      Int.cast_zero,Rat.cast_zero,sub_zero,zero_mul,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero i)

/-- Every logarithmic solution in the actual Laurent model has degree
strictly less than the multiplicity allowed at exponent zero. -/
theorem ResidueBound.coeff_eq_zero (h : ResidueBound D b) (hf : LogSolution D f)
    (v : V) (i : ℕ) (hi : b ≤ i) : (f v).coeff i = 0 := by
  obtain ⟨M,s,hM,hspan,hs,hres⟩ := h
  obtain ⟨m,hm⟩ := hM f
  have step (d : ℕ) (n : ℤ) (hn : n < m + d) (u : V) (hu : u ∈ M) :
      Below f u n (if n < 0 then 0 else b) := by
    induction d generalizing n u with
    | zero =>
      intro j _
      exact hm u hu n (by omega) j
    | succ d ih =>
      obtain ⟨w,hw,he⟩ := hres u hu
      have hprev := ih (n-1) (by omega) w hw
      have haux : Below f (factors D (List.replicate b 0 ++ s) u) n
          (if n-1 < 0 then 0 else b) := by
        intro j hj
        rw [he,map_smul,Polynomial.coeff_smul,Algebra.smul_def,parameter,parameter_coeff]
        exact hprev j hj
      by_cases hn0 : n = 0
      · subst n
        rw [if_pos (by omega)] at haux
        rw [if_neg (by omega)]
        apply below_factors hf (s := s) (fun a ha => hs a ha 0)
        simpa only [zero_add] using below_zeros hf haux
      · rw [show (if n-1 < 0 then 0 else b) = (if n < 0 then 0 else b) by
          split_ifs <;> omega] at haux
        refine below_factors hf ?_ haux
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have ha0 := (List.mem_replicate.mp ha).2
          subst a
          exact_mod_cast hn0
        · exact hs a ha n
  obtain ⟨k,hk⟩ := hspan v
  have he : (f ((RatFunc.X : QK)^k • v)).coeff i = 0 := by
    ext n
    exact step ((n-m).toNat+1) n (by omega) _ hk i (by split <;> omega)
  rw [map_smul,Polynomial.coeff_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ RatFunc.X_ne_zero)

/-- A single high logarithm coefficient rules out every realization
inside a connection whose normalized residue has too small a zero block. -/
theorem LogSolution.excludes (hf : LogSolution D f) {v : V} {i : ℕ}
    (hne : (f v).coeff i ≠ 0) (h : ResidueBound E b) (hi : b ≤ i) :
    ¬ D.IsSubquotientOf E :=
  fun hsub => hne ((h.subquotient hsub).coeff_eq_zero hf v i hi)

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionLattice.lean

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
  | cons a s ih => simp only [factors,ih,shift_sum]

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
    simp only [factors,he,hadd,shift_smul,smul_add]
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


-- SOURCE: BinomialPowerSums/GeometricObstructionEuler.lean

/-! # Logarithmic lattices from cyclic Euler equations

If a cyclic generator v has θᵈv in z times the lattice on the first d
Euler derivatives, this lattice has nilpotent residue of index at most d.
This reduces upper bounds on the minimal operator module to a single
relation on its identity class.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods FrobeniusVariations
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "Op" => ℕ →₀ QK

variable {V : Type} [AddCommGroup V] [Module QK V]

/-- Euler operator of a connection over the rational function field. -/
def euler (D : Connection QK V) (v : V) : V := z • D.deriv v

/-- The first d Euler derivatives, starting with the generator itself. -/
def frame (D : Connection QK V) (v : V) (d : ℕ) (i : Fin d) : V :=
  (euler D)^[i.val] v

private theorem factors_zero (D : Connection QK V) (v : V) (k : ℕ) :
    factors D (List.replicate k 0) v = (euler D)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [factors,shift,ih,Rat.cast_zero,zero_smul,sub_zero,
      Function.iterate_succ_apply',euler]

variable {D : Connection QK V} {v : V} {d : ℕ}

private theorem span_frame (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (hθ : ∀ i, euler D (frame D v d i) ∈ lattice (frame D v d)) :
    ∀ w : V, ∃ c : Fin d → QK, ∑ i, c i • frame D v d i = w := by
  let S := Submodule.span QK (Set.range (frame D v d))
  have hS : D.Stable S := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨a,_,ha⟩ := hθ i
      have hmem : euler D (frame D v d i) ∈ S :=
        (Submodule.mem_span_range_iff_exists_fun QK).mpr ⟨a,ha⟩
      simpa only [euler,smul_smul,inv_mul_cancel₀ (show z ≠ 0 from RatFunc.X_ne_zero),one_smul] using
        S.smul_mem z⁻¹ hmem
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul a x hx ih =>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ ih)
  have hle : D.cyclic v ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact Submodule.subset_span (show v ∈ Set.range (frame D v d) from ⟨⟨0,hd⟩,rfl⟩)
    | succ n ih =>
      change (D.deriv^[n+1]) v ∈ S
      rw [Function.iterate_succ_apply']
      exact hS _ ih
  rw [hc] at hle
  exact fun w => (Submodule.mem_span_range_iff_exists_fun QK).mp (hle (Submodule.mem_top : w ∈ ⊤))

/-- A cyclic Euler equation with indicial polynomial Tᵈ provides an
actual residue bound on the module over the original field. -/
theorem residueBound_of_cyclic (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (hrel : ∃ w ∈ lattice (frame D v d), (euler D)^[d] v = z • w) :
    ResidueBound D d := by
  let M := lattice (frame D v d)
  have hθ (i : Fin d) : euler D (frame D v d i) ∈ M := by
    rw [frame,← Function.iterate_succ_apply' (euler D)]
    rcases Nat.eq_or_lt_of_le i.isLt with hi | hi
    · obtain ⟨w,hw,he⟩ := hrel
      rw [hi,he]
      exact lattice_smul hw regular_z
    · exact generator_mem (frame D v d) ⟨i.val+1,hi⟩
  apply residueBound_of_generators (span_frame hd hc hθ) hθ [] (by simp)
  intro i
  rw [List.append_nil,factors_zero,frame,← Function.iterate_add_apply,
    add_comm,Function.iterate_add_apply]
  suffices ∀ j : ℕ, ∃ w ∈ M, (euler D)^[j] ((euler D)^[d] v) = z • w from this i.val
  intro j
  induction j with
  | zero => exact hrel
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hθw : euler D w ∈ M := by
      have h := shift_lattice hθ 0 hw
      simpa only [euler,M,shift,Rat.cast_zero,zero_smul,sub_zero] using h
    refine ⟨w + euler D w,M.add_mem hw hθw,?_⟩
    rw [Function.iterate_succ_apply',he,euler,D.leibniz,
      show Differential.deriv z = 1 from rationalParameter_X,one_smul]
    rfl

/-- Identity class in the cyclic scalar module. -/
def generator (P : Op) : ScalarModule P :=
  Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))

theorem generator_deriv (P : Op) (n : ℕ) :
    ((scalarOperatorConnection P).deriv^[n]) (generator P) =
      Submodule.Quotient.mk (Finsupp.single n (1 : QK)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,scalar_derivative_monomial]

theorem generator_cyclic (P : Op) : (scalarOperatorConnection P).cyclic (generator P) = ⊤ := by
  apply top_unique
  intro u hu
  clear hu
  let S := (differentialRightProduct P).range
  obtain ⟨R,rfl⟩ := S.mkQ_surjective u
  let T := (scalarOperatorConnection P).cyclic (generator P)
  induction R using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact T.zero_mem
  | add u v hu hv => rw [map_add]; exact T.add_mem hu hv
  | single i a =>
    rw [show Finsupp.single i a = a • Finsupp.single i (1 : QK) by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
    apply T.smul_mem
    apply Submodule.subset_span
    exact ⟨i,generator_deriv P i⟩

/-- The ordinary-derivative equation satisfied by the identity class. -/
theorem generator_equation {d : ℕ} (P : Fin d → QK) :
    ∑ i, P i • ((scalarOperatorConnection (differentialCoefficients P)).deriv^[i.val])
      (generator (differentialCoefficients P)) = 0 := by
  let R := differentialCoefficients P
  let S := (differentialRightProduct R).range
  have h : S.mkQ R = 0 := by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact ⟨Finsupp.single 0 1,by simp [differentialRightProduct]⟩
  rw [← h]
  change _ = S.mkQ (∑ i, Finsupp.single i.val (P i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [generator_deriv,show Finsupp.single i.val (P i) = P i • Finsupp.single i.val (1 : QK) by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
  rfl

end
end BinomialPowerSums.GeometricObstruction


-- SOURCE: BinomialPowerSums/GeometricObstructionIndicial.lean
module

public import BinomialPowerSums.SeedFactorialContinuation
public import Mathlib.Algebra.Polynomial.Roots

/-! # Indicial bounds for the full logarithmic solution space

A nonzero polynomial-coefficient Euler operator has at most its order
many independent solutions in K[log x][[x]]. Its first nonzero row q
gives a finer bound. At a natural exponent n the only free data are
the coefficients of log degrees below the multiplicity of n as a root
of q. We retain these jets at every natural root and prove uniqueness
by induction on n, without imposing a uniform bound on log degrees.
-/

@[expose] public section

namespace BinomialPowerSums.SeedIndicialBound

open SeedFactorialContinuation Polynomial
noncomputable section

variable {K : Type*} [Field K] {d m : ℕ} {Q : Fin (d+1) → K[X]}

/-- All logarithmic solutions of the given Euler operator. -/
def solutionSpace (Q : Fin (d+1) → K[X]) : Submodule K (LogSeries K) where
  carrier := {f | applyOperator Q f = 0}
  zero_mem' := by
    change applyOperator Q 0 = 0
    funext n
    simp [applyOperator,shift,eulerAction]
  add_mem' := by
    intro f g hf hg
    change applyOperator Q f = 0 at hf
    change applyOperator Q g = 0 at hg
    change applyOperator Q (f+g) = 0
    have he : applyOperator Q (f+g) = applyOperator Q f + applyOperator Q g := by
      funext n
      simp only [applyOperator,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,hg,zero_add]
  smul_mem' := by
    intro a f hf
    change applyOperator Q f = 0 at hf
    change applyOperator Q (a • f) = 0
    have he : applyOperator Q (a • f) = a • applyOperator Q f := by
      funext n
      simp only [applyOperator,Pi.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,smul_zero]

@[simp] theorem mem_solutionSpace {f : LogSeries K} :
    f ∈ solutionSpace Q ↔ applyOperator Q f = 0 := Iff.rfl

/-- The shifted indicial action has the same kernel as a pure derivative. -/
theorem indicial_kernel {q : K[X]} (hq : q ≠ 0) (a : K) (p : K[X]) :
    action (q.comp (X + C a)) p = 0 ↔ derivative^[rootMultiplicity a q] p = 0 := by
  obtain ⟨r,he,hr⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq a
  have hr0 : (r.comp (X + C a)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
    exact fun h => hr (dvd_iff_isRoot.mpr h)
  have hq' : q.comp (X + C a) = r.comp (X + C a) * X ^ rootMultiplicity a q := by
    conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  rw [hq',action_mul,action_X_pow]
  exact map_eq_zero_iff _ (action_injective _ hr0)

/-- When lower coefficients vanish, just one row contributes to the
coefficient at n plus the first nonzero operator index. -/
theorem first_row {k : Fin (d+1)} (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (n : ℕ) (h : ∀ j < n, f j = 0) :
    action ((Q k).comp (X + C (n : K))) (f n) = 0 := by
  have he := congrFun hf (n+k.val)
  rw [applyOperator,Finset.sum_eq_single k] at he
  · simpa only [shift,if_pos (Nat.le_add_left k.val n),eulerAction,
      Nat.add_sub_cancel,Pi.zero_apply] using he
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [hk i hlt,shift,eulerAction,action]
    · by_cases he' : i.val ≤ n+k.val
      · rw [shift,if_pos he',eulerAction,h _ (by omega),map_zero]
      · rw [shift,if_neg he']
  · simp

variable [CharZero K]

/-- The restriction to the indicial jets is injective. -/
theorem zero_of_jets {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (hj : ∀ n : ℕ, ∀ i < rootMultiplicity (n : K) (Q k), (f n).coeff i = 0) :
    f = 0 := by
  funext n
  change f n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hder := (indicial_kernel hne (n : K) (f n)).mp (first_row hk hf n ih)
    rcases (iterate_derivative_zero_iff _ _).mp hder with he | hd
    · exact he
    · exact leadingCoeff_eq_zero.mp (hj n (f n).natDegree hd)

section Coordinates

variable [DecidableEq K]

private abbrev Jets (q : K[X]) :=
  Σ a : ↥q.roots.toFinset, Fin (rootMultiplicity a.val q)

omit [CharZero K] in
private theorem card_jets (q : K[X]) : Fintype.card (Jets q) = q.roots.card := by
  unfold Jets
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,← count_roots]
  rw [Finset.sum_coe_sort q.roots.toFinset (fun a => q.roots.count a)]
  exact Multiset.toFinset_sum_count_eq q.roots

private def jetMap (Q : Fin (d+1) → K[X]) (k : Fin (d+1)) :
    solutionSpace Q →ₗ[K] (Jets (Q k) → K) where
  toFun f j := (f.val (Function.invFun (Nat.cast : ℕ → K) j.1.val)).coeff j.2.val
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp

private theorem jetMap_injective {k : Fin (d+1)} (hne : Q k ≠ 0)
    (hk : ∀ i < k, Q i = 0) : Function.Injective (jetMap Q k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  apply zero_of_jets hne hk f.property
  intro n i hi
  have hroot : (n : K) ∈ (Q k).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots',← rootMultiplicity_pos']
    exact Nat.zero_lt_of_lt hi
  have he := congrFun hf ⟨⟨(n : K),hroot⟩,⟨i,hi⟩⟩
  change (f.val (Function.invFun (Nat.cast : ℕ → K) (n : K))).coeff i = 0 at he
  rwa [Function.leftInverse_invFun (Nat.cast_injective (R := K)) n] at he

end Coordinates

/-- A fine bound counting roots with multiplicity of the first nonzero
row. Only natural roots enter the injectivity argument. -/
theorem first_row_bound {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0) :
    FiniteDimensional K (solutionSpace Q) ∧
      Module.finrank K (solutionSpace Q) ≤ (Q k).roots.card := by
  classical
  have hi := jetMap_injective hne hk
  refine ⟨FiniteDimensional.of_injective (jetMap Q k) hi,?_⟩
  simpa only [Module.finrank_pi,card_jets] using LinearMap.finrank_le_finrank_of_injective hi

/-- A nonzero Euler operator of order at most m admits at most m
independent logarithmic solutions. -/
theorem dimension_bound (hne : Q ≠ 0) (ho : ∀ j, (Q j).natDegree ≤ m) :
    FiniteDimensional K (solutionSpace Q) ∧ Module.finrank K (solutionSpace Q) ≤ m := by
  classical
  let s := Finset.univ.filter (fun i => Q i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.min' hs
  have hk : Q k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hmin (i) (hi : i < k) : Q i = 0 := by
    by_contra h
    exact hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨hfd,hb⟩ := first_row_bound hk hmin
  exact ⟨hfd,hb.trans ((Polynomial.card_roots' _).trans (ho k))⟩

/-- A full-dimensional family of solutions exhausts the solution space. -/
theorem eq_of_le {W : Submodule K (LogSeries K)} (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ m) (h : W ≤ solutionSpace Q)
    (hr : Module.finrank K W = m) : W = solutionSpace Q := by
  obtain ⟨hfd,hb⟩ := dimension_bound hne ho
  exact Submodule.eq_of_le_of_finrank_le h (hb.trans_eq hr.symm)

end
end BinomialPowerSums.SeedIndicialBound


-- SOURCE: BinomialPowerSums/GeometricObstructionSeeds.lean

/-! # Lower bounds for the zero-exponent blocks of ambient connections

The ordinary quartic and fifth-power minimal modules force multiplicities
at least three and four respectively in any normalized indicial bound
on any ambient connection. The two witnesses use the actual scalar
operators and their existing Frobenius series.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator Polynomial
open HarmonicPeriods DifferentialEquation
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

local notation "realization" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

private theorem realization_C (a : L) : realization (C a) = coefficient a :=
  RatFunc.algebraMap_C _

private theorem realization_X : realization X = logarithm := RatFunc.algebraMap_X

private theorem realization_scalar (a : QK) :
    realization (algebraMap QK L[X] a) = algebraMap QK LogField a := by
  rw [Polynomial.algebraMap_apply,realization_C]
  rfl

private theorem realization_derivative (p : L[X]) :
    realization (Differential.implicitDeriv (C x⁻¹) p) = logDerivative (realization p) :=
  (FormalLog.derivative_polynomial L x⁻¹ p).symm

/-- The coefficientwise logarithmic derivative defines a connection before
passing to the field of rational functions in the logarithm. -/
private def polynomialConnection : Connection QK L[X] where
  deriv := (Differential.implicitDeriv (C x⁻¹)).toAddMonoidHom
  leibniz a p := by
    change Differential.implicitDeriv (C x⁻¹) (a • p) =
      a′ • p + a • Differential.implicitDeriv (C x⁻¹) p
    have ha : (algebraMap QK L a)′ = algebraMap QK L a′ := baseMap_derivative a
    rw [Algebra.smul_def,Algebra.smul_def a′,Algebra.smul_def a,
      Polynomial.algebraMap_apply,Polynomial.algebraMap_apply,Derivation.leibniz,
      Differential.implicitDeriv_C,ha,smul_eq_mul,smul_eq_mul]
    ring

/-- A scalar logarithmic solution yields a polynomial-valued horizontal
functional on the entire operator module. -/
theorem scalar_log_solution {d : ℕ} {P : Fin (d+1) → QK} (p : L[X])
    (hp : ∑ i, algebraMap QK LogField (P i) *
      (logDerivative^[i.val]) (realization p) = 0) :
    ∃ f, LogSolution (scalarOperatorConnection (differentialCoefficients P)) f ∧
      f (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) = p := by
  let M := differentialCoefficients P
  let D := polynomialConnection
  let g := classJetMap D p
  have hg : operatorConnection.Horizontal D g := fun R => (classJetMap_deriv D p R).symm
  have hder (j : ℕ) : realization ((D.deriv^[j]) p) = (logDerivative^[j]) (realization p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact realization_derivative _
  have hz : g M = 0 := by
    apply RatFunc.algebraMap_injective L
    change realization (g M) = realization 0
    simpa only [g,M,classJetMap,differentialCoefficients,map_sum,
      Finsupp.linearCombination_single,Algebra.smul_def,map_mul,realization_scalar,
      hder,map_zero] using hp
  have hk : (differentialRightProduct M).range ≤ LinearMap.ker g := by
    change (classJetMap operatorConnection M).range ≤ _
    rw [classJetMap_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact hz
    | succ n ih =>
      change (operatorConnection.deriv^[n+1]) M ∈ LinearMap.ker g
      rw [Function.iterate_succ_apply']
      exact hg.ker_stable _ ih
  refine ⟨(differentialRightProduct M).range.liftQ (M₂ := Polynomial L) (τ₁₂ := RingHom.id QK) g hk,?_,?_⟩
  · intro y
    obtain ⟨R,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hg R
  · rw [Submodule.liftQ_apply]
    simp [g,classJetMap]

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V} {b : ℕ}

/-- Every ambient realization of the ordinary quartic minimal module
forces a block of size at least three at exponent zero. -/
theorem quartic_residue_lower_bound (h : ResidueBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients
      QuarticJet.Frobenius.rationalOperator)).IsSubquotientOf D) : 3 ≤ b := by
  let p : L[X] := C (emb f₀) * X^2 + C (emb logarithmicOne) * X + C (emb logarithmicZero)
  have he : realization p = logarithmicSolution := by
    simp only [p,map_add,map_mul,map_pow,realization_C,realization_X]
    rfl
  obtain ⟨f,hf,hev⟩ := scalar_log_solution
    (P := QuarticJet.Frobenius.rationalOperator) p (by
      rw [he,rationalOperator_action,logarithmicSolution_equation])
  by_contra! hb
  have hz := (h.subquotient hsub).coeff_eq_zero hf
    (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) 2 (by omega)
  rw [hev] at hz
  have hp : p.coeff 2 = emb f₀ := by simp [p,Polynomial.coeff_X_pow]
  rw [hp,emb_f] at hz
  exact f_ne hz

/-- Every ambient realization of the ordinary fifth-power minimal module
forces a block of size at least four at exponent zero. -/
theorem fifth_residue_lower_bound (h : ResidueBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients
      FifthFrobenius.rationalOperator)).IsSubquotientOf D) : 4 ≤ b := by
  let u := fun i => emb (PowerSeries.map (Rat.castHom ℂ) (FifthFrobenius.solution i))
  let p : L[X] := C (u 0) + C (u 1) * X + C (u 2) * X^2 + C (u 3) * X^3
  have he : realization p = FifthFrobenius.logarithmicSolution := by
    simp only [p,map_add,map_mul,map_pow,realization_C,realization_X]
    rfl
  obtain ⟨f,hf,hev⟩ := scalar_log_solution (P := FifthFrobenius.rationalOperator) p
    (by rw [he]; exact FifthFrobenius.logarithmicSolution_equation)
  by_contra! hb
  have hz := (h.subquotient hsub).coeff_eq_zero hf
    (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) 3 (by omega)
  rw [hev] at hz
  have hp : p.coeff 3 = u 3 := by simp [p,Polynomial.coeff_X_pow]
  rw [hp] at hz
  apply FifthFrobenius.leading_ne_zero
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  apply emb_injective
  rw [map_zero,map_zero]
  exact hz

end
end BinomialPowerSums.GeometricObstruction
