import BinomialPowerSums.KatzOrderBasic

/-!
# Integral restrictedness of the Euler derivation

The intermediate terms of the iterated product formula carry an explicit
factor p. Starting from constants and the coordinate, adjoining polynomial
inverses therefore gives differential orders on which the Euler derivation
has zero p-curvature modulo p at every prime, uniformly on the whole order.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
local notation "K" => RatFunc ℚ

open Finset

theorem prime_action_mod {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (U : A →+ A) (T : B →+ B) (m : A → B → B)
    (h : ∀ x y, T (m x y) = m (U x) y + m x (T y))
    {p : ℕ} (hp : p.Prime) (x : A) (y : B) (N : AddSubgroup B)
    (hm : ∀ i j : ℕ, m (U^[i] x) (T^[j] y) ∈ N) :
    ∃ w ∈ N, T^[p] (m x y) = m (U^[p] x) y + m x (T^[p] y) + p • w := by
  have e (i : ℕ) (hi : i ∈ (range p).erase 0) :
      ∃ w ∈ N, p.choose i • m (U^[p-i] x) (T^[i] y) = p • w := by
    obtain ⟨hne,hlt⟩ := mem_erase.mp hi
    obtain ⟨k,hk⟩ := hp.dvd_choose_self hne (mem_range.mp hlt)
    rw [hk,mul_smul]
    exact ⟨_,N.nsmul_mem (hm _ _) k,rfl⟩
  choose! w hw he using e
  refine ⟨∑ i ∈ (range p).erase 0, w i,N.sum_mem hw,?_⟩
  rw [iterate_action U T m h,sum_range_succ,Nat.choose_self,Nat.sub_self,one_smul,
    Function.iterate_zero_apply,← add_sum_erase (range p) _ (mem_range.mpr hp.pos),
    sum_congr rfl he,smul_sum,Nat.choose_zero_right,Nat.sub_zero,one_smul,
    Function.iterate_zero_apply]
  abel


local notation "z" => (RatFunc.X : K)
local notation "inc" => (algebraMap (Polynomial ℚ) K)

variable {s t : Finset K} {a b : K}

def RestrictedAt (s : Finset K) (a : K) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ y ∈ orderRing s, scalarEuler a - scalarEuler^[p] a = p • y

theorem RestrictedAt.mono (ha : RestrictedAt s a) (h : s ⊆ t) : RestrictedAt t a := by
  intro p hp
  obtain ⟨y,hy,e⟩ := ha p hp
  exact ⟨y,Algebra.adjoin_mono (R:=ℤ) (coe_subset.mpr h) hy,e⟩

private theorem const_restricted (ha : a′ = 0) : RestrictedAt s a := by
  intro p hp
  have he : scalarEuler a = 0 := by change z * a′ = 0; rw [ha,mul_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hz (n : ℕ) : scalarEuler^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
  exact ⟨0,zero_mem _,by rw [Function.iterate_succ_apply,he,hz,sub_zero,smul_zero]⟩

private theorem coord_restricted : RestrictedAt s z := by
  have he : scalarEuler z = z := by
    change z * z′ = z
    rw [show z′ = 1 from rationalParameter_X,mul_one]
  have hz (n : ℕ) : scalarEuler^[n] z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,he]
  exact fun _ _ => ⟨0,zero_mem _,by rw [he,hz,sub_self,smul_zero]⟩

theorem RestrictedAt.add (ha : RestrictedAt s a) (hb : RestrictedAt s b) :
    RestrictedAt s (a+b) := by
  intro p hp
  obtain ⟨x,hx,he⟩ := ha p hp
  obtain ⟨y,hy,hf⟩ := hb p hp
  have h (n : ℕ) : scalarEuler^[n] (a+b) = scalarEuler^[n] a + scalarEuler^[n] b := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply' scalarEuler n,ih,map_add]
  exact ⟨_,add_mem hx hy,by rw [map_add,h,smul_add,← he,← hf]; abel⟩

private theorem restricted_mul (hs : DifferentialOrder s) (ha : a ∈ orderRing s)
    (hb : b ∈ orderRing s) {p : ℕ} (hp : p.Prime) :
    ∃ w ∈ orderRing s, scalarEuler (a*b) - scalarEuler^[p] (a*b) =
      (scalarEuler a - scalarEuler^[p] a) * b + a * (scalarEuler b - scalarEuler^[p] b) -
        p • w := by
  have h (x y : K) : scalarEuler (x*y) = scalarEuler x * y + x * scalarEuler y := by
    change z * (x*y)′ = z * x′ * y + x * (z * y′)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  have it {x : K} (hx : x ∈ orderRing s) (n : ℕ) : scalarEuler^[n] x ∈ orderRing s := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact mul_mem hs.1 (hs.2 _ ih)
  obtain ⟨w,hw,he⟩ := prime_action_mod scalarEuler scalarEuler (· * ·) h hp a b
    (orderRing s).toSubring.toAddSubgroup (fun i j => (orderRing s).mul_mem (it ha i) (it hb j))
  exact ⟨w,hw,by rw [he,h,sub_mul,mul_sub]; abel⟩

theorem RestrictedAt.mul (hs : DifferentialOrder s) (ha : a ∈ orderRing s)
    (hb : b ∈ orderRing s) (ha' : RestrictedAt s a) (hb' : RestrictedAt s b) :
    RestrictedAt s (a*b) := by
  intro p hp
  obtain ⟨x,hx,he⟩ := ha' p hp
  obtain ⟨y,hy,hf⟩ := hb' p hp
  obtain ⟨w,hw,hw'⟩ := restricted_mul hs ha hb hp
  exact ⟨_,sub_mem (add_mem (mul_mem hx hb) (mul_mem ha hy)) hw,by
    rw [hw',he,hf,smul_sub,smul_add,smul_mul_assoc,mul_smul_comm]⟩

theorem RestrictedAt.inv (hs : DifferentialOrder s) (ha : a ∈ orderRing s)
    (hb : a⁻¹ ∈ orderRing s) (hna : a ≠ 0) (ha' : RestrictedAt s a) :
    RestrictedAt s a⁻¹ := by
  intro p hp
  obtain ⟨x,hx,he⟩ := ha' p hp
  obtain ⟨w,hw,hw'⟩ := restricted_mul hs ha hb hp
  rw [mul_inv_cancel₀ hna,he] at hw'
  have e : scalarEuler 1 - scalarEuler^[p] 1 = 0 := by
    have h : scalarEuler 1 = 0 := by simp [scalarEuler]
    have hz (n : ℕ) : scalarEuler^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [Function.iterate_succ_apply,h,hz,sub_zero]
  rw [e] at hw'
  refine ⟨_,mul_mem hb (sub_mem hw (mul_mem hx hb)),mul_left_cancel₀ hna ?_⟩
  rw [← mul_smul_comm,← mul_assoc,mul_inv_cancel₀ hna,one_mul,smul_sub,← smul_mul_assoc]
  exact eq_sub_of_add_eq' (sub_eq_zero.mp hw'.symm)

structure RestrictedOrder (s : Finset K) : Prop where
  differential : DifferentialOrder s
  generators : ∀ a ∈ s, RestrictedAt s a

theorem RestrictedOrder.all (hs : RestrictedOrder s) (a : K) (ha : a ∈ orderRing s) :
    RestrictedAt s a := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hs.generators a ha
  | algebraMap a => exact const_restricted (Derivation.map_algebraMap ..)
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ hx hy hx' hy' => exact RestrictedAt.mul hs.differential hx hy hx' hy'


private theorem restrict_mono (h : s ⊆ t) : orderRing s ≤ orderRing t :=
  Algebra.adjoin_mono (coe_subset.mpr h)

private theorem stable_of_coords (h : ∀ a ∈ s, a′ ∈ orderRing s) :
    ∀ a ∈ orderRing s, a′ ∈ orderRing s := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | algebraMap a => rw [Derivation.map_algebraMap]; exact zero_mem _
  | mem x hx => exact h x hx
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy hx' hy' =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx hy') (mul_mem hy hx')

theorem RestrictedOrder.union (hs : RestrictedOrder s) (ht : RestrictedOrder t) :
    RestrictedOrder (s ∪ t) := by
  have h := restrict_mono (s:=s) (t:=s ∪ t) subset_union_left
  have k := restrict_mono (s:=t) (t:=s ∪ t) subset_union_right
  refine ⟨⟨h hs.differential.1,stable_of_coords ?_⟩,?_⟩
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact h (hs.differential.2 _ (Algebra.subset_adjoin ha))
    · exact k (ht.differential.2 _ (Algebra.subset_adjoin ha))
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact (hs.generators a ha).mono subset_union_left
    · exact (ht.generators a ha).mono subset_union_right

private theorem order_z : RestrictedOrder {z} := by
  refine ⟨⟨Algebra.subset_adjoin (by simp),stable_of_coords ?_⟩,?_⟩
  · intro a ha
    obtain rfl := mem_singleton.mp ha
    rw [show z′ = 1 from rationalParameter_X]
    exact one_mem _
  · intro a ha
    obtain rfl := mem_singleton.mp ha
    exact coord_restricted

private def InOrder (x : K) : Prop := ∃ s, RestrictedOrder s ∧ x ∈ orderRing s

private theorem combine {c : K} (ha : InOrder a) (hb : InOrder b)
    (h : ∀ s, a ∈ orderRing s → b ∈ orderRing s → c ∈ orderRing s) : InOrder c := by
  obtain ⟨s,hs,ha⟩ := ha
  obtain ⟨t,ht,hb⟩ := hb
  exact ⟨_,hs.union ht,h _ (restrict_mono subset_union_left ha)
    (restrict_mono subset_union_right hb)⟩

private theorem in_poly (f : Polynomial ℚ) : InOrder (inc f) := by
  induction f using Polynomial.induction_on with
  | C a =>
    let c := inc (Polynomial.C a)
    have hc : c′ = 0 := by
      unfold c
      rw [rationalParameter_algebraMap,Polynomial.derivative_C,map_zero]
    refine ⟨{c,z},⟨⟨Algebra.subset_adjoin (by simp),stable_of_coords ?_⟩,?_⟩,
      Algebra.subset_adjoin (by simp [c])⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [hc]; exact zero_mem _
      · exact restrict_mono (subset_insert ..) (order_z.differential.2 _ (Algebra.subset_adjoin hx))
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact const_restricted hc
      · exact (order_z.generators x hx).mono (subset_insert ..)
  | add f g hf hg => rw [map_add]; exact combine hf hg fun _ => add_mem
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,RatFunc.algebraMap_X]
    exact combine ih ⟨_,order_z,order_z.differential.1⟩ fun _ => mul_mem

private theorem in_rat (a : K) : InOrder a := by
  induction a using RatFunc.induction_on with
  | f f g hg =>
    have hg' : InOrder (inc g)⁻¹ := by
      obtain ⟨s,hs,ha⟩ := in_poly g
      let t := insert (inc g)⁻¹ s
      have hsub : orderRing s ≤ orderRing t := restrict_mono (subset_insert _ _)
      have hi : (inc g)⁻¹ ∈ orderRing t := Algebra.subset_adjoin (by simp [t])
      have hd : DifferentialOrder t := by
        refine ⟨hsub hs.differential.1,stable_of_coords ?_⟩
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · rw [Derivation.leibniz_inv,smul_eq_mul]
          exact mul_mem (neg_mem (pow_mem hi 2)) (hsub (hs.differential.2 _ ha))
        · exact hsub (hs.differential.2 _ (Algebra.subset_adjoin hx))
      refine ⟨t,⟨hd,?_⟩,hi⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact RestrictedAt.inv hd (hsub ha) hi (RatFunc.algebraMap_ne_zero hg)
          ((hs.all _ ha).mono (subset_insert ..))
      · exact (hs.generators _ hx).mono (subset_insert ..)
    rw [div_eq_mul_inv]
    exact combine (in_poly f) hg' fun _ => mul_mem

/-- Restricted differential orders are cofinal among the finite systems of
coefficients. The choice of order is independent of the prime. -/
theorem restricted_order (w : Finset K) : ∃ s, w ⊆ s ∧ RestrictedOrder s := by
  induction w using Finset.induction_on with
  | empty => exact ⟨_,empty_subset _,order_z⟩
  | @insert a w _ ih =>
    obtain ⟨s,hw,hs⟩ := ih
    obtain ⟨t,ht,ha⟩ := in_rat a
    let u := s ∪ t
    have hu : RestrictedOrder u := hs.union ht
    have hau : a ∈ orderRing u := restrict_mono subset_union_right ha
    have he : orderRing (insert a u) = orderRing u := by
      apply le_antisymm _ (restrict_mono (subset_insert _ _))
      apply Algebra.adjoin_le
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact hau
      · exact Algebra.subset_adjoin hx
    refine ⟨insert a u,insert_subset_insert a (hw.trans subset_union_left),⟨?_,?_⟩⟩
    · unfold DifferentialOrder
      rw [he]
      exact hu.differential
    · intro x hx
      apply RestrictedAt.mono _ (subset_insert ..)
      apply hu.all
      rw [← he]
      exact Algebra.subset_adjoin hx

end
end BinomialPowerSums.KatzOrder
