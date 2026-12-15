import BinomialPowerSums.GeometricDegreeLattice

/-! # Integral models for arbitrary rational connections

For every fixed rational basis the Euler action is defined on the
free module in that basis over a finitely generated differential
ℤ-subalgebra of ℚ(z). The ring may be required to contain any specified
finite family of additional rational functions.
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

open scoped Classical
local notation "z" => (RatFunc.X : QK)
local notation "inc" => (algebraMap (Polynomial ℚ) QK)

abbrev orderRing (s : Finset QK) : Subalgebra ℤ QK := Algebra.adjoin ℤ (s : Set QK)

private def Stable (s : Finset QK) : Prop :=
  ∀ a ∈ s, a′ ∈ orderRing s

private theorem stable_ring {s : Finset QK} (h : Stable s) {a : QK} (ha : a ∈ orderRing s) :
    a′ ∈ orderRing s := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap a => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy hx' hy' =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx hy') (mul_mem hy hx')

private theorem order_mono {s t : Finset QK} (h : s ⊆ t) : orderRing s ≤ orderRing t :=
  Algebra.adjoin_mono (Finset.coe_subset.mpr h)

private theorem stable_union {s t : Finset QK} (hs : Stable s) (ht : Stable t) :
    Stable (s ∪ t) := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha|ha
  · exact order_mono Finset.subset_union_left (hs a ha)
  · exact order_mono Finset.subset_union_right (ht a ha)

private def Defined (a : QK) : Prop := ∃ s : Finset QK, Stable s ∧ a ∈ orderRing s

private theorem combine {a b c : QK} (ha : Defined a) (hb : Defined b)
    (h : ∀ s, a ∈ orderRing s → b ∈ orderRing s → c ∈ orderRing s) : Defined c := by
  obtain ⟨s,hs,ha⟩ := ha
  obtain ⟨t,ht,hb⟩ := hb
  exact ⟨_,stable_union hs ht,h _ (order_mono Finset.subset_union_left ha)
    (order_mono Finset.subset_union_right hb)⟩

private theorem defined_polynomial (f : Polynomial ℚ) : Defined (inc f) := by
  have hX : Defined z := by
    refine ⟨{z},?_,Algebra.subset_adjoin (by simp)⟩
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    rw [show Differential.deriv z = 1 from rationalParameter_X]
    exact one_mem _
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨{inc (Polynomial.C a)},?_,Algebra.subset_adjoin (by simp)⟩
    intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    rw [show Differential.deriv (inc (Polynomial.C a)) = 0 by
      rw [rationalParameter_algebraMap,Polynomial.derivative_C,map_zero]]
    exact zero_mem _
  | add f g hf hg => rw [map_add]; exact combine hf hg fun _ => add_mem
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,RatFunc.algebraMap_X]
    exact combine ih hX fun _ => mul_mem

private theorem defined_rational (a : QK) : Defined a := by
  induction a using RatFunc.induction_on with
  | f f g _ =>
    have hg : Defined (inc g)⁻¹ := by
      obtain ⟨s,hs,hg⟩ := defined_polynomial g
      let t := insert (inc g)⁻¹ s
      have hsub : orderRing s ≤ orderRing t := order_mono (Finset.subset_insert _ _)
      have hi : (inc g)⁻¹ ∈ orderRing t := Algebra.subset_adjoin (by simp [t])
      refine ⟨t,?_,hi⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rw [Derivation.leibniz_inv,smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem hi 2)) (hsub (stable_ring hs hg))
      · exact hsub (hs _ hx)
    rw [div_eq_mul_inv]
    exact combine (defined_polynomial f) hg fun _ => mul_mem

/-- A finite collection of rational functions lies in a common finite
type differential ring. -/
theorem stable_hull (t : Finset QK) :
    ∃ s : Finset QK, (∀ a ∈ t, a ∈ orderRing s) ∧
      ∀ a ∈ orderRing s, a′ ∈ orderRing s := by
  suffices ∃ s : Finset QK, Stable s ∧ ∀ a ∈ t, a ∈ orderRing s by
    obtain ⟨s,hs,ht⟩ := this
    exact ⟨s,ht,fun _ ha => stable_ring hs ha⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Stable]⟩
  | @insert a t _ ih =>
    obtain ⟨s,hs,ht⟩ := ih
    obtain ⟨u,hu,ha⟩ := defined_rational a
    refine ⟨_,stable_union hs hu,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact order_mono Finset.subset_union_right ha
    · exact order_mono Finset.subset_union_left (ht _ hb)

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]

/-- The free lattice with a fixed rational basis over the chosen ring. -/
def orderLattice (B : Module.Basis ι QK V) (s : Finset QK) : AddSubgroup V where
  carrier := {v | ∀ i, B.repr v i ∈ orderRing s}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro u v hu hv i
    rw [map_add,Finsupp.add_apply]
    exact add_mem (hu i) (hv i)
  neg_mem' := by
    intro u hu i
    rw [map_neg,Finsupp.neg_apply]
    exact neg_mem (hu i)

/-- An integral model of the Euler connection in a given basis. -/
structure Model (D : Connection QK V) (B : Module.Basis ι QK V) where
  generators : Finset QK
  parameter : z ∈ orderRing generators
  stable : ∀ a ∈ orderRing generators, a′ ∈ orderRing generators
  entries : ∀ i, euler D (B i) ∈ orderLattice B generators

theorem exists_model (D : Connection QK V) (B : Module.Basis ι QK V) (t : Finset QK) :
    ∃ R : Model D B, ∀ a ∈ t, a ∈ orderRing R.generators := by
  let a (v : ι × ι) := B.repr (euler D (B v.1)) v.2
  obtain ⟨s,hs,hd⟩ := stable_hull (insert z (t ∪ Finset.univ.image a))
  have h (i) : euler D (B i) ∈ orderLattice B s := by
    intro j
    exact hs _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)))
  exact ⟨⟨s,hs z (Finset.mem_insert_self ..),hd,h⟩,fun _ ha =>
    hs _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))⟩

namespace Model

variable {D : Connection QK V} {B : Module.Basis ι QK V} (R : Model D B)

abbrev lattice := orderLattice B R.generators

omit [Fintype ι] in
theorem basis (i : ι) : B i ∈ R.lattice := by
  classical
  intro j
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  split
  · exact one_mem _
  · exact zero_mem _

omit [Fintype ι] in
theorem smul {a : QK} (ha : a ∈ orderRing R.generators) {v : V}
    (hv : v ∈ R.lattice) : a • v ∈ R.lattice := by
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact mul_mem ha (hv i)

theorem euler_mem {v : V} (hv : v ∈ R.lattice) : euler D v ∈ R.lattice := by
  rw [← B.sum_repr v,map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [euler_action]
  exact R.lattice.add_mem (R.smul (mul_mem R.parameter (R.stable _ (hv i))) (R.basis i))
    (R.smul (hv i) (R.entries i))

/-- The lifted Euler operator on the integral lattice. -/
def action : R.lattice →+ R.lattice where
  toFun v := ⟨euler D v,R.euler_mem v.prop⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

end Model

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
