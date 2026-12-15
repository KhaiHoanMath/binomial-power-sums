import BinomialPowerSums.GeometricDegreeLattice
import BinomialPowerSums.GeometricDegreeFiltered

/-! # A basis test for vanishing of a p-curvature power

Modulo p the lifted p-curvature preserves the scalar action, by the
iterated Leibniz rule and Fermat's theorem. Its powers can therefore
be tested on any one fixed rational basis. No choice of the basis
needs to be made compatible with the ramified frame.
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

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b : ℕ}

/-- The multiples of p in an additive lattice. -/
def multiples (S : AddSubgroup V) (p : ℕ) : AddSubgroup V where
  carrier := {v | ∃ w ∈ S, v = p • w}
  zero_mem' := ⟨0,S.zero_mem,(smul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,S.add_mem hx hy,(smul_add ..).symm⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,S.neg_mem hx,(smul_neg ..).symm⟩

variable {B : Module.Basis ι QK V} [Fact p.Prime]
local notation "Lat" => basisLattice B p
local notation "M" => multiples (basisLattice B p) p
local notation "T" => euler D
local notation "U" => curvature (euler D) p

omit [Fintype ι] in
private theorem smul_multiple {a : QK} (ha : Good p (baseMap a))
    {v : V} (hv : v ∈ M) : a • v ∈ M := by
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨a • w,smul_mem_basisLattice B ha hw,smul_comm ..⟩

/-- The lifted p-curvature operator is linear modulo p. -/
theorem curvature_smul (hT : ∀ i, T (B i) ∈ Lat)
    {a : QK} (ha : Good p (baseMap a)) {v : V} (hv : v ∈ Lat) :
    U (a • v) - a • U v ∈ M := by
  have hv' (n : ℕ) : T^[n] v ∈ Lat := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact euler_mem_basisLattice B D hT ih
  let term (i : ℕ) := p.choose i • (scalarEuler^[p-i] a • T^[i] v)
  have hsum :
      (∑ i ∈ Finset.range p, term i) - (scalarEuler^[p] a • v) ∈ M := by
    have hp : p.Prime := Fact.out
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    rw [← Finset.sum_erase_add _ _ h0, show term 0 = scalarEuler^[p] a • v by simp [term],
      add_sub_cancel_right]
    refine AddSubgroup.sum_mem _ fun i hi => ?_
    obtain ⟨hi,hlt⟩ := Finset.mem_erase.mp hi
    obtain ⟨k,hk⟩ := hp.dvd_choose_self hi (Finset.mem_range.mp hlt)
    refine ⟨k • (scalarEuler^[p-i] a • T^[i] v),
      (Lat).nsmul_mem (smul_mem_basisLattice B (ha.euler _) (hv' _)) _,?_⟩
    unfold term
    rw [hk,mul_smul]
  have hprod : T^[p] (a • v) =
      (∑ i ∈ Finset.range p, term i) + a • T^[p] v := by
    rw [iterate_action scalarEuler T (· • ·) (euler_action D),Finset.sum_range_succ,
      Nat.choose_self,Nat.sub_self,one_smul,Function.iterate_zero_apply]
  obtain ⟨c,hc,he⟩ := ha.fermat
  have hc' : (scalarEuler^[p] a • v) - (scalarEuler a • v) ∈ M := by
    rw [← sub_smul,he,smul_assoc]
    exact ⟨_,smul_mem_basisLattice B hc hv,rfl⟩
  rw [curvature_apply,curvature_apply,euler_action,hprod,smul_sub]
  convert (M).neg_mem ((M).add_mem hsum hc') using 1
  abel

theorem curvature_mem (hT : ∀ i, T (B i) ∈ Lat) {v : V} (hv : v ∈ Lat) :
    U v ∈ Lat := by
  apply (Lat).sub_mem (euler_mem_basisLattice B D hT hv)
  suffices ∀ n, T^[n] v ∈ Lat from this _
  intro n
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact euler_mem_basisLattice B D hT ih

theorem curvature_iterate_smul (hT : ∀ i, T (B i) ∈ Lat)
    {a : QK} (ha : Good p (baseMap a)) {v : V} (hv : v ∈ Lat) (b : ℕ) :
    U^[b] (a • v) - a • U^[b] v ∈ M := by
  induction b generalizing v with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply U _ v]
    obtain ⟨w,hw,he⟩ := curvature_smul hT ha hv
    rw [sub_eq_iff_eq_add.mp he]
    have heq (n : ℕ) : U^[n] (p • w + a • U v) = p • U^[n] w + U^[n] (a • U v) := by
      induction n with
      | zero => rfl
      | succ n h => simp only [Function.iterate_succ_apply',h,map_add,map_nsmul]
    have hm (n : ℕ) : U^[n] w ∈ Lat := by
      induction n with
      | zero => exact hw
      | succ n h =>
        rw [Function.iterate_succ_apply']
        exact curvature_mem hT h
    rw [heq,add_sub_assoc]
    exact (M).add_mem ⟨_,hm _,rfl⟩ (ih (curvature_mem hT hv))

/-- All columns of the indicated power vanish in the reduction of the
fixed basis lattice. -/
def MatrixBound (D : Connection QK V) (B : Module.Basis ι QK V) (p : ℕ) [Fact p.Prime]
    (b : ℕ) : Prop :=
  ∀ i, (curvature (euler D) p)^[b] (B i) ∈ multiples (basisLattice B p) p

theorem MatrixBound.apply (h : MatrixBound D B p b) (hT : ∀ i, T (B i) ∈ Lat)
    {v : V} (hv : v ∈ Lat) : U^[b] v ∈ M := by
  have heq (n : ℕ) (x : ι → V) : U^[n] (∑ i, x i) = ∑ i, U^[n] (x i) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sum]
  rw [← B.sum_repr v,heq]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have hi := curvature_iterate_smul hT (hv i) (basis_mem B i) b
  simpa only [sub_add_cancel] using (M).add_mem hi (smul_multiple (hv i) (h i))

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
