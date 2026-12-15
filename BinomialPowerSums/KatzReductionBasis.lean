import BinomialPowerSums.KatzReduction

/-!
# Integral and reduced bases of the Euler model

The rational basis itself is a basis of the lattice over its coefficient
order. Its images form a basis over the quotient ring, including when
the quotient is not a field.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic.Model

open PeriodSubquotient RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 55000
local notation "K" => RatFunc ℚ

variable {ι : Type} [Fintype ι]

section Quotient
variable {S M : Type} [CommRing S] [AddCommGroup M] [Module S M]
    (I : Ideal S) (b : Module.Basis ι S M)

omit [Fintype ι] in
private theorem coord_mem_ideal (i : ι) {x : M}
    (hx : x ∈ I • (⊤ : Submodule S M)) : b.repr x i ∈ I := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr x _
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact I.mul_mem_right _ hr
  · intro _ _ ha hb
    rw [map_add,Finsupp.add_apply]
    exact I.add_mem ha hb

private theorem sum_quotient (a : ι → S) :
    (I • (⊤ : Submodule S M)).mkQ (∑ i, a i • b i) =
      ∑ i, Ideal.Quotient.mk I (a i) • (I • (⊤ : Submodule S M)).mkQ (b i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

private theorem independent_quotient :
    LinearIndependent (S ⧸ I) (fun i => (I • (⊤ : Submodule S M)).mkQ (b i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  choose c hc using fun j => Ideal.Quotient.mk_surjective (a j)
  have h : (∑ j, c j • b j) ∈ I • (⊤ : Submodule S M) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (I • (⊤ : Submodule S M)).mkQ (∑ j, c j • b j) = 0
    rw [sum_quotient]
    simpa only [hc] using ha
  rw [←hc i,Ideal.Quotient.eq_zero_iff_mem]
  exact (congrFun (b.repr_sum_self c) i) ▸ coord_mem_ideal I b i h

private theorem spans_quotient :
    ⊤ ≤ Submodule.span (S ⧸ I)
      (Set.range (fun i => (I • (⊤ : Submodule S M)).mkQ (b i))) := by
  intro z _
  obtain ⟨x,rfl⟩ := (I • (⊤ : Submodule S M)).mkQ_surjective z
  rw [←b.sum_repr x,sum_quotient]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

end Quotient

variable {V : Type} [AddCommGroup V] [Module K V]
    {D : Connection K V} {B : Module.Basis ι K V} (R : Model D B)

omit [Fintype ι] in
private def basisVec (i : ι) : R.integralSpace := ⟨B i,R.basis i⟩

private theorem sum_integral (a : ι → orderRing R.generators) :
    (∑ i, a i • R.basisVec i : R.integralSpace).val = ∑ i, (a i).val • B i := by
  change R.integralSpace.subtype (∑ i, a i • R.basisVec i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

private theorem independent_integral :
    LinearIndependent (orderRing R.generators) R.basisVec := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h : ∑ j, (a j).val • B j = 0 := by rw [←R.sum_integral,ha]; rfl
  exact Subtype.ext ((Fintype.linearIndependent_iff.mp B.linearIndependent)
    (fun j => (a j).val) h i)

private theorem spans_integral :
    ⊤ ≤ Submodule.span (orderRing R.generators) (Set.range R.basisVec) := by
  intro x _
  let a (i : ι) : orderRing R.generators := ⟨B.repr x.val i,x.prop i⟩
  have e : ∑ i, a i • R.basisVec i = x := Subtype.ext ((R.sum_integral a).trans (B.sum_repr _))
  rw [←e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

/-- The basis of the integral lattice before reduction. -/
def integralBasis : Module.Basis ι (orderRing R.generators) R.integralSpace :=
  Module.Basis.mk R.independent_integral R.spans_integral

@[simp] theorem integralBasis_apply (i : ι) :
    (R.integralBasis i).val = B i := by
  rw [integralBasis,Module.Basis.mk_apply]
  rfl

/-- Reducing the basis produces a free basis over the actual quotient ring. -/
def reducedBasis (p : ℕ) : Module.Basis ι (R.ResidueRing p) (R.Reduction p) :=
  Module.Basis.mk (independent_quotient (R.reductionIdeal p) R.integralBasis)
    (spans_quotient (R.reductionIdeal p) R.integralBasis)

@[simp] theorem reducedBasis_apply (p : ℕ) (i : ι) :
    R.reducedBasis p i = R.reduce p (R.integralBasis i) := by
  rw [reducedBasis,Module.Basis.mk_apply]
  rfl

/-- Coordinates of an integral vector are its original coordinates. -/
@[simp] theorem integralBasis_repr (v : R.integralSpace) (i : ι) :
    (R.integralBasis.repr v i).val = B.repr v.val i := by
  let a (i : ι) := R.integralBasis.repr v i
  have hv : ∑ j, a j • R.basisVec j = v := by
    simpa only [a,integralBasis,Module.Basis.mk_apply] using R.integralBasis.sum_repr v
  have h : ∑ j, (a j).val • B j = v.val := by rw [←R.sum_integral,hv]
  have h' := congrFun (B.repr_sum_self (fun j => (a j).val)) i
  rw [h] at h'
  exact h'.symm

/-- Reduction in these two bases reduces every coordinate modulo p. -/
@[simp] theorem reducedBasis_repr (p : ℕ) (v : R.integralSpace) (i : ι) :
    (R.reducedBasis p).repr (R.reduce p v) i =
      Ideal.Quotient.mk (R.reductionIdeal p) (R.integralBasis.repr v i) := by
  let a (i : ι) := Ideal.Quotient.mk (R.reductionIdeal p) (R.integralBasis.repr v i)
  have h : ∑ j, a j • R.reducedBasis p j = R.reduce p v := by
    simp only [reducedBasis_apply]
    exact (sum_quotient (R.reductionIdeal p) R.integralBasis
      (R.integralBasis.repr v)).symm.trans
      (congrArg (R.reductionKernel p).mkQ (R.integralBasis.sum_repr v))
  have h' := congrFun ((R.reducedBasis p).repr_sum_self a) i
  rw [h] at h'
  exact h'

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic.Model
