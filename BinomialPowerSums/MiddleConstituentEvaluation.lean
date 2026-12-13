import BinomialPowerSums.MiddleConstituentAlgebraic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring

/-! # Separating finite point evaluations in degree zero

If a finite-dimensional differential module admits a separating family
of horizontal evaluations into finite extensions of the base field, then
every scalar solution of every subquotient has algebraic values over a
solution field without new constants. This includes jointly injective
families of arbitrary cardinality. The criterion does not require the
evaluations to come from a disjoint union of points.
-/

namespace BinomialPowerSums.PeriodSubquotient

open AlgebraicGeometry CategoryTheory ParameterCotangent RelativePeriodAlgebra
open EtaleFieldGaussManin
open scoped Differential

noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
attribute [local instance 2500] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {V : Type} [AddCommGroup V] [Module K V] {D : Connection K V}

/-- Horizontal functions with values in finite extensions separate
the vectors. The extension and the evaluation may depend on the vector. -/
def Connection.SeparatedByFinitePoints (D : Connection K V) : Prop :=
  ∀ x : V, x ≠ 0 → ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (_ : FiniteDimensional K L) (P : Derivation ℤ L L) (p : V →ₗ[K] L),
    (∀ a, P (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a)) ∧
    (∀ y, p (D.deriv y) = P (p y)) ∧ p x ≠ 0

/-- A local description of degree-zero cohomology. Every nonzero
class has a nonvanishing restriction to some reduced finite-type
affine chart, where the absolute differential is given by the
connection times the parameter differential. -/
def Connection.DetectedOnAffineCharts (D : Connection K V) : Prop :=
  ∀ x : V, x ≠ 0 → ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (_ : Algebra.FiniteType K A) (_ : IsReduced A) (f : V →ₗ[K] A),
    (∀ y, KaehlerDifferential.D ℤ A (f y) =
      f (D.deriv y) • KaehlerDifferential.D ℤ A (algebraMap K A RatFunc.X)) ∧ f x ≠ 0

/-- Closed points detect nonzero classes on a reduced affine chart.
The residue field is finite by Zariski's lemma. Applying its lifted
derivation to the absolute differential identity proves horizontality. -/
theorem Connection.DetectedOnAffineCharts.separates (h : D.DetectedOnAffineCharts) :
    D.SeparatedByFinitePoints := by
  intro x hx
  obtain ⟨A,_,_,_,_,f,hd,hx'⟩ := h x hx
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hm : ∃ m : Ideal A, m.IsMaximal ∧ f x ∉ m := by
    by_contra! hn
    apply hx'
    rw [← Ideal.mem_bot, ← hj.out' ⊥ Ideal.isRadical_bot]
    exact Ideal.mem_sInf.mpr fun m hm => hn m hm.2
  obtain ⟨m,hm,hne⟩ := hm
  let L := A ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : FiniteDimensional K L := finite_of_finite_type_of_isJacobsonRing K L
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  let φ : A →ₐ[K] L := Ideal.Quotient.mkₐ K m
  let P := liftEtale L rationalParameter.deriv
  have hp (a : K) : P (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a) :=
    liftEtale_algebraMap L rationalParameter.deriv a
  refine ⟨L,inferInstance,inferInstance,inferInstance,P,φ.toLinearMap.comp f,hp,?_,?_⟩
  · intro y
    have he := congrArg (P.compAlgebraMap A).liftKaehlerDifferential (hd y)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D] at he
    change P (φ (f y)) = f (D.deriv y) • P (φ (algebraMap K A RatFunc.X)) at he
    rw [φ.commutes, hp, rationalParameter_X, map_one, Algebra.smul_def, mul_one] at he
    exact he.symm
  · exact fun he => hne (Ideal.Quotient.eq_zero_iff_mem.mp he)

set_option maxRecDepth 4096 in
theorem fieldH0_separated (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    (fieldH0 L).SeparatedByFinitePoints := by
  have : Smooth (fieldStructureMap L) := (finite_field_projective L).1
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  let P := liftEtale L rationalParameter.deriv
  have hp (a : K) : P (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a) :=
    liftEtale_algebraMap L rationalParameter.deriv a
  intro x hx
  exact ⟨L,inferInstance,inferInstance,inferInstance,P,(fieldEquiv L).toLinearMap,hp,
    fieldEquiv_deriv L P hp,(fieldEquiv L).map_ne_zero_iff.mpr hx⟩

theorem Connection.SeparatedByFinitePoints.restrict (h : D.SeparatedByFinitePoints)
    {S : Submodule K V} (hs : D.Stable S) : (D.restrict S hs).SeparatedByFinitePoints := by
  intro x hx
  obtain ⟨L,_,_,_,P,p,hp,he,hx'⟩ := h x.val (fun he => hx (Subtype.ext he))
  exact ⟨L,inferInstance,inferInstance,inferInstance,P,p.comp S.subtype,hp,fun y => he y.val,hx'⟩

variable [FiniteDimensional K V]
section Closure
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Differential Ω] [DifferentialAlgebra K Ω]
  [IsAlgClosed Ω]

private theorem finite_points_span (h : D.SeparatedByFinitePoints) (g : V →ₗ[K] Ω) :
    g ∈ Submodule.span Ω {f | D.IsSolution f ∧ ∀ x, IsAlgebraic K (f x)} := by
  let T := Submodule.span Ω {f : V →ₗ[K] Ω | D.IsSolution f ∧ ∀ x, IsAlgebraic K (f x)}
  let S := {f : V →ₗ[K] K | (Algebra.linearMap K Ω).comp f ∈ T}
  have hs : Submodule.span K S = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    obtain ⟨L,_,_,_,P,p,hp,he,hx'⟩ := h x hx
    obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_ne_zero K hx'
    refine ⟨ψ.comp p, ?_, hψ⟩
    let u := (AlgHom.toLinearMap : (L →ₐ[K] Ω) → L →ₗ[K] Ω)
    have htop : Submodule.span Ω (Set.range u) = ⊤ :=
      (linearIndependent_algHom_toLinearMap K L Ω).span_eq_top_of_card_eq_finrank'
        (by rw [AlgHom.card K L Ω, Module.finrank_linearMap_self])
    have hl : (Algebra.linearMap K Ω).comp ψ ∈ Submodule.span Ω (Set.range u) :=
      htop.symm ▸ Submodule.mem_top
    change ((Algebra.linearMap K Ω).comp ψ).comp p ∈ T
    generalize (Algebra.linearMap K Ω).comp ψ = r at hl ⊢
    induction hl using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ,rfl⟩ := hf
      refine Submodule.subset_span ⟨?_, ?_⟩
      · intro y
        change (φ (p y))′ = φ (p (D.deriv y))
        rw [he, embedding_solution L P hp]
      · exact fun y => (IsIntegral.of_finite K (p y)).isAlgebraic.algHom φ
    | zero => rw [LinearMap.zero_comp]; exact T.zero_mem
    | add _ _ _ _ ha hb => rw [LinearMap.add_comp]; exact T.add_mem ha hb
    | smul a _ _ ha => rw [LinearMap.smul_comp]; exact T.smul_mem a ha
  have ht (f : V →ₗ[K] K) : (Algebra.linearMap K Ω).comp f ∈ T := by
    have hf : f ∈ Submodule.span K S := by rw [hs]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => rw [LinearMap.comp_zero]; exact T.zero_mem
    | add _ _ _ _ ha hb => rw [LinearMap.comp_add]; exact T.add_mem ha hb
    | smul a _ _ ha => rw [LinearMap.comp_smul]; exact T.smul_of_tower_mem a ha
  let b := Module.finBasis K V
  have he : g = ∑ i, g (b i) • (Algebra.linearMap K Ω).comp (b.coord i) := by
    ext x
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Algebra.smul_def, mul_comm]
    rfl
  rw [he]
  exact T.sum_mem fun i _ => T.smul_mem _ (ht _)

private theorem finite_points_algebraic (h : D.SeparatedByFinitePoints)
    (hc : ∀ c : Ω, c′ = 0 → IsAlgebraic K c)
    {g : V →ₗ[K] Ω} (hg : D.IsSolution g) (x : V) : IsAlgebraic K (g x) := by
  let A := {f : V →ₗ[K] Ω | D.IsSolution f ∧ ∀ y, IsAlgebraic K (f y)}
  let u := fun f : A => f.val
  obtain ⟨ι,b,_,hsp,hli⟩ := exists_linearIndependent' Ω u
  let v := u ∘ b
  have hv : ∀ i, D.IsSolution (v i) := fun i => (b i).property.1
  have hm : g ∈ Submodule.span Ω (Set.range v) := by
    rw [show Set.range v = Set.range (u ∘ b) from rfl, hsp]
    have he : Set.range u = A := Subtype.range_val
    rw [he]
    exact finite_points_span h g
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  change ∑ i ∈ a.support, a i • v i = g at ha
  have hconst := Connection.constants_of_solution_sum a.support a v hv hli (ha.symm ▸ hg)
  rw [← ha, LinearMap.sum_apply]
  apply IsIntegral.isAlgebraic
  apply IsIntegral.sum
  intro i hi
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact (hc (a i) (hconst i hi)).isIntegral.mul ((b i).property.2 x).isIntegral

end Closure

/-- The algebraicity obstruction for a subquotient of a finite-dimensional
module separated by finite point evaluations. -/
theorem Connection.SeparatedByFinitePoints.algebraic (h : D.SeparatedByFinitePoints)
    {U : Type*} [Field U] [Algebra K U] [Differential U] [DifferentialAlgebra K U]
    [Differential.ContainConstants K U]
    {W : Type} [AddCommGroup W] [Module K W] {E : Connection K W}
    (he : E.IsSubquotientOf D) {f : W →ₗ[K] U} (hf : E.IsSolution f) (x : W) :
    IsAlgebraic K (f x) := by
  let F := AlgebraicClosure U
  have : CharZero U := charZero_of_injective_algebraMap (algebraMap K U).injective
  have : Algebra.FormallyEtale U F := Algebra.FormallyEtale.of_isSeparable _ _
  let : Differential F := ⟨liftEtale F (Differential.deriv : Derivation ℤ U U)⟩
  have : DifferentialAlgebra U F := ⟨liftEtale_algebraMap F _⟩
  have : DifferentialAlgebra K F := by
    constructor
    intro a
    rw [IsScalarTower.algebraMap_apply K U F, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  let i := IsScalarTower.toAlgHom K U F
  have hg : E.IsSolution (i.toLinearMap.comp f) := by
    intro y
    change (algebraMap U F (f y))′ = algebraMap U F (f (E.deriv y))
    rw [deriv_algebraMap, hf]
  obtain ⟨S,hS,p,hp,hs⟩ := he
  obtain ⟨y,rfl⟩ := hs x
  apply (isAlgebraic_algHom_iff i i.injective).mp
  exact finite_points_algebraic (h.restrict hS)
    (fun c hc => constant_algebraic_of_integral U (Algebra.IsIntegral.isIntegral c) hc)
    (hg.comp hp) y

/-- The degree-zero cohomology of a finite field spectrum is
finite dimensional, via the horizontal comparison with the field. -/
theorem fieldH0_finite (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    FiniteDimensional K (DivisorialLog.hypercohomology
      (UniversalExterior.sheafDeRhamComplex (fieldStructureMap L)) 0) := by
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  exact Module.Finite.equiv (fieldEquiv L).symm

/-- Scalar solutions on finite-spectrum constituents are algebraic if
the solution field has no new constants. -/
theorem fieldH0_solution_algebraic (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    {U : Type*} [Field U] [Algebra K U] [Differential U] [DifferentialAlgebra K U]
    [Differential.ContainConstants K U]
    {W : Type} [AddCommGroup W] [Module K W] {E : Connection K W}
    (hE : E.IsSubquotientOf (fieldH0 L)) {f : W →ₗ[K] U} (hf : E.IsSolution f) (x : W) :
    IsAlgebraic K (f x) := by
  have := fieldH0_finite L
  exact (fieldH0_separated L).algebraic hE hf x

end
end BinomialPowerSums.PeriodSubquotient
