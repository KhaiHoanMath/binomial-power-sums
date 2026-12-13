import BinomialPowerSums.MiddleConstituentTwo
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # A degree-zero monodromy bound

Every embedding of a finite extension of ℚ(z) into an algebraically
closed differential overfield commutes with the extended derivative.
These embeddings provide a full system of scalar-valued solutions.
A monodromy automorphism fixing differential constants permutes the
embeddings, so some positive power fixes every solution. This gives
the bound of length one for finite field spectra and all their
horizontal subquotients, independently of the exponent of a seed.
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

section FiniteField
variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  {Ω : Type*} [Field Ω] [Algebra K Ω]

private theorem embeddings_period (σ : Ω ≃ₐ[K] Ω) :
    ∃ m : ℕ, 0 < m ∧ ∀ (φ : L →ₐ[K] Ω) (x : L), (σ ^ m) (φ x) = φ x := by
  let τ : Equiv.Perm (L →ₐ[K] Ω) := {
    toFun := fun φ => σ.toAlgHom.comp φ
    invFun := fun φ => σ.symm.toAlgHom.comp φ
    left_inv := fun φ => AlgHom.ext fun x => σ.symm_apply_apply (φ x)
    right_inv := fun φ => AlgHom.ext fun x => σ.apply_symm_apply (φ x) }
  have he (m : ℕ) (φ : L →ₐ[K] Ω) (x : L) : (σ ^ m) (φ x) = ((τ ^ m) φ) x := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact congrArg σ ih
  refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
  intro φ x
  rw [he, pow_orderOf_eq_one]
  rfl

variable [Differential Ω] [DifferentialAlgebra K Ω]

/-- Every embedding commutes with the derivative on a finite extension. -/
theorem embedding_solution (P : Derivation ℤ L L)
    (hp : ∀ a, P (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a))
    (φ : L →ₐ[K] Ω) (x : L) : (φ x)′ = φ (P x) := by
  let : Algebra L Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  let d := (Differential.deriv : Derivation ℤ Ω Ω).compAlgebraMap L
  let e := (Algebra.linearMap L Ω).compDer P
  have he : d = e := by
    apply etale_derivation_ext (A := K) L
    intro a
    change (φ (algebraMap K L a))′ = φ (P (algebraMap K L a))
    rw [hp, φ.commutes, φ.commutes, deriv_algebraMap]
  exact DFunLike.congr_fun he x

variable [IsAlgClosed Ω]

private theorem finite_monodromy {V : Type} [AddCommGroup V] [Module K V]
    (D : Connection K V) (e : V ≃ₗ[K] L)
    (P : Derivation ℤ L L)
    (hp : ∀ a, P (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a))
    (he : ∀ x, e (D.deriv x) = P (e x)) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c : Ω, c′ = 0 → σ c = c) :
    D.FullSolutions Ω ∧ D.MonodromyBound σ 1 := by
  let v := fun φ : L →ₐ[K] Ω => φ.toLinearMap.comp e.toLinearMap
  have hv (φ : L →ₐ[K] Ω) : D.IsSolution (v φ) := by
    intro x
    change (φ (e x))′ = φ (e (D.deriv x))
    rw [he, embedding_solution L P hp]
  have hi : LinearIndependent Ω v := by
    apply linearIndependent_iff'.mpr
    intro s a h
    apply linearIndependent_iff'.mp (linearIndependent_algHom_toLinearMap K L Ω) s a
    ext x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, v,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using LinearMap.congr_fun h (e.symm x)
  have : FiniteDimensional K V := Module.Finite.equiv e.symm
  have htop : Submodule.span Ω (Set.range v) = ⊤ :=
    hi.span_eq_top_of_card_eq_finrank' (by
      rw [AlgHom.card K L Ω, Module.finrank_linearMap_self, e.finrank_eq])
  constructor
  · intro f
    apply Submodule.span_mono (s := Set.range v) ?_ (htop.symm ▸ Submodule.mem_top)
    rintro _ ⟨φ,rfl⟩
    exact hv φ
  obtain ⟨m, hm, hφ⟩ := embeddings_period L σ
  refine ⟨m, hm, ?_⟩
  intro f hf x
  have hs : f ∈ Submodule.span Ω (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change ∑ i ∈ a.support, a i • v i = f at ha
  have hc := Connection.constants_of_solution_sum a.support a v hv hi (ha.symm ▸ hf)
  change (σ ^ m) (f x) - f x = 0
  rw [sub_eq_zero, ← ha, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  have hfix (j : ℕ) : (σ ^ j) (a i) = a i := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      exact (congrArg σ ih).trans (hσ _ (hc i hi'))
  change (σ ^ m) (a i * i (e x)) = a i * i (e x)
  rw [map_mul, hfix, hφ]

set_option maxRecDepth 4096 in
/-- The monodromy bound in degree zero for the actual Gauss–Manin
connection of every finite field extension of ℚ(z). -/
theorem fieldH0_monodromy (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c : Ω, c′ = 0 → σ c = c) :
    (fieldH0 L).FullSolutions Ω ∧ (fieldH0 L).MonodromyBound σ 1 := by
  have : Smooth (fieldStructureMap L) := (finite_field_projective L).1
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  let P := liftEtale L rationalParameter.deriv
  have hp (a : K) : P (algebraMap K L a) = algebraMap K L (rationalParameter.deriv a) :=
    liftEtale_algebraMap L rationalParameter.deriv a
  exact finite_monodromy L (fieldH0 L) (fieldEquiv L) P hp (fieldEquiv_deriv L P hp) σ hσ

/-- A nontrivial unipotent block precludes a horizontal subquotient of
the cohomology of any finite field spectrum. -/
theorem Connection.HasLongBlock.not_fieldH0 [CharZero Ω]
    {V : Type} [AddCommGroup V] [Module K V] {D : Connection K V}
    {σ : Ω ≃ₐ[K] Ω} {q : ℕ} (h : D.HasLongBlock σ q)
    (hσ : ∀ c : Ω, c′ = 0 → σ c = c) (hq : 0 < q) :
    ¬ D.IsSubquotientOf (fieldH0 L) := by
  obtain ⟨hfull,hb⟩ := fieldH0_monodromy L σ hσ
  exact h.excludes hfull hb hq

end FiniteField
end
end BinomialPowerSums.PeriodSubquotient
