import BinomialPowerSums.DifferentialFractionComparison
import BinomialPowerSums.SeedBlocksSimple
import BinomialPowerSums.DifferentialConstantIndependence
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Constants of a differential quotient of finite type

A constant in the fraction field has a nonzero ideal of denominators,
stable under differentiation. Thus it belongs to the simple ring itself.
A transcendental constant would then give uncountably many independent
reciprocals inside a countably generated vector space.
-/

namespace BinomialPowerSums.DifferentialIdeal

open scoped Differential
open Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] DifferentialFraction.differential DifferentialFraction.differentialAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {R L : Type} [CommRing R] [IsDomain R] [Differential R]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F

theorem Simple.constant_ring (hs : Simple R) (x : F) (hx : x′ = 0) :
    ∃ y : R, ι y = x := by
  let J : Ideal R := {
    carrier := {a | ∃ y, ι y = ι a * x}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro a b ⟨y,hy⟩ ⟨z,hz⟩
      exact ⟨y+z,by rw [map_add,hy,hz,← add_mul,map_add]⟩
    smul_mem' := by
      rintro a b ⟨y,hy⟩
      exact ⟨a*y,by rw [smul_eq_mul,map_mul,hy,map_mul,mul_assoc]⟩ }
  have hJ : Stable J := by
    rintro a ⟨y,hy⟩
    exact ⟨y′,by rw [← deriv_algebraMap,hy,Derivation.leibniz,hx,smul_zero,zero_add,
      deriv_algebraMap,smul_eq_mul,mul_comm]⟩
  rcases hs J hJ with h|h
  · obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
    have hb0 : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hbJ : b ∈ J := ⟨a,by rw [mul_div_cancel₀ _ hb0]⟩
    rw [h,Ideal.mem_bot] at hbJ
    exact (hb0 (hbJ ▸ map_zero _)).elim
  obtain ⟨y,hy⟩ := show (1:R) ∈ J from h.symm ▸ Submodule.mem_top
  exact ⟨y,by rwa [map_one,one_mul] at hy⟩

variable [Field L] [Algebra L R] [Algebra.FiniteType L R]

omit [Differential R] [IsDomain R] in
private theorem countable_rank : Module.rank L R ≤ Cardinal.aleph0 := by
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial (R := L) (S := R)).mp
    inferInstance
  have hi : Countable (↥n →₀ ℕ) :=
    Function.Injective.countable (fun u v h => Finsupp.ext (congrFun h) :
      Function.Injective (fun u : ↥n →₀ ℕ => (u : ↥n → ℕ)))
  have he := (MvPolynomial.basisMonomials (↥n) L).mk_eq_rank
  simp only [Cardinal.lift_id] at he
  exact (LinearMap.rank_le_of_surjective f.toLinearMap hf).trans
    (he.ge.trans Cardinal.mk_le_aleph0)

variable [Differential L] [DifferentialAlgebra L R] [Algebra ℂ L]
  [Algebra ℂ R] [IsScalarTower ℂ L R]

theorem Simple.fraction_constants (hs : Simple R)
    (hc : ∀ a : L, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ L c)
    (x : F) (hx : x′ = 0) : ∃ c : ℂ, x = algebraMap ℂ F c := by
  have ht : IsScalarTower ℂ L F := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ R F,IsScalarTower.algebraMap_apply ℂ L R,
      IsScalarTower.algebraMap_apply L R F]
  have hd : DifferentialAlgebra L F := ⟨fun a => by
    rw [IsScalarTower.algebraMap_apply L R F,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply L R F]⟩
  have hconst (c : ℂ) : (algebraMap ℂ F c)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ L F,deriv_algebraMap,(hc _).mpr ⟨c,rfl⟩,map_zero]
  have ha : IsAlgebraic ℂ x := by
    by_contra ht'
    let u : ℂ → F := fun c => (x - algebraMap ℂ F c)⁻¹
    have hi : LinearIndependent ℂ u := (show Transcendental ℂ x from ht').linearIndependent_sub_inv
    have hu (c : ℂ) : (u c)′ = 0 := by
      simp [u,Derivation.leibniz_inv,hx,hconst]
    have hi' : LinearIndependent L u := by
      rw [linearIndependent_iff_finset_linearIndependent]
      intro s
      let e := (Fintype.equivFin s).symm
      rw [← linearIndependent_equiv e]
      exact DifferentialConstants.independent_over_differential_field
        (fun a h => (hc a).mp h) _ (fun i => hu (e i))
        ((hi.comp _ Subtype.val_injective).comp e e.injective)
    choose v hv using fun c => hs.constant_ring _ (hu c)
    have hv' : LinearIndependent L v := by
      apply LinearIndependent.of_comp (DifferentialFraction.inclusion (K := L) (R := R)).toLinearMap
      rw [show (DifferentialFraction.inclusion (K := L) (R := R)).toLinearMap ∘ v = u from funext hv]
      exact hi'
    have hh := hv'.cardinal_le_rank.trans (countable_rank (R := R) (L := L))
    exact not_countable_complex (Cardinal.le_aleph0_iff_set_countable.mp
      (by rwa [Cardinal.mk_univ]))
  have hq := minpoly.monic ha.isIntegral
  have he := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible ha.isIntegral)
  have hz := minpoly.aeval ℂ x
  rw [eq_X_add_C_of_degree_eq_one he,hq.leadingCoeff,C_1,one_mul,aeval_add,aeval_X,
    aeval_C,add_eq_zero_iff_eq_neg] at hz
  exact ⟨-(minpoly ℂ x).coeff 0,by rw [map_neg]; exact hz⟩

end
end BinomialPowerSums.DifferentialIdeal
