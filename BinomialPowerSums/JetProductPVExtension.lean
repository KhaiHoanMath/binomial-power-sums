import BinomialPowerSums.JetProductPVJoin

/-!
# Intermediate differential fields in a finite compositum

Two complementary Galois operations are available for every differential
subfield. Its differential automorphisms extend, and it is exactly the field
fixed by the automorphisms of the compositum acting trivially on it.
-/

namespace BinomialPowerSums.JetProduct
open Set SeedGalois PeriodSubquotient DifferentialMatrix CompanionJets
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

namespace PV

variable {E : Type} [Field E] [Algebra K E] [Differential E] [DifferentialAlgebra K E]
  {M T : IntermediateField K E}
  (h : PV M) (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))
  (hle : T ≤ M) (ht : ∀ x ∈ T, x′ ∈ T)

include h hc hle ht

theorem extend (σ : T ≃ₐ[K] T) (hσ : Compatible T σ) :
    ∃ g : M ≃ₐ[K] M, Compatible M g ∧
      ∀ x, g (IntermediateField.inclusion hle x) = IntermediateField.inclusion hle (σ x) := by
  let : Algebra K T := T.toSubalgebra.algebra
  let : Algebra K M := M.toSubalgebra.algebra
  let : Differential M := Connection.restrictedDifferential M h.stable
  let : DifferentialAlgebra K M := Connection.restrictedDifferential_algebra M h.stable
  let : Differential T := Connection.restrictedDifferential T ht
  let i := IntermediateField.inclusion hle
  let : Algebra T M := i.toRingHom.toAlgebra
  let : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : DifferentialAlgebra T M := ⟨fun _ => rfl⟩
  let : Algebra ℂ M := ((algebraMap K M).comp (algebraMap ℂ K)).toAlgebra
  let : IsScalarTower ℂ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc' : ∀ x : M, x′ = 0 → ∃ c : ℂ, x = algebraMap ℂ M c :=
    JetExtension.induced_constants hc M.val (fun _ => rfl)
  have h0 (c : ℂ) : (algebraMap ℂ M c)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ K M,deriv_algebraMap,
      FifthSolutionField.base_constant_derivative,map_zero]
  obtain ⟨n,_,_,A,Y,hY,hfrac⟩ := h.system
  have hs (x : T) : σ x′ = (σ x)′ := Subtype.ext (hσ x x′ rfl).symm
  obtain ⟨g,hg,he⟩ := exists_differential_automorphism_extension hc' h0 A Y hY σ hs
  refine ⟨g,?_,he⟩
  intro x y hxy
  have heq : x′ = y := Subtype.ext hxy
  exact congrArg M.val ((hg x).symm.trans (congrArg g heq))

theorem fixed (x : M)
    (hx : ∀ g : M ≃ₐ[K] M, Compatible M g →
      (∀ y : T, g (IntermediateField.inclusion hle y) = IntermediateField.inclusion hle y) →
      g x = x) : (x : E) ∈ T := by
  let : Algebra K T := T.toSubalgebra.algebra
  let : Algebra K M := M.toSubalgebra.algebra
  let : Differential M := Connection.restrictedDifferential M h.stable
  let : DifferentialAlgebra K M := Connection.restrictedDifferential_algebra M h.stable
  let : Differential T := Connection.restrictedDifferential T ht
  let i := IntermediateField.inclusion hle
  let : Algebra T M := i.toRingHom.toAlgebra
  let : IsScalarTower K T M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : DifferentialAlgebra T M := ⟨fun _ => rfl⟩
  let : Algebra ℂ M := ((algebraMap K M).comp (algebraMap ℂ K)).toAlgebra
  let : IsScalarTower ℂ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc' : ∀ x : M, x′ = 0 → ∃ c : ℂ, x = algebraMap ℂ M c :=
    JetExtension.induced_constants hc M.val (fun _ => rfl)
  have h0 (c : ℂ) : (algebraMap ℂ M c)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ K M,deriv_algebraMap,
      FifthSolutionField.base_constant_derivative,map_zero]
  obtain ⟨n,_,_,A,Y,hY,hfrac⟩ := h.system
  let : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  let : Algebra ℂ T := ((algebraMap K T).comp (algebraMap ℂ K)).toAlgebra
  let : IsScalarTower ℂ T M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := A.map (algebraMap K T)
  have hB : derivative Y.val = B.map (algebraMap T M)*Y.val := by
    rw [hY]
    congr 1
  let R := solutionRing (K := K) Y
  let V := solutionRing (K := T) Y
  have hle' : R ≤ V.restrictScalars K := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact coordinate_mem_solutionRing Y a
  let : FaithfulSMul V M := (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  let : IsFractionRing V M := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective R z
    exact ⟨⟨a,hle' a.prop⟩,⟨b,hle' b.prop⟩,he.symm⟩
  have hf (g : M ≃ₐ[T] M) (hg : ∀ a : M, (g a)′ = g a′) : g x = x := by
    apply hx (g.restrictScalars K) _ (fun y => g.commutes y)
    intro a b hab
    have heq : a′ = b := Subtype.ext hab
    exact congrArg M.val ((hg a).trans (congrArg g heq))
  obtain ⟨a,ha⟩ := fixed_element_mem_base hc' h0 B Y hB x hf
  rw [← ha]
  exact a.prop

end PV
end
end BinomialPowerSums.JetProduct
