import BinomialPowerSums.SeedBlocksConstants
import BinomialPowerSums.SeedGaloisDescent

/-!
# Base change of a generated fundamental solution field

Over a differential extension with the same complex constants the
solution ring can acquire new relations. We take a simple quotient of
its scalar extension. The original simple ring still injects, and the
fraction field of the quotient has exactly the same constants.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open DifferentialMatrix
open FifthComplex (K)
open scoped Differential TensorProduct RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] DifferentialTensorProduct.differential
  DifferentialTensorProduct.left_differentialAlgebra
  DifferentialFraction.differential DifferentialFraction.differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 10000

variable {n : ℕ} {E L : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E] (B : Frame n E)
  [Field L] [Algebra K L] [Algebra ℂ L] [IsScalarTower ℂ K L]
  [Differential L] [DifferentialAlgebra K L]

variable {R : Type} [CommRing R] [IsDomain R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]

omit [IsDomain R] [Algebra K R] [IsScalarTower K L R] [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  [Algebra ℂ L] [IsScalarTower ℂ K L] [Differential L] [DifferentialAlgebra K L] in
private theorem generated {F : Type} [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    [Algebra R F] [IsScalarTower L R F] [IsFractionRing R F]
    (q : L ⊗[K] solutionRing (K := K) B.unit →ₐ[L] R) (hq : Function.Surjective q)
    (φ : E →ₐ[K] F) (he : ∀ a : solutionRing (K := K) B.unit,
      algebraMap R F (q ((1:L) ⊗ₜ[K] a)) = φ a) :
    IsFractionRing (solutionRing (K := L) (mapUnit φ.toRingHom B.unit)) F := by
  let S := solutionRing (K := L) (mapUnit φ.toRingHom B.unit)
  have : FaithfulSMul S F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have hi : solutionRing (K := K) B.unit ≤ (S.restrictScalars K).comap φ := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change φ (coordinates B.unit i) ∈ S
    rw [← show coordinates (mapUnit φ.toRingHom B.unit) i =
      φ (coordinates B.unit i) from coordinates_mapUnit _ _ _]
    exact coordinate_mem_solutionRing _ _
  have hmem (x : R) : algebraMap R F x ∈ S := by
    obtain ⟨a,rfl⟩ := hq x
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]; exact S.zero_mem
    | add a b ha hb => rw [map_add,map_add]; exact S.add_mem ha hb
    | tmul b a =>
      rw [show b ⊗ₜ[K] a = b • ((1:L) ⊗ₜ[K] a) by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,Algebra.smul_def,
        map_mul,he,← IsScalarTower.algebraMap_apply L R F]
      exact S.mul_mem (S.algebraMap_mem b) (hi a.prop)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective R x
  exact ⟨⟨_,hmem a⟩,⟨_,hmem b⟩,hab.symm⟩

variable (L)
theorem extension (hB : B.field = ⊤)
    (hc : ∀ a : L, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ L c) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra L F) (_ : Algebra ℂ F)
      (_ : IsScalarTower K L F) (_ : IsScalarTower ℂ K F) (_ : IsScalarTower ℂ L F)
      (_ : Differential F) (_ : DifferentialAlgebra L F) (_ : DifferentialAlgebra K F)
      (φ : E →ₐ[K] F), (∀ x, φ x′ = (φ x)′) ∧
      (∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c) ∧
      IsFractionRing (solutionRing (K := L) (mapUnit φ.toRingHom B.unit)) F := by
  let S := solutionRing (K := K) B.unit
  let := ringDifferential B.system B.unit B.equation
  have := ringDifferentialAlgebra B.system B.unit B.equation
  have hS : Algebra.FiniteType K S := solutionRing_finiteType _
  have := B.fraction hB
  let T := L ⊗[K] S
  have hT : Algebra.FiniteType L T := Algebra.FiniteType.baseChange L
  have hno := Algebra.FiniteType.isNoetherianRing L T
  obtain ⟨I,hI,hne,hs⟩ := DifferentialIdeal.maximal_quotient (R := T)
  let R := T ⧸ I
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hne
  let := DifferentialIdeal.quotientDifferential I hI
  have := DifferentialIdeal.quotientDifferentialAlgebra (K := L) I hI
  have hds : DifferentialIdeal.Simple R := hs
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hd : IsDomain R := hds.domain (L := L)
  have hR : Algebra.FiniteType L R := Algebra.FiniteType.quotient L I
  let q : T →ₐ[L] R := Ideal.Quotient.mkₐ L I
  let g : S →ₐ[K] R := (q.restrictScalars K).comp Algebra.TensorProduct.includeRight
  have hg (a : S) : g a′ = (g a)′ := by
    change Ideal.Quotient.mk I ((1:L) ⊗ₜ[K] a′) = (Ideal.Quotient.mk I ((1:L) ⊗ₜ[K] a))′
    rw [DifferentialIdeal.quotient_derivative]
    exact congrArg (Ideal.Quotient.mk I) (DifferentialTensorProduct.derivative_includeRight a).symm
  have hgj : Function.Injective g := by
    have hker : DifferentialIdeal.Stable (RingHom.ker g) := by
      intro x hx
      rw [RingHom.mem_ker,hg,RingHom.mem_ker.mp hx,map_zero]
    exact (RingHom.injective_iff_ker_eq_bot g).mpr
      ((B.ring_simple _ hker).resolve_right (RingHom.ker_ne_top g))
  let F := FractionRing R
  let f : S →ₐ[K] F := (DifferentialFraction.inclusion (K := K) (R := R)).comp g
  have hfi : Function.Injective f := (IsFractionRing.injective R F).comp hgj
  let φ : E →ₐ[K] F := IsFractionRing.liftAlgHom hfi
  have he (a : S) : algebraMap R F (g a) = φ a :=
    (IsFractionRing.lift_algebraMap (g := f.toRingHom) hfi a).symm
  have hφ (x : E) : φ x′ = (φ x)′ := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective S x
    have hd (a : S) : ((a : E))′ = (a′ : S) := rfl
    change φ (((a : E)/(b : E))′) = (φ ((a : E)/(b : E)))′
    simp only [Derivation.leibniz_div,hd,map_div₀,map_mul,map_sub,map_inv₀,map_pow,
      smul_eq_mul,← he,hg,deriv_algebraMap]
  have hLF : DifferentialAlgebra L F := ⟨fun a => by
    rw [IsScalarTower.algebraMap_apply L R F,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply L R F]⟩
  have hKF : DifferentialAlgebra K F := ⟨fun a => by
    rw [IsScalarTower.algebraMap_apply K L F,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply K L F]⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,hLF,hKF,φ,hφ,fun x => ⟨?_,?_⟩,?_⟩
  · exact hds.fraction_constants hc x
  · rintro ⟨c,rfl⟩
    rw [IsScalarTower.algebraMap_apply ℂ L F,deriv_algebraMap,(hc _).mpr ⟨c,rfl⟩,map_zero]
  · exact B.generated q Ideal.Quotient.mk_surjective φ he

end
end BinomialPowerSums.SeedGalois.Frame
