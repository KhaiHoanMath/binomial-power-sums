import BinomialPowerSums.JetProductRealize
import BinomialPowerSums.SignedCriticalDisk
import BinomialPowerSums.OrdinaryCriticalLocal

/-!
# A local motion of just the largest label

In the localization of the joint field all matrices of smaller
spectral size split over the base Laurent field. The largest one
does not split. Thus some local automorphism moves one of its entries
and fixes the whole field of every smaller system.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000


open DifferentialMatrix LucasRelations

local instance locationJetDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance (priority := 2500) locationJetModL : Module ℂ L := Algebra.toModule
local instance (priority := 2501) locationJetSmulL : SMul ℂ L :=
  (inferInstance : Algebra ℂ L).toSMul

variable {U : Type} [Field U] [Algebra ℂ U] [Algebra K U] [Algebra L U] [Differential U]
  [DifferentialAlgebra L U] [IsScalarTower ℂ L U]
  {z : ℂ}
  (hp : ∀ a : K, algebraMap K U a = algebraMap L U (place z a))


section
variable {n : ℕ}
include hp

omit [Algebra ℂ U] [Differential U] [DifferentialAlgebra L U] [IsScalarTower ℂ L U] in
theorem map_at_place (A : Matrix (Fin n) (Fin n) K) :
    (A.map (place z)).map (algebraMap L U) = A.map (algebraMap K U) :=
  Matrix.ext fun i j => (hp (A i j)).symm

omit [IsScalarTower ℂ L U] in
theorem movement (C : Frame n U) (hn : ¬ SplitSystem (C.system.map (place z)))
    (hf : ∀ x : U, (∀ τ : U ≃ₐ[L] U, (∀ y, (τ y)′ = τ y′) → τ x = x) →
      ∃ a : L, algebraMap L U a = x) :
    ∃ τ : U ≃ₐ[L] U, (∀ y, (τ y)′ = τ y′) ∧
      ∃ i j, τ (C.matrix i j) ≠ C.matrix i j := by
  by_contra! hs
  apply hn
  refine descend_system _ C.unit ?_ (fun i j => hf _ (fun τ ht => hs τ ht i j))
  rw [map_at_place hp]
  exact C.equation

theorem fixed_matrix (C : Frame n U) (hs : SplitSystem (C.system.map (place z)))
    (τ : automorphisms U) (ht : ∀ a : L, τ.val (algebraMap L U a) = algebraMap L U a)
    (i j : Fin n) : τ.val (C.matrix i j) = C.matrix i j := by
  obtain ⟨Y,hY⟩ := hs
  let Z := mapUnit (algebraMap L U) Y
  have hZ : derivative Z.val = C.system.map (algebraMap K U) * Z.val := by
    rw [show Z = mapUnit (algebraMap L U) Y from rfl,mapUnit_val,
      derivative_map (algebraMap L U) (fun x => deriv_algebraMap x),hY,
      ← map_at_place hp,Matrix.map_mul]
  let T := Z⁻¹*C.unit
  have hT : derivative T.val = 0 := transition_horizontal Z C.unit _ hZ C.equation
  have ht' (k l) : τ.val (T.val k l) = T.val k l := by
    obtain ⟨c,hc⟩ := (C.constants (T.val k l)).mp (congrFun (congrFun hT k) l)
    rw [hc,IsScalarTower.algebraMap_apply ℂ L U,ht]
  have he : C.matrix = Z.val * T.val := (Z.mul_inv_cancel_left C.unit.val).symm
  have hz (i k) : τ.val (Z.val i k) = Z.val i k := ht (Y.val i k)
  rw [he,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul,hz,ht']

theorem fixed_field (C : Frame n U) (hs : SplitSystem (C.system.map (place z)))
    (τ : automorphisms U) (ht : ∀ a : L, τ.val (algebraMap L U a) = algebraMap L U a)
    (x : U) (hx : x ∈ C.field) : τ.val x = x := by
  rw [Frame.field,PeriodSubquotient.Connection.solutionField_eq_basis (Pi.basisFun K (Fin n))] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hx
    simp only [Pi.basisFun_apply]
    exact fixed_matrix hp C hs τ ht j i
  | algebraMap a => exact τ.val.commutes a
  | add _ _ _ _ hx hy => rw [map_add,hx,hy]
  | mul _ _ _ _ hx hy => rw [map_mul,hx,hy]
  | inv _ _ hx => rw [map_inv₀,hx]

end
end
end BinomialPowerSums.JetProduct
