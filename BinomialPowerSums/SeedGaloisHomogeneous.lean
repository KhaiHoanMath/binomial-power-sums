import BinomialPowerSums.SeedGaloisValues
import BinomialPowerSums.SeedGaloisOrigin

/-!
# Consecutive derivatives of every homogeneous solution

For either sign and r ≥ 3, every nonzero solution in the restored
logarithmic space has two algebraically independent consecutive
derivatives over ℂ(z), starting at any prescribed order.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Abstract
variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open ComplexSeed SeedScalarProductRankContinuation SeedFactorialContinuation

theorem makeFrame_pair {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V} {y : V →ₗ[ℂ] E}
    {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (hb : GaloisProperties (makeFrame hm hn b y hi hc he) h χ)
    (hr : 3 ≤ r)
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ →
        (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0)
    (w : V) (hw : w ≠ 0) (k : ℕ) :
    AlgebraicIndependent K ![Differential.deriv^[k] (y w),
      Differential.deriv^[k+1] (y w)] := by
  let C := makeFrame hm hn b y hi hc he
  let v : Fin n → K := Pi.single ⟨0,hn⟩ 1
  have heq : C.value v (b.equivFun w) = y w := by
    rw [Frame.value,Fintype.linearCombination_apply]
    conv_rhs => rw [← b.sum_repr w,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change b.equivFun w i • functional (y (b i)) (Pi.single ⟨0,hn⟩ 1) = _
    rw [functional_single]
    rfl
  have hy : y w ≠ 0 := (map_ne_zero_iff _ hi).mpr hw
  rw [← heq] at hy ⊢
  exact hb.consecutive (hb.chain hr hs) (by omega) _ _ hy k

end Abstract

open FifthComplex SeedScalarProductRankContinuation SeedFactorialContinuation
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 5000
local instance jetCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance jetDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance jetDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_homogeneous (r : ℕ) (hr : 3 ≤ r) (w : LogSeries ℂ)
    (hw : w ∈ restoredProductSpace r) (hne : w ≠ 0) (k : ℕ) :
    AlgebraicIndependent K ![Differential.deriv^[k] (realize w),
      Differential.deriv^[k+1] (realize w)] := by
  have hb := ordinary_galois r (by omega)
  unfold ordinaryFrame at hb
  have hp := makeFrame_pair hb hr (fun _ h => h.ordinary_square_index (by omega))
    ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h)) k
  exact hp

end

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_homogeneous (r : ℕ) (hr : 3 ≤ r) (w : LogSeries ℂ)
    (hw : w ∈ restoredAlternatingProductSpace r) (hne : w ≠ 0) (k : ℕ) :
    AlgebraicIndependent K ![Differential.deriv^[k] (realize w),
      Differential.deriv^[k+1] (realize w)] := by
  have hb := alternating_galois r (by omega)
  unfold alternatingFrame at hb
  have hp := makeFrame_pair hb hr (fun _ h => h.alternating_square_index (by omega))
    ⟨w,hw⟩ (fun h => hne (congrArg Subtype.val h)) k
  exact hp

end

end
end BinomialPowerSums.SeedGalois
