import BinomialPowerSums.JetOrbitElimination
import BinomialPowerSums.JetOrbitConstraint
import BinomialPowerSums.JetOrbitRelative

/-!
# The sharp upper bound for a new homogeneous column

Pairing against W gives dim W independent linear equations over the
field of the earlier columns. In even exponent the quadratic equation
is nonconstant on the affine fibre. The upper bound uses only the
invariant form, with no hypothesis on the size of the Galois image.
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

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open OrthogonalClosure OrthogonalClosure.Specialization

open JetOrbit GaloisProperties MvPolynomial
set_option backward.isDefEq.respectTransparency.types false

variable {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
  {v : Fin n → K} {z : Fin n → ℂ} {k : ℕ}

theorem GaloisProperties.coordinate_bound (hb : GaloisProperties B h χ)
    (hp : SeedPairing r B F) (hne : B.value v z ≠ 0) (W : Submodule ℂ (Fin n → ℂ))
    (S : IntermediateField K B.Extension)
    (hS : ∀ x ∈ W, ∀ i, B.observations n v i x ∈ S)
    (hs : Even r → 2 * finrank ℂ W < n)
    (p : Fin k → Fin n)
    (hi : AlgebraicIndependent S (fun i => B.observations n v (p i) z)) :
    k ≤ blockLength n r (finrank ℂ W) := by
  obtain ⟨a,b,ha,hb'⟩ := hb.constraints hp hne W S hS
  let Xs := fun y i => B.observations n v i y
  have hz : Fibre a b (Xs z) := by
    have h := hb' 0 (Submodule.zero_mem _)
    rw [add_zero] at h
    exact h
  have hd := dimension a b p ha hz hi
  unfold blockLength
  split
  · rename_i he
    suffices finrank ℂ W + k ≠ n by omega
    intro heq
    obtain ⟨c,hc⟩ := hb.rational_pairing hne hp.preserves
    let R := S
    let Q : MvPolynomial (Fin n) R :=
      ∑ i, (∑ j, C (algebraMap K R (c i j)) * X j) * X i
    have hq (y : Fin n → ℂ) : aeval (Xs y) Q = algebraMap ℂ B.Extension (F y y) := by
      simp only [Q,map_sum,map_mul,aeval_X,aeval_C]
      exact hc y y
    let l := algebraMap K R (algebraMap ℂ K (F z z))
    have hz' : aeval (Xs z) Q = algebraMap R B.Extension l :=
      (hq z).trans (IsScalarTower.algebraMap_apply ℂ K B.Extension _)
    have hdiag (y : Fin n → ℂ) (hy : y ∈ F.orthogonal W) : F (z+y) (z+y) = F z z := by
      apply (algebraMap ℂ B.Extension).injective
      rw [← hq,← hq z]
      exact (transfer a b p ha hz hi heq Q l hz' (Xs (z+y)) (hb' y hy)).trans hz'.symm
    obtain ⟨y,hy,hy'⟩ := anisotropic F W hp.perfect (hp.symmetric he) (by simpa using hs he)
    apply hy'
    have h₁ := hdiag y hy
    have h₂ := hdiag _ ((F.orthogonal W).neg_mem hy)
    simp only [map_add,LinearMap.add_apply,map_neg,LinearMap.neg_apply] at h₁ h₂
    linear_combination h₁ / 2 + h₂ / 2
  · omega

theorem GaloisProperties.initial_bound (hb : GaloisProperties B h χ)
    (hp : SeedPairing r B F) (hne : B.value v z ≠ 0) (W : Submodule ℂ (Fin n → ℂ))
    (S : IntermediateField K B.Extension)
    (hS : ∀ x ∈ W, ∀ i, B.observations n v i x ∈ S)
    (hs : Even r → 2 * finrank ℂ W < n)
    (hi : AlgebraicIndependent S (fun i : Fin k =>
      Differential.deriv^[i.val] (B.closed.value v z))) :
    k ≤ blockLength n r (finrank ℂ W) := by
  let T : (Fin n → K) →ₗ[K] B.Extension :=
    ∑ i, algebraMap ℂ B.Extension (z i) • B.closed.u i
  have he (u : Fin n → K) : T u = B.closed.value u z := by
    simp [T,Frame.value,Fintype.linearCombination_apply,LinearMap.sum_apply,Algebra.smul_def]
  have hl : LinearIndependent K (fun i : Fin k => B.closed.D.deriv^[i.val] v) := by
    apply LinearIndependent.of_comp T
    simp only [Function.comp_def,he,B.closed.value_iterate]
    exact (hi.restrictScalars (algebraMap K S).injective).linearIndependent
  have hk : k ≤ n := by simpa using hl.fintype_card_le_finrank
  apply hb.coordinate_bound hp hne W S hS hs (Fin.castLE hk)
  convert hi using 1
  funext i
  exact B.closed.value_iterate v z i.val

end
end BinomialPowerSums.SeedGalois
