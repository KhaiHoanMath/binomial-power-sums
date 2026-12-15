import BinomialPowerSums.JetOrbitField
import BinomialPowerSums.JetOrbitCoordinates

/-!
# Rational equations on the homogeneous derivative columns

The coefficients of the invariant pairing in derivative coordinates
are unique. Galois descent therefore makes every coefficient rational
over the original parameter, even for the signed equation.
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

open JetOrbit GaloisProperties
set_option backward.isDefEq.respectTransparency.types false

variable {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
  {v : Fin n → K} {z : Fin n → ℂ}

theorem GaloisProperties.separates (hb : GaloisProperties B h χ) (hne : B.value v z ≠ 0) :
    Separates (B.observations n v) := by
  intro a ha
  apply wronskian_test (B.observations n v) (B.closed.value v) B.closed.constants
    (hb.evaluation hne).inj (fun i x => B.closed.value_iterate v x i.val) ⊤
    (by simp) a
  intro u _
  rw [combination_apply]
  exact ha u

theorem GaloisProperties.rational_pairing (hb : GaloisProperties B h χ)
    (hne : B.value v z ≠ 0) (hf : Preserves B F) :
    ∃ a : Fin n → Fin n → K, ∀ x y,
      (∑ i, (∑ j, algebraMap K B.Extension (a i j) * B.observations n v j y) *
        B.observations n v i x) = algebraMap ℂ B.Extension (F y x) := by
  let f := B.observations n v
  have hs := hb.separates hne
  obtain ⟨a,ha⟩ := bilinear f hs F
  have ht (σ : automorphisms B.Extension) : (fun i j => σ.val (a i j)) = a := by
    let g := B.closed.linearAction σ
    have he (i : Fin n) (x : Fin n → ℂ) : σ.val (f i x) = f i (g x) :=
      (B.closed.equivariant σ _ x).symm
    apply bilinear_unique f hs
    intro x y
    obtain ⟨x,rfl⟩ := g.surjective x
    obtain ⟨y,rfl⟩ := g.surjective y
    have hm := congrArg σ.val (ha x y)
    simp only [map_sum,map_mul,he,Frame.automorphism_constant] at hm
    rw [hm,ha,hf.image g ⟨σ,rfl⟩]
  choose c hc using fun i j => (hb.fixed (a i j)).mp
    (fun σ => congrFun (congrFun (ht σ) i) j)
  refine ⟨c,fun x y => ?_⟩
  simp_rw [hc]
  exact ha x y

open MvPolynomial

theorem GaloisProperties.orthogonal_dependence (hb : GaloisProperties B h χ)
    (hp : SeedPairing r B F) (he : Even r) (hne : B.value v z ≠ 0) :
    ¬ AlgebraicIndependent K
      (fun i : Fin n => Differential.deriv^[i.val] (B.value v z)) := by
  intro hi
  let x := fun y i => B.observations n v i y
  have hz : AlgebraicIndependent K (x z) := by
    apply AlgebraicIndependent.of_comp B.field.val
    convert hi using 1
    funext i
    change B.field.val (B.closed.value _ _) = _
    rw [B.closed_value,← B.value_iterate]
    rfl
  obtain ⟨a,ha⟩ := hb.rational_pairing hne hp.preserves
  let Q : MvPolynomial (Fin n) K := ∑ i, (∑ j, C (a i j) * X j) * X i
  have hq (y : Fin n → ℂ) : aeval (x y) Q = algebraMap ℂ B.Extension (F y y) := by
    simp only [Q,map_sum,map_mul,aeval_X,aeval_C]
    exact ha y y
  have hconst : Q = C (algebraMap ℂ K (F z z)) := by
    apply hz
    rw [hq,aeval_C,IsScalarTower.algebraMap_apply ℂ K B.Extension]
  have hdiag (y : Fin n → ℂ) : F y y = 0 := by
    apply (algebraMap ℂ B.Extension).injective
    have h0 := hq 0
    rw [hconst,aeval_C] at h0
    rw [← hq,hconst,aeval_C,h0,map_zero]
  apply hp.nonzero
  refine LinearMap.ext fun y => LinearMap.ext fun w => ?_
  change F y w = 0
  have hd := hdiag (y+w)
  simp only [map_add,LinearMap.add_apply,hdiag,(hp.symmetric he).eq w y] at hd
  linear_combination hd / 2

end
end BinomialPowerSums.SeedGalois
