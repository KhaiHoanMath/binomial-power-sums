import BinomialPowerSums.JetPrimitiveIntegrands

/-!
# Independence in primitive coordinates for any finite family of lifts

Expand the inhomogeneous functionals in a basis of horizontal functionals.
Their coefficients are primitives over the homogeneous field. If a
nontrivial combination of these primitives is in that field, applying
matrix units to its derivative gives a nonzero combination of the
original functionals taking all its values in the homogeneous field.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 9000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}
local notation "V" => Fin n → ℂ
local notation "W" => Fin n → K



namespace Frame

theorem expansion_inclusion (B : Frame n E) (a : Fin n → B.Extension) (v : W) :
    algebraMap B.Extension E (B.closed.expansion a v) =
      B.expansion (fun i => algebraMap B.Extension E (a i)) v := by
  simp only [expansion,map_sum,map_mul]
  rfl

theorem expansion_rational (B : Frame n E) (a : Fin n → E)
    (hrat : ∀ v, ∃ k : K, B.expansion a v = algebraMap K E k) :
    ∃ b : Fin n → B.Extension, (∀ i, a i = algebraMap B.Extension E (b i)) ∧
      ∀ v, ∃ k : K, B.closed.expansion b v = algebraMap K B.Extension k := by
  let g := Fintype.linearCombination E B.u a
  have hg (v : W) : g v = B.expansion a v := by
    simp only [g,expansion,Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
  have hm (v : W) : g v ∈ B.field.toSubalgebra.toSubmodule := by
    obtain ⟨k,hk⟩ := hrat v
    rw [hg,hk]
    exact B.field.algebraMap_mem k
  obtain ⟨b,hb⟩ := B.closed.expansion_exists (g.codRestrict _ hm)
  have he (v : W) : B.expansion (fun i => algebraMap B.Extension E (b i)) v = B.expansion a v := by
    rw [← expansion_inclusion,hb,← hg]
    rfl
  refine ⟨b,congrFun (B.expansion_injective (funext he)).symm,fun v => ?_⟩
  obtain ⟨k,hk⟩ := hrat v
  refine ⟨k, (algebraMap B.Extension E).injective ?_⟩
  rw [expansion_inclusion,he,hk,← IsScalarTower.algebraMap_apply K B.Extension E]

omit [DifferentialAlgebra K E] in
theorem constants_in_base (B : Frame n E) (x : E) (hx : x′ = 0) :
    ∃ b : B.Extension, x = algebraMap B.Extension E b := by
  obtain ⟨c,hc⟩ := (B.constants x).mp hx
  exact ⟨algebraMap ℂ B.Extension c,hc.trans (IsScalarTower.algebraMap_apply ℂ K E c)⟩

end Frame
local notation "A" => B.Extension

variable {I : Type} [Fintype I]

theorem GaloisProperties.primitives_independent (hg : GaloisProperties B h χ)
    (hv : RankOneVariation B.image) (y : I → Fin n → E)
    (hrat : ∀ j v, ∃ k : K, B.expansion (fun i => (y j i)′) v = algebraMap K E k)
    (hsep : ∀ c : I → ℂ, (∀ i, (∑ j, c j • y j i) ∈ B.field) → c = 0) :
    AlgebraicIndependent A (fun p : I × Fin n => y p.1 p.2) := by
  let : DifferentialAlgebra A E := ⟨fun _ => rfl⟩
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  choose b hb he using fun j => B.expansion_rational _ (hrat j)
  have hd (c : ℂ) (j : I) (i : Fin n) :
      (c • y j i)′ = algebraMap A E (algebraMap ℂ A c * b j i) := by
    rw [Algebra.smul_def,Derivation.leibniz,
      (B.constants _).mpr ⟨c,rfl⟩,smul_zero,add_zero,smul_eq_mul,hb,map_mul,
      IsScalarTower.algebraMap_apply ℂ K E]
    rfl
  refine JetPrimitive.independent B.constants B.constants_in_base
    (fun p => ⟨_,hb p.1 p.2⟩) ?_
  rintro c ⟨z,hz⟩
  have hz' : z′ = ∑ p, algebraMap ℂ A (c p) * b p.1 p.2 := by
    apply (algebraMap A E).injective
    rw [← deriv_algebraMap,← hz,map_sum,map_sum]
    exact Finset.sum_congr rfl fun p _ => hd _ _ _
  funext p
  have hz0 : (fun j => c (j,p.2)) = 0 := by
    obtain ⟨w,hw⟩ := hg.exact_columns hv b he c z hz' p.2
    apply hsep
    intro i
    have hh : ((∑ j, c (j,p.2) • y j i) - algebraMap A E (w i))′ = 0 := by
      rw [map_sub,map_sum,deriv_algebraMap,hw,map_sum]
      simp only [hd,sub_self]
    obtain ⟨a,ha⟩ := B.constants_in_base _ hh
    rw [sub_eq_iff_eq_add.mp ha,← map_add]
    exact (a + w i).property
  exact congrFun hz0 p.1

theorem GaloisProperties.affine_expansion (hg : GaloisProperties B h χ)
    (hv : RankOneVariation B.image) (f : I → (Fin n → K) →ₗ[K] E)
    (hrat : ∀ j v, ∃ k : K, (f j v)′ - f j (B.D.deriv v) = algebraMap K E k)
    (hsep : ∀ c : I → ℂ, (∀ v, (∑ j, c j • f j v) ∈ B.field) → c = 0) :
    ∃ y : I → Fin n → E, (∀ j v, B.expansion (y j) v = f j v) ∧
      AlgebraicIndependent A (fun p : I × Fin n => y p.1 p.2) := by
  choose y hy using fun j => B.expansion_exists (f j)
  refine ⟨y,hy,hg.primitives_independent hv y (fun j v => ?_) (fun c hc => ?_)⟩
  · rw [← Frame.expansion_derivative,hy,hy]
    exact hrat j v
  apply hsep
  intro v
  have he : ∑ j, c j • f j v = ∑ i, (∑ j, c j • y j i) * B.u i v := by
    simp only [← hy,Frame.expansion,Finset.smul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [smul_mul_assoc]
  rw [he]
  exact B.field.sum_mem fun i _ => B.field.mul_mem (hc i) (Connection.solutionField_value B.u i v)

end
end BinomialPowerSums.SeedGalois
