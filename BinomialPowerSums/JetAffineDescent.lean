import BinomialPowerSums.JetOrbitEven

/-!
# Rational descent of an affine solution

If the homogeneous image contains the central scalar −1, a functional
in the homogeneous field whose defect is rational differs from a
horizontal functional by a rational one. We keep the factor two so
the correction has a particularly simple expression.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

local notation "W" => Fin n → K
local notation "A" => B.Extension

/-- Membership of minus the identity in the actual homogeneous group. -/
def Frame.HasNegation (C : Frame n E) : Prop :=
  LinearEquiv.neg ℂ ∈ C.image

theorem ClassicalImage.negation (hg : ClassicalImage r B) : B.HasNegation := by
  obtain ⟨F,_,hF⟩ := hg
  exact (hF _).mpr (by intro x y; simp)

omit [DifferentialAlgebra K E] [IsScalarTower ℂ K E] in
theorem Frame.solution_coordinates (C : Frame n E) (v : (Fin n → K) →ₗ[K] E)
    (hv : C.D.IsSolution v) : ∃ x : Fin n → ℂ, ∀ w, v w = C.value w x := by
  obtain ⟨c,hc⟩ := Connection.constant_coordinates C.D C.u C.horizontal C.independent
    C.span (fun a => (C.constants a).mp) v hv
  exact ⟨c,fun w => by rw [hc]; simp only [Frame.value,Fintype.linearCombination_apply,
    Algebra.smul_def]⟩

theorem GaloisProperties.central_negative (hb : GaloisProperties B h χ)
    (hn : B.HasNegation) :
    ∃ a : automorphisms A, (∀ σ : automorphisms A, a*σ = σ*a) ∧
      ∀ v : W →ₗ[K] A, B.D.IsSolution v → ∀ w, a.val (v w) = -v w := by
  obtain ⟨a,ha⟩ := hn
  refine ⟨a,fun σ => ?_,?_⟩
  · apply hb.faithful
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    let z : Fin n → ℂ := Pi.single i 1
    change B.closed.linearAction (a*σ) z = B.closed.linearAction (σ*a) z
    rw [map_mul,map_mul,ha]
    simp
  · intro v hv w
    obtain ⟨x,hx⟩ := B.closed.solution_coordinates v hv
    rw [hx,← Frame.equivariant,ha,LinearEquiv.neg_apply,map_neg]

/-- Correction of an affine solution inside the generated field. -/
theorem GaloisProperties.affine_correction (hb : GaloisProperties B h χ)
    (hn : B.HasNegation) (v : W →ₗ[K] A)
    (hrat : ∀ w, ∃ k : K, (v w)′ - v (B.D.deriv w) = algebraMap K A k) :
    ∃ q : W →ₗ[K] K,
      B.D.IsSolution ((Algebra.linearMap K A).comp q - (v + v)) := by
  obtain ⟨a,hcomm,hneg⟩ := hb.central_negative hn
  have hd (σ : automorphisms A) : B.D.IsSolution (σ.val.toLinearMap.comp v - v) := by
    intro w
    change (σ.val (v w) - v w)′ = σ.val (v (B.D.deriv w)) - v (B.D.deriv w)
    rw [map_sub,σ.prop]
    obtain ⟨k,hk⟩ := hrat w
    rw [sub_eq_iff_eq_add.mp hk,map_add,σ.val.commutes]
    abel
  have hfix (w : W) (σ : automorphisms A) :
      σ.val (v w + a.val (v w)) = v w + a.val (v w) := by
    have he := hneg _ (hd σ) w
    change a.val (σ.val (v w) - v w) = -(σ.val (v w) - v w) at he
    have ht : a.val (σ.val (v w)) = σ.val (a.val (v w)) :=
      congrArg (fun g : automorphisms A => g.val (v w)) (hcomm σ)
    rw [map_sub,ht] at he
    rw [map_add]
    linear_combination he
  choose b hb' using fun w => (hb.fixed _).mp (hfix w)
  let q : W →ₗ[K] K :=
    { toFun := b
      map_add' := by
        intro w z
        apply (algebraMap K A).injective
        simp only [map_add,hb']
        abel
      map_smul' := by
        intro c w
        apply (algebraMap K A).injective
        rw [hb',RingHom.id_apply,map_smul,smul_eq_mul,map_mul (algebraMap K A),hb',
          mul_add,Algebra.smul_def,map_mul,a.val.commutes] }
  have he : (Algebra.linearMap K A).comp q - (v+v) = a.val.toLinearMap.comp v - v := by
    apply LinearMap.ext
    intro w
    change algebraMap K A (b w) - (v w + v w) = a.val (v w) - v w
    rw [hb']
    abel
  exact ⟨q,he.symm ▸ hd a⟩

/-- The correction descends to the original Laurent field even if the
Galois calculation took place on a ramified cover. -/
theorem GaloisProperties.descend_affine (hb : GaloisProperties B h χ)
    (hn : B.HasNegation) (φ : L →ₐ[K] E)
    (hφ : ∀ x : L, (φ x)′ = φ (laurentD x))
    (v : W →ₗ[K] L) (hrat : ∀ w, ∃ k : K,
      (φ (v w))′ - φ (v (B.D.deriv w)) = algebraMap K E k)
    (hm : ∀ w, φ (v w) ∈ B.field) :
    ∃ q : W →ₗ[K] K, B.D.Horizontal ComplexSeed.ambient
      ((Algebra.linearMap K L).comp q - (v+v)) := by
  let u : W →ₗ[K] A :=
    (φ.toLinearMap.comp v).codRestrict B.field.toSubalgebra.toSubmodule hm
  have hu (w) : ∃ k : K, (u w)′ - u (B.D.deriv w) = algebraMap K A k := by
    obtain ⟨k,hk⟩ := hrat w
    exact ⟨k,Subtype.ext hk⟩
  obtain ⟨q,hq⟩ := hb.affine_correction hn u hu
  refine ⟨q,fun w => ?_⟩
  have he := congrArg Subtype.val (hq w)
  change (algebraMap K E (q w) - (φ (v w) + φ (v w)))′ =
    algebraMap K E (q (B.D.deriv w)) - (φ (v (B.D.deriv w)) + φ (v (B.D.deriv w))) at he
  apply φ.injective
  change φ (algebraMap K L (q (B.D.deriv w)) - (v (B.D.deriv w) + v (B.D.deriv w))) =
    φ (laurentD (algebraMap K L (q w) - (v w + v w)))
  rw [← hφ,map_sub,map_sub,map_add,map_add,φ.commutes,φ.commutes]
  exact he.symm

end
end BinomialPowerSums.SeedGalois
