import BinomialPowerSums.SeedJordanForms

/-!
# Exclusion of the sign character on invariant pairings

When the half-turn has a unique longest Jordan chain at eigenvalue
one, it cannot change the sign of a nonzero form preserved up to
sign by the whole irreducible Galois action. In particular a pairing
on the quadratic cover descends once the half-turn exchanges the sheets.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan FifthComplex
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000

variable {r n : ℕ} {U : Type} [Field U] [Algebra K U] [Algebra ℂ U]
  [Differential U] [IsScalarTower ℂ K U] [DifferentialAlgebra K U] {B : Frame n U}
  {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}

def RelativePairing (B : Frame n U) (F : LinearMap.BilinForm ℂ (Fin n → ℂ)) : Prop :=
  ∀ σ : automorphisms B.Extension, ∃ c : ℂ, ∀ x y,
    F ((B.closed.actionMatrix σ).mulVec x) ((B.closed.actionMatrix σ).mulVec y) = c * F x y

private theorem separating_sign {h : Fin r → ℕ} {χ : Fin r → ℂ}
    (hb : GaloisProperties B h χ) (hf : RelativePairing B F) (hn : F ≠ 0) :
    ∀ x : (Fin n → ℂ), (∀ y, F x y = 0) → x = 0 := by
  have hS : ∀ (σ : automorphisms B.Extension), ∀ x ∈ F.ker,
      (B.closed.actionMatrix σ).mulVec x ∈ F.ker := by
    intro σ x hx
    change F x = 0 at hx
    change F ((B.closed.actionMatrix σ).mulVec x) = 0
    apply LinearMap.ext
    intro y
    obtain ⟨c,hc⟩ := hf σ
    have he := hc x ((B.closed.actionMatrix σ⁻¹).mulVec y)
    rw [Matrix.mulVec_mulVec, B.closed.actionMatrix_mul_inverse, Matrix.one_mulVec, hx,
      LinearMap.zero_apply,mul_zero] at he
    exact he
  rcases hb.irreducible F.ker hS with hzero | htop
  · intro x hx
    have he : x ∈ F.ker := LinearMap.mem_ker.mpr (LinearMap.ext hx)
    rwa [hzero, Submodule.mem_bot] at he
  · exact (hn (LinearMap.ker_eq_top.mp htop)).elim

theorem GaloisProperties.no_sign_change (hr : 2 ≤ r)
    (hb : GaloisProperties B (@alternatingHeight r) (fun j => (-1:ℂ)^j.val))
    (hf : RelativePairing B F) {τ : automorphisms B.Extension}
    (ht : MatrixBlocks (B.closed.actionMatrix τ) (@alternatingHeight r)
      (fun j => (-1:ℂ)^j.val))
    (he : ∀ x y,F ((B.closed.actionMatrix τ).mulVec x)
      ((B.closed.actionMatrix τ).mulVec y) = -F x y) : F = 0 := by
  by_contra hn
  have hp : F.flip ≠ 0 := by
    intro hz
    apply hn
    exact LinearMap.ext fun x => LinearMap.ext fun y =>
      congrArg (fun G : LinearMap.BilinForm ℂ (Fin n → ℂ) => G y x) hz
  have hs : RelativePairing B F.flip := by
    intro σ
    obtain ⟨c,h⟩ := hf σ
    exact ⟨c,fun x y => h y x⟩
  have hnd : F.Nondegenerate := ⟨separating_sign hb hf hn,separating_sign hb hs hp⟩
  have hneg : (-1:ℂ) = 1 := ht.alternating_multiplier hr hnd (fun x y => by
    rw [he,neg_one_mul])
  norm_num at hneg

theorem GaloisProperties.descend_pairing (hr : 2 ≤ r)
    (hb : GaloisProperties B (@alternatingHeight r) (fun j => (-1:ℂ)^j.val))
    {τ : automorphisms B.Extension}
    (ht : MatrixBlocks (B.closed.actionMatrix τ) (@alternatingHeight r)
      (fun j => (-1:ℂ)^j.val))
    {a : B.Extension} (ha : τ.val a = -a)
    (hs : ∀ σ : automorphisms B.Extension, σ.val a = a ∨ σ.val a = -a)
    (hf : ∀ σ : automorphisms B.Extension, σ.val a = a → ∀ x y,
      F ((B.closed.actionMatrix σ).mulVec x) ((B.closed.actionMatrix σ).mulVec y) = F x y) :
    GaloisProperties.Preserves B F := by
  let A := B.closed.actionMatrix
  let D := LinearMap.BilinForm.comp F (A τ).mulVecLin (A τ).mulVecLin - F
  have hD (x y) : D x y = F ((A τ).mulVec x) ((A τ).mulVec y) - F x y := rfl
  have hi : (τ⁻¹).val a = -a := by
    apply τ.val.injective
    change τ.val (τ.val.symm a) = _
    rw [τ.val.apply_symm_apply,map_neg,ha,neg_neg]
  have hm (σ ρ : automorphisms B.Extension) (v : Fin n → ℂ) :
      (A σ).mulVec ((A ρ).mulVec v) = (A (σ*ρ)).mulVec v := by
    rw [Matrix.mulVec_mulVec,show A (σ*ρ) = _ from B.closed.actionMatrix_mul _ _]
  have hoff (σ : automorphisms B.Extension) (hσ : σ.val a = -a) (x y) :
      F ((A σ).mulVec x) ((A σ).mulVec y) = F ((A τ).mulVec x) ((A τ).mulVec y) := by
    have h : (σ*τ⁻¹).val a = a := by
      change σ.val ((τ⁻¹).val a) = _
      rw [hi,map_neg,hσ,neg_neg]
    have he := hf (σ*τ⁻¹) h ((A τ).mulVec x) ((A τ).mulVec y)
    change F ((A _).mulVec _) ((A _).mulVec _) = _ at he
    rwa [hm,hm,inv_mul_cancel_right] at he
  have hneg (σ : automorphisms B.Extension) (hσ : σ.val a = -a) (x y) :
      D ((A σ).mulVec x) ((A σ).mulVec y) = -D x y := by
    have h : (τ*σ).val a = a := by
      change τ.val (σ.val a) = a
      rw [hσ,map_neg,ha,neg_neg]
    rw [hD,hD,hm,hm,hoff σ hσ,show F ((A _).mulVec _) ((A _).mulVec _) = _
      from hf (τ*σ) h x y,neg_sub]
  have hrel : RelativePairing B D := by
    intro σ
    rcases hs σ with hσ|hσ
    · refine ⟨1,fun x y => ?_⟩
      have h : (τ*σ).val a = -a := by
        change τ.val (σ.val a) = _
        rw [hσ,ha]
      change D ((A σ).mulVec x) ((A σ).mulVec y) = _
      rw [one_mul,hD,hD,hm,hm,hoff _ h,show F ((A _).mulVec _) ((A _).mulVec _) = _
        from hf σ hσ x y]
    · exact ⟨-1,fun x y => by rw [neg_one_mul]; exact hneg _ hσ x y⟩
  have hzero := hb.no_sign_change hr hrel ht (hneg τ ha)
  intro σ x y
  rcases hs σ with hσ|hσ
  · exact hf _ hσ x y
  · exact (hoff _ hσ x y).trans (sub_eq_zero.mp ((hD x y).symm.trans (by rw [hzero]; rfl)))

end
end BinomialPowerSums.SeedGalois
