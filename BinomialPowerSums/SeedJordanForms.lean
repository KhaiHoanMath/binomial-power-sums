import BinomialPowerSums.SeedGaloisProperties
import BinomialPowerSums.SeedJordanMultiplier

/-!
# Invariant forms and descent of the multiplier

Irreducibility makes every nonzero invariant form nondegenerate.
Evaluation at the bottom and top of the unique longest chain then
detects each invariant form, so they form a space of dimension at most
one. In particular the parity of the longest chain forces the symmetry
type, and the alternating half-turn preserves a form whenever it
normalizes an irreducible action with these blocks. Existence of a global
invariant form is a separate question.
-/

namespace BinomialPowerSums.SeedGalois.GaloisProperties

open SeedJordan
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
  {h : Fin r → ℕ} {χ : Fin r → ℂ} {s : Fin r}


/-- Invariance under the constant action of every differential
automorphism of the generated field. -/
def Preserves (B : Frame n E) (F : LinearMap.BilinForm ℂ (Fin n → ℂ)) : Prop :=
  ∀ (σ : automorphisms B.Extension) (x y : (Fin n → ℂ)),
    F ((B.closed.actionMatrix σ).mulVec x) ((B.closed.actionMatrix σ).mulVec y) = F x y

variable {F G : LinearMap.BilinForm ℂ (Fin n → ℂ)}

private theorem separating (hB : GaloisProperties B h χ) (hf : Preserves B F) (hn : F ≠ 0) :
    ∀ x : (Fin n → ℂ), (∀ y, F x y = 0) → x = 0 := by
  have hS : ∀ (σ : automorphisms B.Extension), ∀ x ∈ F.ker,
      (B.closed.actionMatrix σ).mulVec x ∈ F.ker := by
    intro σ x hx
    change F x = 0 at hx
    change F ((B.closed.actionMatrix σ).mulVec x) = 0
    apply LinearMap.ext
    intro y
    have he := hf σ x ((B.closed.actionMatrix σ⁻¹).mulVec y)
    rw [Matrix.mulVec_mulVec, B.closed.actionMatrix_mul_inverse, Matrix.one_mulVec, hx] at he
    exact he
  rcases hB.irreducible F.ker hS with hzero | htop
  · intro x hx
    have he : x ∈ F.ker := LinearMap.mem_ker.mpr (LinearMap.ext hx)
    rwa [hzero, Submodule.mem_bot] at he
  · exact (hn (LinearMap.ker_eq_top.mp htop)).elim

theorem nondegenerate (hB : GaloisProperties B h χ) (hf : Preserves B F) (hn : F ≠ 0) :
    F.Nondegenerate := by
  refine ⟨hB.separating hf hn, ?_⟩
  have hfn : F.flip ≠ 0 := by
    intro hz
    apply hn
    exact LinearMap.ext fun x => LinearMap.ext fun y =>
      congrArg (fun G : LinearMap.BilinForm ℂ (Fin n → ℂ) => G y x) hz
  exact hB.separating (F := F.flip) (fun σ x y => hf σ y x) hfn

/-- The value on one pair of chain vectors determines an invariant form. -/
theorem form_unique (hB : GaloisProperties B h χ)
    (hs : 0 < h s) (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s)
    (hf : Preserves B F) (hn : F ≠ 0) (hg : Preserves B G) :
    ∃ c : ℂ, ∀ x y, G x y = c * F x y := by
  obtain ⟨σ,hσ⟩ := hB.local_element
  obtain ⟨u,v,hpair⟩ := hσ.detect_pair hs hχ hmax
  have hne := hpair F (hB.nondegenerate hf hn) (hf σ)
  let c := G u v / F u v
  let J : LinearMap.BilinForm ℂ (Fin n → ℂ) := G - c • F
  have hJ (x y) : J x y = G x y - c * F x y := rfl
  have hinv : Preserves B J := by
    intro τ x y
    rw [hJ, hJ, hg τ, hf τ]
  have hz : J = 0 := by
    by_contra h
    apply hpair J (hB.nondegenerate hinv h) (hinv σ)
    rw [hJ, show c = G u v / F u v from rfl, div_mul_cancel₀ _ hne, sub_self]
  refine ⟨c, fun x y => sub_eq_zero.mp ?_⟩
  rw [← hJ, hz]
  rfl

/-- The symmetry sign follows from a single Jordan decomposition. -/
theorem form_symmetry (hB : GaloisProperties B h χ)
    (hs : 0 < h s) (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s)
    (hf : Preserves B F) (hn : F ≠ 0) :
    ∀ x y, F y x = (-1 : ℂ) ^ (h s - 1) * F x y := by
  obtain ⟨σ,hσ⟩ := hB.local_element
  obtain ⟨c,hc⟩ := hB.form_unique (G := F.flip) hs hχ hmax hf hn
    (fun τ x y => hf τ y x)
  have he := hσ.symmetry_sign hs hχ hmax (hB.nondegenerate hf hn) (hf σ) hc
  rw [← he]
  exact hc

/-- A normalizer with alternating half-turn blocks must be an isometry,
even when its multiplier was initially unknown. -/
theorem alternating_descent (hB : GaloisProperties B h χ)
    (hs : 0 < h s) (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s)
    (hf : Preserves B F) (hn : F ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : MatrixBlocks A (@alternatingHeight r) (fun j => (-1 : ℂ) ^ j.val)) (hr : 2 ≤ r)
    (hnorm : ∀ σ : automorphisms B.Extension, ∃ τ : automorphisms B.Extension,
      A * B.closed.actionMatrix σ = B.closed.actionMatrix τ * A) :
    ∀ x y, F (A.mulVec x) (A.mulVec y) = F x y := by
  let G : LinearMap.BilinForm ℂ (Fin n → ℂ) := LinearMap.BilinForm.comp F A.mulVecLin A.mulVecLin
  have hg : Preserves B G := by
    intro σ x y
    obtain ⟨τ,hτ⟩ := hnorm σ
    change F (A.mulVec ((B.closed.actionMatrix σ).mulVec x))
      (A.mulVec ((B.closed.actionMatrix σ).mulVec y)) = F (A.mulVec x) (A.mulVec y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hτ, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hf τ]
  obtain ⟨c,hc⟩ := hB.form_unique hs hχ hmax hf hn hg
  have he := hA.alternating_multiplier hr (hB.nondegenerate hf hn) hc
  intro x y
  exact (hc x y).trans (by rw [he, one_mul])
private theorem sign (hr : 2 ≤ r) : (-1 : ℂ)^(r-1-1) = (-1 : ℂ)^r := by
  conv_rhs => rw [show r = r - 1 - 1 + 2 by omega, pow_add]
  norm_num

/-- On the ordinary representation a nonzero invariant bilinear form
has the parity prescribed by the exponent. -/
theorem ordinary_symmetry (hr : 2 ≤ r)
    (hB : GaloisProperties B (@ordinaryHeight r) (fun _ => 1))
    (hf : Preserves B F) (hn : F ≠ 0) :
    F.Nondegenerate ∧ ∀ x y, F y x = (-1 : ℂ)^r * F x y := by
  let s : Fin r := ⟨0,by omega⟩
  have he : ordinaryHeight s = r-1 := by simp [ordinaryHeight,s]
  refine ⟨hB.nondegenerate hf hn, ?_⟩
  rw [← sign hr, ← he]
  apply hB.form_symmetry (s := s) _ rfl _ hf hn
  · rw [he]; omega
  · intro j hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [he, ordinaryHeight]
    split <;> omega

/-- The same parity law holds in the original alternating parameter. -/
theorem alternating_symmetry (hr : 2 ≤ r)
    (hB : GaloisProperties B (@alternatingHeight r) (fun j => (-1 : ℂ) ^ j.val))
    (hf : Preserves B F) (hn : F ≠ 0) :
    F.Nondegenerate ∧ ∀ x y, F y x = (-1 : ℂ)^r * F x y := by
  let s : Fin r := ⟨0,by omega⟩
  have he : alternatingHeight s = r-1 := by simp [alternatingHeight,s]
  refine ⟨hB.nondegenerate hf hn, ?_⟩
  rw [← sign hr, ← he]
  apply hB.form_symmetry (s := s) _ (pow_zero _) _ hf hn
  · rw [he]; omega
  · intro j hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [he, alternatingHeight]
    omega

end
end BinomialPowerSums.SeedGalois.GaloisProperties
