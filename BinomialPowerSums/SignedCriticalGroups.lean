import BinomialPowerSums.SignedCriticalForms
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Conjugacy to the standard matrix groups

The equivalences below commute with the defining solution actions.
For an even exponent the target preserves the identity Gram matrix
under ordinary transpose over ℂ. For an odd exponent the target uses
the block matrix J on two copies of a space of half the seed order.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex (K)
open scoped Differential RatFunc Matrix
noncomputable section
attribute [local instance] FifthComplex.parameter Frame.baseAlgebra Frame.inclusionAlgebra
  Frame.baseTower Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 7000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}

namespace ClassicalForms
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem flip_matrix (A : Matrix ι ι ℂ) :
    A.toBilin'.flip = Aᵀ.toBilin' := by
  apply LinearMap.BilinForm.toMatrix'.injective
  rw [LinearMap.BilinForm.toMatrix'_toBilin']
  ext i j
  change LinearMap.BilinForm.toMatrix' A.toBilin' j i = A j i
  rw [LinearMap.BilinForm.toMatrix'_toBilin']

private theorem standard_preserves (A M : Matrix ι ι ℂ) :
    (∀ x y, A.toBilin' (M.mulVec x) (M.mulVec y) = A.toBilin' x y) ↔ Mᵀ * A * M = A := by
  rw [← Matrix.toBilin'.injective.eq_iff,← Matrix.toBilin'_comp]
  exact ⟨fun h => LinearMap.ext₂ h,fun h x y => DFunLike.congr_fun (DFunLike.congr_fun h x) y⟩

private theorem matrix_equiv {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
    (hf : FullIsometryGroup B.image F) (A : Matrix ι ι ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (he : ∀ x y, A.toBilin' (e x) (e y) = F x y)
    {G : Type} [Group G] (m : G → Matrix ι ι ℂ) (hi : Function.Injective m)
    (h1 : m 1 = 1) (hm : ∀ g k, m (g*k) = m g * m k)
    (hg : ∀ M, (∃ g, m g = M) ↔ Mᵀ * A * M = A) :
    ∃ φ : automorphisms B.Extension ≃* G,
      ∀ σ x, e (B.closed.linearAction σ x) = (m (φ σ)).mulVec (e x) := by
  have hpre (g : G) : ∃ σ : automorphisms B.Extension,
      ∀ x, e (B.closed.linearAction σ x) = (m g).mulVec (e x) := by
    have hinv (g k : G) (h : g*k = 1) (x : ι → ℂ) :
        (m g).mulVec ((m k).mulVec x) = x := by
      rw [Matrix.mulVec_mulVec,← hm,h,h1,Matrix.one_mulVec]
    let t : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
      { (m g).toLin' with
        invFun := (m g⁻¹).mulVec
        left_inv := hinv g⁻¹ g (inv_mul_cancel g)
        right_inv := hinv g g⁻¹ (mul_inv_cancel g) }
    let f := (e.trans t).trans e.symm
    have hf' (x) : e (f x) = (m g).mulVec (e x) := e.apply_symm_apply _
    have h : f ∈ B.image := by
      apply (hf f).mpr
      intro x y
      rw [← he,← he x y,hf',hf']
      exact (standard_preserves A _).mpr ((hg _).mp ⟨g,rfl⟩) _ _
    obtain ⟨σ,hσ⟩ := h
    exact ⟨σ,by rw [hσ]; exact hf'⟩
  choose u hu using hpre
  let f : G →* automorphisms B.Extension :=
    { toFun := u
      map_one' := by
        apply B.linearAction_injective
        apply LinearEquiv.ext
        intro x
        apply e.injective
        rw [hu,h1,Matrix.one_mulVec,map_one]
        rfl
      map_mul' := by
        intro g k
        apply B.linearAction_injective
        apply LinearEquiv.ext
        intro x
        apply e.injective
        rw [map_mul,hu,hm]
        change _ = e (B.closed.linearAction (u g) (B.closed.linearAction (u k) x))
        rw [hu,hu,Matrix.mulVec_mulVec] }
  have hb : Function.Bijective f := by
    constructor
    · intro g k hk
      change u g = u k at hk
      apply hi
      apply Matrix.ext_of_mulVec_single
      intro i
      obtain ⟨x,hx⟩ := e.surjective (Pi.single i 1)
      rw [← hx,← hu,← hu,hk]
    · intro σ
      let s := (e.symm.trans (B.closed.linearAction σ)).trans e
      let M := LinearMap.toMatrix' s.toLinearMap
      have hM (x) : M.mulVec (e x) = e (B.closed.linearAction σ x) := by
        unfold M
        rw [LinearMap.toMatrix'_mulVec]
        change e (B.closed.linearAction σ (e.symm (e x))) = _
        rw [e.symm_apply_apply]
      have h : Mᵀ * A * M = A := by
        apply (standard_preserves A M).mp
        intro x y
        obtain ⟨x,rfl⟩ := e.surjective x
        obtain ⟨y,rfl⟩ := e.surjective y
        rw [hM,hM,he,he]
        exact (hf _).mp ⟨σ,rfl⟩ _ _
      obtain ⟨g,hg'⟩ := (hg M).mpr h
      refine ⟨g,B.linearAction_injective (LinearEquiv.ext fun x => e.injective ?_)⟩
      change e (B.closed.linearAction (u g) x) = _
      rw [hu,hg',hM]
  let φ := MulEquiv.ofBijective f hb
  refine ⟨φ.symm,fun σ x => ?_⟩
  rw [← hu,show u (φ.symm σ) = σ from φ.apply_symm_apply σ]

end ClassicalForms

open ClassicalForms

attribute [local instance] starRingOfComm

/-- The ambient complex orthogonal group, including determinant −1. -/
theorem ClassicalImage.orthogonal_equiv (h : ClassicalImage r B) (hr : Even r) :
    ∃ (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
      (φ : automorphisms B.Extension ≃* Matrix.orthogonalGroup (Fin n) ℂ),
      ∀ σ x, e (B.closed.linearAction σ x) = (φ σ).val.mulVec (e x) := by
  obtain ⟨F,hF,hG⟩ := h
  let A := (1 : Matrix (Fin n) (Fin n) ℂ)
  have hn : A.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp [A])
  have hs : A.toBilin'.IsSymm := by
    have hh : A.toBilin'.flip = A.toBilin' := by rw [flip_matrix]; simp [A]
    exact ⟨fun x y => DFunLike.congr_fun (DFunLike.congr_fun hh y) x⟩
  obtain ⟨e,he⟩ := symmetric hn hF.perfect hs (hF.symmetric hr)
  refine ⟨e,matrix_equiv hG A e he (G:=Matrix.orthogonalGroup (Fin n) ℂ)
    Subtype.val Subtype.val_injective rfl (fun _ _ => rfl) ?_⟩
  intro M
  rw [show A = 1 from rfl,Matrix.mul_one,← Matrix.mem_orthogonalGroup_iff']
  exact ⟨by rintro ⟨g,rfl⟩; exact g.prop,fun hg => ⟨⟨M,hg⟩,rfl⟩⟩

/-- A perfect alternating pairing forces even solution dimension. -/
theorem ClassicalImage.even_dimension (h : ClassicalImage r B) (hr : Odd r) : Even n := by
  obtain ⟨F,hF,_⟩ := h
  let A := F.toMatrix'
  have hdet : A.det ≠ 0 := Matrix.nondegenerate_iff_det_ne_zero.mp hF.perfect.toMatrix'
  have ha : Aᵀ = -A := by
    ext i j
    exact ((hF.alternating hr).neg_eq (Pi.single i 1) (Pi.single j 1)).symm
  rcases Nat.even_or_odd n with he | ho
  · exact he
  have hh := congrArg Matrix.det ha
  rw [Matrix.det_transpose,Matrix.det_neg,Fintype.card_fin,ho.neg_one_pow,neg_one_mul] at hh
  exact (neg_ne_self.mpr hdet hh.symm).elim

/-- The full standard symplectic matrix group on the defining solution
space. The two copies of the index type each have dimension n/2. -/
theorem ClassicalImage.symplectic_equiv (h : ClassicalImage r B) (hr : Odd r) :
    ∃ (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin (n/2) ⊕ Fin (n/2) → ℂ))
      (φ : automorphisms B.Extension ≃* Matrix.symplecticGroup (Fin (n/2)) ℂ),
      ∀ σ x, e (B.closed.linearAction σ x) = (φ σ).val.mulVec (e x) := by
  have hd := h.even_dimension hr
  obtain ⟨F,hF,hG⟩ := h
  let A := Matrix.J (Fin (n/2)) ℂ
  have hn : A.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_J _ _))
  have hs : A.toBilin'.IsAlt := by
    have hh : A.toBilin'.flip = -A.toBilin' := by rw [flip_matrix,Matrix.J_transpose,map_neg]
    intro x
    have h0 : A.toBilin' x x = -A.toBilin' x x := DFunLike.congr_fun (DFunLike.congr_fun hh x) x
    linear_combination h0/2
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin (n/2) ⊕ Fin (n/2) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      obtain ⟨a,ha⟩ := hd
      omega)
  obtain ⟨g,hg⟩ := ClassicalForms.alternating hn (hF.perfect.congr f) hs (fun x => hF.alternating hr (f.symm x))
  refine ⟨f.trans g,matrix_equiv hG A (f.trans g) ?_ (G:=Matrix.symplecticGroup (Fin (n/2)) ℂ)
    Subtype.val Subtype.val_injective rfl (fun _ _ => rfl) ?_⟩
  · intro x y
    simp only [LinearEquiv.trans_apply,hg,LinearMap.BilinForm.congr_apply,f.symm_apply_apply]
  intro M
  rw [← SymplecticGroup.mem_iff']
  exact ⟨by rintro ⟨g',rfl⟩; exact g'.prop,fun hm => ⟨⟨M,hm⟩,rfl⟩⟩

end
end BinomialPowerSums.SeedGalois
