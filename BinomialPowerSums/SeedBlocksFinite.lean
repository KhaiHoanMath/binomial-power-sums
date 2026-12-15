import BinomialPowerSums.SeedBlocksTurn
import BinomialPowerSums.SeedGaloisOrigin

/-!
# A scalar obstruction to irreducible unipotent action

Restrict to the stabilizer of a simple summand and apply fixed-field
descent. A proper summand produces a nonrational element in the generated
field whose orbit is bounded by the number of summands. Every variation
of rank smaller than a summand fixes the element. A turn with distinct
nonempty chain lengths also fixes it.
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
set_option maxHeartbeats 750000

variable {n r m : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  {B : Frame n E} {W : Submodule ℂ (Fin n → ℂ)}

theorem GaloisProperties.atom_turn (hb : GaloisProperties B h χ)
    (hp : TopPower B.image m) (hW : Atom B.image W)
    {τ : automorphisms B.Extension} (ht : MatrixBlocks (B.closed.actionMatrix τ) h χ)
    (hχ : ∀ j, χ j ^ 2 = 1)
    (hinj : ∀ i j, 0 < h i → h i = h j → i = j)
    (hn : IsNilpotent (squareDelta (B.closed.actionMatrix τ))) :
    W.map (B.closed.linearAction τ).toLinearMap = W := by
  by_contra hne
  obtain ⟨U,hU,hc,hT⟩ := hp.complement hb.group_irreducible hW
  let g := B.closed.linearAction (τ^2)
  have he : (g.toLinearMap - 1 : End ℂ (Fin n → ℂ)) =
      squareDelta (B.closed.actionMatrix τ) := by
    rw [squareDelta,map_sub,map_one]
    congr 1
    change Matrix.toLinAlgEquiv' (B.closed.actionMatrix (τ^2)) = _
    rw [pow_two,B.closed.actionMatrix_mul,pow_two]
  have hg : Unipotent g := by unfold Unipotent; rwa [he]
  refine ht.turn_meets hχ hinj hc hW.nz ?_ ?_ ?_
  · intro x hx
    rw [← he]
    exact W.sub_mem (hW.stable g ⟨τ^2,rfl⟩ hg x hx) hx
  · intro x hx
    rw [← he]
    exact U.sub_mem (hU g ⟨τ^2,rfl⟩ hg x hx) hx
  · exact fun x hx => hT _ (hW.map ⟨τ,rfl⟩) hne (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

omit [DifferentialAlgebra K E] in
private def Frame.stabilizer (A : Frame n E) (W : Submodule ℂ (Fin n → ℂ)) :
    Subgroup (automorphisms E) where
  carrier := {σ | W.map (A.linearAction σ).toLinearMap = W}
  one_mem' := by
    change W.map (A.linearAction 1).toLinearMap = W
    rw [map_one]; exact Submodule.map_id _
  mul_mem' := by
    intro σ τ hσ hτ
    change W.map (A.linearAction (σ*τ)).toLinearMap = W
    rw [map_mul]
    change W.map ((A.linearAction σ).toLinearMap.comp (A.linearAction τ).toLinearMap) = W
    rw [Submodule.map_comp,hτ]; exact hσ
  inv_mem' := by
    intro σ hσ
    change W.map (A.linearAction σ⁻¹).toLinearMap = W
    conv_lhs => rhs; rw [← show W.map (A.linearAction σ).toLinearMap = W from hσ]
    rw [← Submodule.map_comp]
    change W.map (A.linearAction σ⁻¹ * A.linearAction σ).toLinearMap = W
    rw [← map_mul,inv_mul_cancel,map_one]; exact Submodule.map_id _

omit [DifferentialAlgebra K E] in
private theorem Frame.scalar (A : Frame n E) (hs : A.D.Simple) (hw : W ≠ ⊥) (ht : W ≠ ⊤) :
    ∃ x : E, (¬ ∃ a : K, algebraMap K E a = x) ∧
      ∀ σ : automorphisms E, W.map (A.linearAction σ).toLinearMap = W → σ.val x = x := by
  let H := A.stabilizer W
  let D : GaloisIrreducibilityDescent.Data K ℂ E (Fin n) H := {
    connection := A.D
    u := A.u
    horizontal := A.horizontal
    constants := fun c => (A.constants _).mpr ⟨c,rfl⟩
    det_ne_zero := isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det A.matrix).mp A.matrix_isUnit)
    automorphism := fun σ => σ.val.val
    fixes_constants := fun σ => Frame.automorphism_constant σ.val
    actionMatrix := fun σ => A.actionMatrix σ.val
    action := fun σ => A.action_formula σ.val
    action_inverse := fun σ => A.actionMatrix_mul_inverse σ.val }
  by_contra hn
  have hfixed (x : E) (hx : ∀ σ : H, D.automorphism σ x = x) :
      ∃ a : K, algebraMap K E a = x := by
    by_contra hne
    exact hn ⟨x,hne,fun σ hσ => hx ⟨σ,hσ⟩⟩
  have hS (σ : H) (x) (hx : x ∈ W) : (D.actionMatrix σ).mulVec x ∈ W := by
    have hm : W.map (A.linearAction σ.val).toLinearMap = W := σ.prop
    exact hm.le (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  exact ht ((D.irreducible_of_fixed_field hs.2 hfixed W hS).resolve_left hw)

omit [DifferentialAlgebra K E] in
private theorem Frame.same (A : Frame n E) (x : E)
    (hx : ∀ σ : automorphisms E, W.map (A.linearAction σ).toLinearMap = W → σ.val x = x)
    (σ τ : automorphisms E)
    (he : W.map (A.linearAction σ).toLinearMap = W.map (A.linearAction τ).toLinearMap) :
    σ.val x = τ.val x := by
  have he' : W.map (A.linearAction (τ⁻¹*σ)).toLinearMap = W := by
    rw [map_mul]
    change W.map ((A.linearAction τ⁻¹).toLinearMap.comp (A.linearAction σ).toLinearMap) = W
    rw [Submodule.map_comp,he,← Submodule.map_comp]
    change W.map (A.linearAction τ⁻¹ * A.linearAction τ).toLinearMap = W
    rw [← map_mul,inv_mul_cancel,map_one]; exact Submodule.map_id _
  have h := hx _ he'
  change τ.val.symm (σ.val x) = x at h
  exact τ.val.symm_apply_eq.mp h

def SmallVariation (A : Frame n E) (m : ℕ) (x : E) : Prop :=
  ∀ σ : automorphisms E,
    finrank ℂ (LinearMap.range ((A.linearAction σ).toLinearMap - 1 : End ℂ (Fin n → ℂ))) ≤ m →
    σ.val x = x

theorem GaloisProperties.finite_obstruction (hb : GaloisProperties B h χ)
    (hs : B.D.Simple) (hp : TopPower B.image m)
    (hχ : ∀ j, χ j ^ 2 = 1)
    (hinj : ∀ i j, 0 < h i → h i = h j → i = j)
    (hz : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ → IsNilpotent (squareDelta A))
    (hred : ¬ UnipotentOrbit.Irreducible B.image) :
    ∃ (x : B.Extension) (s : Finset B.Extension) (d : ℕ),
      (¬ ∃ a : K, algebraMap K B.Extension a = x) ∧
      m < d ∧ d ∣ n ∧ d < n ∧ s.card*d ≤ n ∧
      (∀ y, y ∈ s ↔ ∃ σ : automorphisms B.Extension, σ.val x = y) ∧
      ∀ y ∈ s, SmallVariation B.closed m y ∧
        ∀ τ : automorphisms B.Extension, MatrixBlocks (B.closed.actionMatrix τ) h χ →
          τ.val y = y := by
  classical
  obtain ⟨W,hw,ht⟩ := exists_proper_atom hred
  obtain ⟨x,hx,hstab⟩ := B.closed.scalar hs hw.nz ht
  have hir := hb.group_irreducible
  have hd := hp.dimension hir hw
  let T := (hp.finite hir).toFinset
  have hT (U) : U ∈ T ↔ Atom B.image U := (hp.finite hir).mem_toFinset
  have he := (hp.partition hir hw T hT).2
  rw [finrank_pi,Fintype.card_fin] at he
  have hchoose (U : ↥T) : ∃ σ : automorphisms B.Extension,
      W.map (B.closed.linearAction σ).toLinearMap = U.val := by
    obtain ⟨g,⟨σ,rfl⟩,hσ⟩ := hp.transitive hir hw ((hT _).mp U.prop)
    exact ⟨σ,hσ⟩
  choose f hf using hchoose
  let s := Finset.univ.image (fun U => (f U).val x)
  have hs' (y) : y ∈ s ↔ ∃ σ : automorphisms B.Extension, σ.val x = y := by
    constructor
    · intro hy
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨f U,rfl⟩
    · rintro ⟨σ,rfl⟩
      let U : ↥T := ⟨_,(hT _).mpr (hw.map (show B.closed.linearAction σ ∈ B.image from ⟨σ,rfl⟩))⟩
      exact Finset.mem_image.mpr ⟨U,Finset.mem_univ _,B.closed.same x hstab _ σ (hf U)⟩
  refine ⟨x,s,finrank ℂ W,hx,hd,⟨T.card,he.symm.trans (mul_comm _ _)⟩,?_,?_,hs',?_⟩
  · simpa using Submodule.finrank_lt ht
  · have hl : s.card ≤ T.card := Finset.card_image_le.trans
      (by rw [Finset.card_univ,Fintype.card_coe])
    exact (Nat.mul_le_mul_right _ hl).trans_eq he
  · intro y hy
    obtain ⟨σ,rfl⟩ := (hs' y).mp hy
    let U := W.map (B.closed.linearAction σ).toLinearMap
    have hu : Atom B.image U := hw.map ⟨σ,rfl⟩
    have ht' (τ : automorphisms B.Extension) (he : U.map (B.closed.linearAction τ).toLinearMap = U) :
        τ.val (σ.val x) = σ.val x := by
      refine B.closed.same x hstab (τ*σ) σ ?_
      rw [map_mul]
      exact (Submodule.map_comp _ _ _).trans he
    refine ⟨fun τ hl => ht' τ (hu.small ⟨τ,rfl⟩ ?_),
        fun τ ha => ht' τ (hb.atom_turn hp hu ha hχ hinj (hz _ ha))⟩
    exact hl.trans_lt (hd.trans_eq ((B.closed.linearAction σ).finrank_map_eq W).symm)

end
end BinomialPowerSums.SeedGalois
