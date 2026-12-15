import BinomialPowerSums.SeedClassical
import BinomialPowerSums.CompanionJetsGroup

/-!
# The linear span of the homogeneous action

One rank-one variation and irreducibility suffice to span all matrices.
The proof acts on the full list of columns by left multiplication.
An exact relation between the entries of a primitive system may therefore
be projected onto any chosen row and any chosen column.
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
local notation "A" => B.Extension


theorem GaloisProperties.orbit_span (hg : GaloisProperties B h χ) (x : V) (hx : x ≠ 0) :
    Submodule.span ℂ (Set.range fun σ => B.closed.linearAction σ x) = ⊤ := by
  let S := Set.range fun σ => B.closed.linearAction σ x
  have hs : x ∈ S := ⟨1,by dsimp only; rw [map_one]; rfl⟩
  refine Or.resolve_left (hg.irreducible _ ?_) fun he => ?_
  swap
  · have hm : x ∈ Submodule.span ℂ S := Submodule.subset_span hs
    rw [show Submodule.span ℂ S = ⊥ from he,Submodule.mem_bot] at hm
    exact hx hm
  intro σ
  change ∀ v ∈ Submodule.span ℂ S, B.closed.linearAction σ v ∈ Submodule.span ℂ S
  suffices Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap
      (B.closed.linearAction σ).toLinearMap from fun _ h => this h
  apply Submodule.span_le.mpr
  rintro _ ⟨τ,rfl⟩
  exact Submodule.subset_span (s := S) ⟨σ * τ,by dsimp only; rw [map_mul]; rfl⟩

private theorem one_direction (hv : RankOneVariation B.image) :
    ∃ (σ : automorphisms A) (v : V) (φ : Module.Dual ℂ V), v ≠ 0 ∧ φ ≠ 0 ∧
      ∀ x, B.closed.linearAction σ x - x = φ x • v := by
  obtain ⟨_,⟨σ,rfl⟩,hne,v,hv,hl⟩ := hv
  choose c hc using hl
  let φ : Module.Dual ℂ V :=
    { toFun := c
      map_add' := by
        intro x y
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← hc,add_smul,← hc,← hc,map_add]
        abel
      map_smul' := by
        intro a x
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← hc, RingHom.id_apply,smul_eq_mul,← smul_smul,← hc,map_smul,smul_sub] }
  refine ⟨σ,v,φ,hv,?_,hc⟩
  intro hφ
  apply hne
  apply LinearEquiv.ext
  intro x
  apply sub_eq_zero.mp
  exact (hc x).trans (by change φ x • v = 0; rw [hφ,LinearMap.zero_apply,zero_smul])

theorem GaloisProperties.action_span (hg : GaloisProperties B h χ)
    (hv : RankOneVariation B.image) :
    Submodule.span ℂ (Set.range B.closed.actionMatrix) = ⊤ := by
  let N := Submodule.span ℂ (Set.range B.closed.actionMatrix)
  let T : (Fin n → V) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x i j => x j i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let P : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → V) :=
    { toFun := fun x j i => x i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hact (x : Matrix (Fin n) (Fin n) ℂ) (hx : x ∈ N) (σ : automorphisms A) :
      B.closed.actionMatrix σ * x ∈ N := by
    let l : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.mulLeft ℂ (B.closed.actionMatrix σ)
    suffices N ≤ N.comap l from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨τ,rfl⟩
    exact Submodule.subset_span (s := Set.range B.closed.actionMatrix)
      ⟨σ*τ,B.closed.actionMatrix_mul _ _⟩
  apply top_unique
  intro y _
  refine CompanionJets.full_translation_block N T P
    (fun σ => (B.closed.linearAction σ).toLinearMap) (fun _ => rfl)
    hg.orbit_span (fun x hx g => N.sub_mem (hact x hx g) hx) (one_direction hv) ?_ (P y)
  intro c hc
  have he := hc _ (Submodule.subset_span (Set.mem_range_self (f := B.closed.actionMatrix) 1))
  rw [Frame.actionMatrix_one] at he
  funext i
  have ht := congrFun he i
  change (∑ j, c j • (fun k => (1 : Matrix (Fin n) (Fin n) ℂ) k j)) i = (0 : ℂ) at ht
  simpa [Finset.sum_apply,Matrix.one_apply] using ht

end
end BinomialPowerSums.SeedGalois
