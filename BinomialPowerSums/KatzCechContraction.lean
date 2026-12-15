import BinomialPowerSums.KatzCechAugment
import Mathlib.Tactic.Abel

/-!
# Local contracting homotopy for Čech totalization

On any open inside one member of the cover, the operation of inserting
that vertex contracts the horizontal differential. The signed vertical
differential anticommutes with insertion, so the same formula contracts
the total complex to the augmented column.
-/

namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite Finset
open KatzTwist (sign)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {σ : Type} [LinearOrder σ]
variable (U : σ → Opens X) (A : Cx X) (n : ℤ) (V : Opens X) (j : σ)

def vertex : Row U A n V →ₗ[ℚ] Sec A n V := entry U A n V {j} n V

def contract (x : Row U A (n+1) V) : Row U A n V := fun s =>
  cone j (fun t => entry U A (n+1) V t (n-deg s) (V ⊓ meet U s) x) s.val

theorem contract_add (x y : Row U A (n+1) V) :
    contract U A n V j (x+y) = contract U A n V j x + contract U A n V j y := by
  funext s
  simp only [contract,cone,Pi.add_apply,map_add]
  split_ifs <;> simp [smul_add]

theorem contract_zero : contract U A n V j 0 = 0 := by
  funext s
  simp [contract,cone]

variable (hj : V ≤ U j)
include hj

theorem le_insert {s : Finset σ} {W : Opens X} (h : W ≤ V ⊓ region U s) :
    W ≤ V ⊓ region U (insert j s) := by
  refine le_inf (h.trans inf_le_left) (le_iInf₂ fun i hi => ?_)
  rcases mem_insert.mp hi with rfl|hi
  · exact (h.trans inf_le_left).trans hj
  · exact (h.trans inf_le_right).trans (iInf₂_le i hi)

omit [LinearOrder σ] in
theorem le_vertex : V ≤ V ⊓ region U {j} := by
  rw [region]
  simp [hj]

omit [LinearOrder σ] in
theorem vertex_aug (x : Sec A n V) : vertex U A n V j (augRows U A n V x) = x := by
  rw [vertex,entry_aug U A n V {j} n V (le_vertex U V j hj) (by simp),read_eq]
  exact ConcreteCategory.congr_hom ((A.X n).obj.map_id _) x

theorem vertex_d (x : Row U A n V) :
    vertex U A (n+1) V j (d U A n V x) =
      (A.d n (n+1)).hom.app (op V) (vertex U A n V j x) := by
  rw [vertex,vertex,d,LinearMap.add_apply,map_add,
    entry_horizontal U A n V {j} (n+1) V (le_vertex U V j hj) (by simp),
    entry_vertical U A n V {j} n (n+1) V (le_vertex U V j hj) (by simp) (by simp)]
  simp [entry_empty]

theorem entry_contract (s : Finset σ) (hs : s.Nonempty) (k : ℤ) (W : Opens X)
    (h : W ≤ V ⊓ region U s) (hk : n+1-s.card = k) (x : Row U A (n+1) V) :
    entry U A n V s k W (contract U A n V j x) =
      cone j (fun t => entry U A (n+1) V t k W x) s := by
  have he := (degree_eq n ⟨s,hs⟩).trans hk
  clear hk
  subst k
  rw [entry_eq U A n V ⟨s,hs⟩ _ h]
  unfold contract cone
  dsimp only
  by_cases hj' : j ∈ s
  · rw [if_pos hj',if_pos hj',map_zero]
  · rw [if_neg hj',if_neg hj',map_zsmul]
    exact congrArg (sign (insert j s) j • ·)
      (entry_restrict U A (n+1) V _ _ (le_insert U V j hj le_rfl) h x)

private theorem cone_vertex (W : Opens X) (h : W ≤ V) {k : ℤ} (hk : k = n)
    (x : Row U A n V) :
    read A n V k W h (vertex U A n V j x) =
      cone j (fun t => entry U A n V t k W x) ∅ := by
  subst k
  rw [read_eq,vertex,entry_restrict U A n V _ _ (le_vertex U V j hj),cone,
    if_neg (notMem_empty j),insert_empty_eq]
  rw [sign,filter_singleton,if_neg (lt_irrefl _),card_empty,pow_zero,one_smul]

private theorem horizontal_primitive (x : Row U A (n+1) V) (s : Cell σ) :
    horizontal U A n V (contract U A n V j x) s +
        augRows U A (n+1) V (vertex U A (n+1) V j x) s =
      delta (cone j (fun t => entry U A (n+1) V t (n+1-deg s) (V ⊓ meet U s) x)) s.val := by
  rw [horizontal_apply,delta]
  by_cases hd : deg s = 0
  · have hp : s.val.card = 1 := by
      have := card_pos.mpr s.prop
      unfold deg at hd
      omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hp
    rw [hi,sum_singleton,sum_singleton,erase_singleton,entry_empty,smul_zero,
      zero_add,sign,filter_singleton,if_neg (lt_irrefl _),card_empty,pow_zero,one_smul,augRows_apply]
    exact cone_vertex U A (n+1) V j hj _ _ (by omega) x
  · rw [augRows_zero U A _ V _ _ hd,add_zero]
    apply sum_congr rfl
    intro i hi
    have := card_erase_add_one hi
    have he : (s.val.erase i).Nonempty := by
      apply card_pos.mp
      unfold deg at hd
      omega
    rw [entry_contract U A n V j hj _ he (n+1-deg s) (V ⊓ meet U s)
      (inf_le_inf_left V (region_anti U (erase_subset i s.val))) (by unfold deg; omega)]

private theorem primitive_horizontal (x : Row U A (n+1) V) (s : Cell σ) :
    contract U A (n+1) V j (horizontal U A (n+1) V x) s =
      cone j (delta (fun t => entry U A (n+1) V t (n+1-deg s) (V ⊓ meet U s) x)) s.val := by
  unfold contract cone
  by_cases h : j ∈ s.val
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    dsimp only
    rw [entry_horizontal U A (n+1) V _ (n+1-deg s) (V ⊓ meet U s)
      (le_insert U V j hj le_rfl) (by
        have := card_pos.mpr s.prop
        rw [card_insert_of_notMem h]
        unfold deg
        omega)]
    rfl

theorem horizontal_contract (x : Row U A (n+1) V) :
    horizontal U A n V (contract U A n V j x) +
      augRows U A (n+1) V (vertex U A (n+1) V j x) +
      contract U A (n+1) V j (horizontal U A (n+1) V x) = x := by
  funext s
  rw [Pi.add_apply,Pi.add_apply,horizontal_primitive U A n V j hj,
    primitive_horizontal U A n V j hj,delta_cone,entry_self]

theorem vertical_contract (x : Row U A (n+1) V) :
    vertical U A n V (contract U A n V j x) +
      contract U A (n+1) V j (vertical U A (n+1) V x) = 0 := by
  funext s
  rw [Pi.add_apply,vertical_apply,Pi.zero_apply]
  unfold contract cone
  by_cases h : j ∈ s.val
  · rw [if_pos h,if_pos h,map_zero,smul_zero,add_zero]
  · rw [if_neg h,if_neg h,map_zsmul]
    have hc := card_pos.mpr s.prop
    dsimp only
    rw [entry_vertical U A (n+1) V (insert j s.val) (n-deg s) (n+1-deg s)
      (V ⊓ meet U s) (le_insert U V j hj le_rfl)
      (by rw [card_insert_of_notMem h]; unfold deg; omega)
      (by rw [card_insert_of_notMem h]; unfold deg; omega)]
    have hd : (insert j s.val).card - 1 = deg s + 1 := by
      rw [card_insert_of_notMem h]
      unfold deg
      omega
    rw [hd,pow_succ,mul_neg_one,neg_smul,smul_neg,smul_comm,add_neg_cancel]

/-- The identity minus the vertex retraction is null-homotopic. -/
theorem d_contract (x : Row U A (n+1) V) :
    d U A n V (contract U A n V j x) +
      augRows U A (n+1) V (vertex U A (n+1) V j x) +
      contract U A (n+1) V j (d U A (n+1) V x) = x := by
  rw [d,d,LinearMap.add_apply,LinearMap.add_apply,contract_add]
  have hh := horizontal_contract U A n V j hj x
  have hv := vertical_contract U A n V j hj x
  calc
    _ = x + 0 := by
      exact Eq.trans (by abel) (congrArg₂ (· + ·) hh hv)
    _ = _ := add_zero _

end
end BinomialPowerSums.KatzCech
