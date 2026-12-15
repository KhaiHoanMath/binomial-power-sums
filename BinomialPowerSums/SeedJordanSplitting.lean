import BinomialPowerSums.SeedJordanRepresentation
import Mathlib.LinearAlgebra.Trace

/-!
# Dimensions of direct summands of a unipotent action

For pairwise distinct nonempty block lengths, every commuting idempotent
has constant diagonal on each Jordan block, taking the value zero or one.
Its trace is consequently a subset sum of the block lengths.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan
noncomputable section
set_option maxHeartbeats 700000

variable {n r : ℕ} {h : Fin r → ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

theorem MatrixBlocks.summand (hA : MatrixBlocks A h (fun _ => 1))
    (hd : ∀ i j, 0 < h i → h i = h j → i = j)
    {W T : Submodule ℂ (Fin n → ℂ)} (hc : IsCompl W T)
    (hw : ∀ x ∈ W, A.mulVec x ∈ W) (ht : ∀ x ∈ T, A.mulVec x ∈ T) :
    ∃ s : Finset (Fin r), finrank ℂ W = ∑ j ∈ s, h j := by
  classical
  obtain ⟨w,hstep⟩ := hA
  let P := W.projection T hc
  let N : End ℂ (Fin n → ℂ) := A.mulVecLin - 1
  have hP : LinearMap.IsProj W P := ⟨Submodule.projection_apply_mem hc,
    fun x hx => Submodule.projection_apply_of_mem_left hc hx⟩
  have hcomm (x : Fin n → ℂ) : P (N x) = N (P x) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show x ∈ W ⊔ T by rw [hc.sup_eq_top]; trivial)
    have hwa : N a ∈ W := W.sub_mem (hw _ ha) ha
    have htb : N b ∈ T := T.sub_mem (ht _ hb) hb
    rw [map_add,map_add,map_add,hP.map_id _ hwa,hP.map_id _ ha,
      show P (N b) = 0 from Submodule.projection_apply_of_mem_right hc htb,
      show P b = 0 from Submodule.projection_apply_of_mem_right hc hb,add_zero,add_zero]
  have h0 (i : Fin r) (hi : 0 < h i) : N (w ⟨i,⟨0,hi⟩⟩) = 0 := by
    change A.mulVec _ - _ = 0
    simp [hstep]
  have hs (i : Fin r) (k : ℕ) (hk : k+1 < h i) :
      N (w ⟨i,⟨k+1,hk⟩⟩) = w ⟨i,⟨k,by omega⟩⟩ := by
    change A.mulVec _ - _ = _
    simp [hstep]
  have hcN (j : Fin r) (k : ℕ) (hk : k < h j) (x : Fin n → ℂ) :
      w.coord ⟨j,⟨k,hk⟩⟩ (N x) =
        if hk' : k+1 < h j then w.coord ⟨j,⟨k+1,hk'⟩⟩ x else 0 := by
    split
    · next hk' =>
      suffices he : (w.coord ⟨j,⟨k,hk⟩⟩).comp N = w.coord ⟨j,⟨k+1,hk'⟩⟩ from
        LinearMap.congr_fun he x
      apply w.ext
      rintro ⟨i,(_|m),hi⟩
      · rw [LinearMap.comp_apply,h0,map_zero,Basis.coord_apply,Basis.repr_self_apply,if_neg]
        intro he
        have hh := congrArg (fun i : Index h => i.2.val) he
        exact Nat.succ_ne_zero k hh.symm
      · rw [LinearMap.comp_apply,hs]
        rw [Basis.coord_apply,Basis.repr_self_apply,Basis.coord_apply,Basis.repr_self_apply]
        by_cases hij : i = j
        · subst i
          by_cases hm : m = k
          · subst m
            rw [if_pos rfl,if_pos rfl]
          rw [if_neg,if_neg]
          · intro he
            exact hm (Nat.succ.inj (congrArg (fun a : Index h => a.2.val) he))
          · intro he
            exact hm (congrArg (fun a : Index h => a.2.val) he)
        · rw [if_neg,if_neg] <;> exact fun he => hij (congrArg Sigma.fst he)
    · next hk' =>
      suffices he : (w.coord ⟨j,⟨k,hk⟩⟩).comp N = 0 from LinearMap.congr_fun he x
      apply w.ext
      rintro ⟨i,(_|m),hi⟩
      · simp [LinearMap.comp_apply,h0]
      · rw [LinearMap.comp_apply,hs]
        rw [Basis.coord_apply,Basis.repr_self_apply,LinearMap.zero_apply,if_neg]
        intro he
        have he₁ : i = j := congrArg Sigma.fst he
        have he₂ : m = k := congrArg (fun a : Index h => a.2.val) he
        subst i
        omega
  have hdiag (i j : Fin r) (m : ℕ) (hi : m < h i) (hj : m < h j) :
      w.coord ⟨j,⟨m,hj⟩⟩ (P (w ⟨i,⟨m,hi⟩⟩)) =
        w.coord ⟨j,⟨0,by omega⟩⟩ (P (w ⟨i,⟨0,by omega⟩⟩)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have he := hcN j m (by omega) (P (w ⟨i,⟨m+1,hi⟩⟩))
      rw [← hcomm,hs,dif_pos hj] at he
      exact he.symm.trans (ih _ _)
  have hshort (i j : Fin r) (hi : 0 < h i) (hj : 0 < h j) (hlt : h j < h i) :
      w.coord ⟨j,⟨0,hj⟩⟩ (P (w ⟨i,⟨0,hi⟩⟩)) = 0 := by
    have he := hcN j (h j-1) (by omega) (P (w ⟨i,⟨h j-1+1,by omega⟩⟩))
    rw [← hcomm,hs,dif_neg (by omega : ¬ h j - 1 + 1 < h j),hdiag] at he
    exact he
  let a (j : Fin r) : ℂ := if hj : 0 < h j then
    w.coord ⟨j,⟨0,hj⟩⟩ (P (w ⟨j,⟨0,hj⟩⟩)) else 0
  have hzero (j : Fin r) (hj : 0 < h j) (hne : a j ≠ 1) : a j = 0 := by
    let k : Index h := ⟨j,⟨0,hj⟩⟩
    have he : a j * a j = a j := by
      have hp := congrArg (w.coord k) (hP.map_id _ (hP.map_mem (w k)))
      conv_lhs at hp => rw [← w.sum_repr (P (w k))]
      rw [map_sum,map_sum,Finset.sum_eq_single k] at hp
      · simpa [a,k,hj,Basis.coord_apply] using hp
      · rintro ⟨i,(_|m),hi⟩ _ hne'
        · have hneij : i ≠ j := by intro he; subst i; exact hne' rfl
          rcases lt_or_gt_of_ne (mt (hd i j hi) hneij) with hl|hl
          · have h := hshort j i hj hi hl
            change w.repr (P (w k)) ⟨i,⟨0,hi⟩⟩ = 0 at h
            rw [h,zero_smul,map_zero,map_zero]
          · rw [map_smul,map_smul]
            exact smul_eq_zero.mpr (Or.inr (hshort i j hi hj hl))
        · have he := hcN i m (by omega) (P (w k))
          rw [← hcomm,show N (w k) = 0 from h0 j hj,map_zero,map_zero,dif_pos hi] at he
          change 0 = w.repr (P (w k)) ⟨i,⟨m+1,hi⟩⟩ at he
          rw [← he,zero_smul,map_zero,map_zero]
      · simp
    exact (mul_eq_zero.mp (show a j * (a j-1) = 0 by rw [mul_sub,mul_one,he,sub_self])).resolve_right
      (sub_ne_zero.mpr hne)
  refine ⟨Finset.univ.filter (fun j => a j = 1),?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [← hP.trace,LinearMap.trace_eq_matrix_trace ℂ w, Matrix.trace, Fintype.sum_sigma,
    Finset.sum_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hi (t : Fin (h j)) : Matrix.diag (LinearMap.toMatrix w w P) ⟨j,t⟩ = a j := by
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    dsimp only [a]
    rw [dif_pos (Nat.zero_lt_of_lt t.isLt)]
    exact hdiag j j t.val t.isLt t.isLt
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hj : 0 < h j
  · split
    · next he => rw [he,mul_one]
    · next he => rw [hzero j hj he,mul_zero,Nat.cast_zero]
  · simp [Nat.eq_zero_of_not_pos hj]

end
end BinomialPowerSums.SeedGalois
