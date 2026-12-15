import BinomialPowerSums.SeedBlocksHeight

/-!
# A half-turn cannot permute distinct simple summands

Take a summand W with projector P commuting with the squared turn.
If m is its largest occupied chain index, the m-th variation on W
only has bottom coordinates. Projection kills the bottom coordinates
of all chains of height larger than m+1. At most one chain has height
exactly m+1, so P cannot annihilate the image of W by the half-turn.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n r : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ} {W U : Submodule ℂ (Fin n → ℂ)}

private theorem projection_commutes (hc : IsCompl W U) (D : End ℂ (Fin n → ℂ))
    (hw : ∀ x ∈ W, D x ∈ W) (hu : ∀ x ∈ U, D x ∈ U) (m : ℕ) (x : Fin n → ℂ) :
    W.projection U hc ((D^m) x) = (D^m) (W.projection U hc x) := by
  have hs (T : Submodule ℂ (Fin n → ℂ)) (ht : ∀ x ∈ T, D x ∈ T)
      (y : Fin n → ℂ) (hy : y ∈ T) : (D^m) y ∈ T := by
    rw [End.pow_apply]
    exact Set.MapsTo.iterate (s := (T : Set _)) (fun z hz => ht z hz) m hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show x ∈ W ⊔ U by rw [hc.sup_eq_top]; trivial)
  rw [map_add,map_add,map_add,Submodule.projection_apply_of_mem_left hc ha,
    Submodule.projection_apply_of_mem_left hc (hs W hw _ ha),
    Submodule.projection_apply_of_mem_right hc hb,
    Submodule.projection_apply_of_mem_right hc (hs U hu _ hb),add_zero,add_zero]

theorem MatrixBlocks.turn_meets (hA : MatrixBlocks A h χ) (hχ : ∀ j, χ j ^ 2 = 1)
    (hinj : ∀ i j, 0 < h i → h i = h j → i = j)
    (hc : IsCompl W U) (hn : W ≠ ⊥)
    (hw : ∀ x ∈ W, squareDelta A x ∈ W) (hu : ∀ x ∈ U, squareDelta A x ∈ U) :
    ¬ ∀ x ∈ W, A.mulVec x ∈ U := by
  classical
  intro ht
  obtain ⟨w,hw',hzero,hz⟩ := hA.square_basis hχ
  let D := squareDelta A
  let P := W.projection U hc
  let s := univ.filter (fun i => ∃ x ∈ W, w.repr x i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hh
    apply hn
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot,← w.sum_repr x]
    apply sum_eq_zero
    intro i hi
    have hv : w.repr x i = 0 :=
      by_contra fun he => hh ⟨i,mem_filter.mpr ⟨hi,x,hx,he⟩⟩
    rw [hv,zero_smul]
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun i => i.2.val) hs
  obtain ⟨x,hx,hxa⟩ := (mem_filter.mp ha).2
  let m := a.2.val
  have hbound (y : Fin n → ℂ) (hy : y ∈ W) (i : Index h) (hi : w.repr y i ≠ 0) :
      i.2.val ≤ m := hm i (mem_filter.mpr ⟨mem_univ _,y,hy,hi⟩)
  have hkill (y : Fin n → ℂ) (hy : y ∈ W) : (D^(m+1)) y = 0 := by
    rw [← w.sum_repr y,map_sum]
    refine sum_eq_zero (fun i _ => ?_)
    by_cases hi : w.repr y i = 0
    · rw [hi,zero_smul,map_zero]
    rw [map_smul,show (D^(m+1)) (w i) = 0 from hz _ _ (Nat.lt_succ_of_le (hbound y hy i hi)),
      smul_zero]
  have hne : (D^m) x ≠ 0 := by
    intro he
    let j : Index h := ⟨a.1,⟨0,Nat.zero_lt_of_lt a.2.isLt⟩⟩
    have hp := congrArg (w.coord j) he
    rw [← w.sum_repr x,map_sum,map_sum,sum_eq_single a] at hp
    · obtain ⟨c,hc',he'⟩ := hw' a
      rw [map_smul,map_smul,show (D^m) (w a) = c • w j from he',map_smul,
        Basis.coord_apply,Basis.repr_self_apply,if_pos rfl,map_zero,smul_eq_mul,
        smul_eq_mul,mul_one] at hp
      exact mul_ne_zero hxa hc' hp
    · intro i _ hia
      by_cases hi : w.repr x i = 0
      · rw [hi,zero_smul,map_zero,map_zero]
      rcases (hbound x hx i hi).eq_or_lt with he'|hl
      · obtain ⟨c,_,hc'⟩ := hw' i
        rw [map_smul,map_smul,← he',show (D^i.2.val) (w i) = _ from hc',map_smul,
          Basis.coord_apply,Basis.repr_self_apply,if_neg,smul_zero,smul_zero]
        intro hij
        have hij' := congrArg (fun b : Index h => b.1) hij
        apply hia
        have H : i.2.val = a.2.val := he'
        obtain ⟨ai,ak⟩ := a
        obtain ⟨ii,ik⟩ := i
        change ii = ai at hij'
        subst ii
        exact Sigma.ext rfl (heq_of_eq (Fin.ext H))
      rw [map_smul,show (D^m) (w i) = 0 from hz _ _ hl,smul_zero,map_zero]
    · simp
  have hbot (i : Fin r) (hi : m+1 < h i) :
      P (w ⟨i,⟨0,by omega⟩⟩) = 0 := by
    obtain ⟨c,hc',he⟩ := hw' ⟨i,⟨m+1,hi⟩⟩
    have h0 := projection_commutes hc D hw hu (m+1) (w ⟨i,⟨m+1,hi⟩⟩)
    rw [hkill _ (Submodule.projection_apply_mem hc _),
      show (D^(m+1)) (w ⟨i,⟨m+1,hi⟩⟩) = _ from he,map_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hc'
  have hex : ∃ c : ℂ, c ≠ 0 ∧ ∀ i, h i = m+1 → χ i = c := by
    by_cases H : ∃ i, h i = m+1
    · obtain ⟨i,hi⟩ := H
      exact ⟨χ i,fun he => by have hh := hχ i; simp [he] at hh,
        fun j hj => congrArg χ (hinj j i (by omega) (hj.trans hi.symm))⟩
    exact ⟨1,one_ne_zero,fun i hi => (H ⟨i,hi⟩).elim⟩
  obtain ⟨c,hc',huni⟩ := hex
  have hp : P (A.mulVec ((D^m) x)) = c • P ((D^m) x) := by
    rw [← w.sum_repr x,map_sum,Matrix.mulVec_sum,map_sum,map_sum,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : w.repr x i = 0
    · simp [hi]
    rcases (hbound x hx i hi).eq_or_lt with he|hl
    · obtain ⟨d,_,hd⟩ := hw' i
      rw [map_smul,← he,show (D^i.2.val) (w i) = _ from hd]
      simp only [Matrix.mulVec_smul,hzero,map_smul]
      have hle : m+1 ≤ h i.1 := he ▸ i.2.isLt
      rcases hle.eq_or_lt with he'|hl'
      · rw [huni _ he'.symm,smul_comm c,smul_comm c d]
      rw [hbot i.1 hl']
      simp
    simp only [map_smul,show (D^m) (w i) = 0 from hz _ _ hl,smul_zero,Matrix.mulVec_zero,map_zero]
  have hmem : (D^m) x ∈ W := by
    rw [End.pow_apply]
    exact Set.MapsTo.iterate (s := (W : Set _)) (fun z hz => hw z hz) m hx
  rw [show P (A.mulVec _) = 0 from Submodule.projection_apply_of_mem_right hc (ht _ hmem),
    show P ((D^m) x) = _ from Submodule.projection_apply_of_mem_left hc hmem] at hp
  exact smul_ne_zero hc' hne hp.symm

end
end BinomialPowerSums.SeedGalois
