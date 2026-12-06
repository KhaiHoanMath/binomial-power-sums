import BinomialPowerSums.CrossingResidueOrientation
import BinomialPowerSums.CrossingResidueShuffle

/-! # Compatibility of the residue shuffle with one deleted tangential slot -/
namespace BinomialPowerSums.CrossingResidue
open Equiv
open scoped Classical
variable {w q : ℕ}

private theorem left_increasing (T : Finset (Fin (w+q))) (hT : T.card=w) :
    StrictMono (fun i : Fin w => normalFirst T hT (Fin.castAdd q i)) := by
  intro i j hij
  simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
  exact (Fintype.orderIsoFinOfCardEq {v : Fin (w+q) // v∈T} ((Fintype.card_coe T).trans hT)).strictMono hij

private theorem right_increasing (T : Finset (Fin (w+q))) (hT : T.card=w) :
    StrictMono (fun i : Fin q => normalFirst T hT (Fin.natAdd w i)) := by
  intro i j hij
  simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
  have hc : Fintype.card {v : Fin (w+q) // v∉T}=q := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,hT]; omega
  exact (Fintype.orderIsoFinOfCardEq {v : Fin (w+q) // v∉T} hc).strictMono hij

private theorem delete_left (ℓ : Fin (q+1)) (i : Fin w) :
    (Fin.natAdd w ℓ).succAbove (Fin.castAdd q i) = Fin.castAdd (q+1) i := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change i.val < w+ℓ.val
    omega

private theorem delete_right (ℓ : Fin (q+1)) (i : Fin q) :
    (Fin.natAdd w ℓ).succAbove (Fin.natAdd w i) = Fin.natAdd w (ℓ.succAbove i) := by
  apply Fin.ext
  by_cases h : i.castSucc < ℓ
  · have h' : (Fin.natAdd w i).castSucc < Fin.natAdd w ℓ := by
      change w+i.val < w+ℓ.val
      exact Nat.add_lt_add_left h w
    rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.succAbove_of_castSucc_lt _ _ h']
    rfl
  · have h' : Fin.natAdd w ℓ ≤ (Fin.natAdd w i).castSucc := by
      change w+ℓ.val ≤ w+i.val
      exact Nat.add_le_add_left (le_of_not_gt h) w
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ h']
    rfl

/-- Deleting one unmarked slot before or after the normal-first
permutation produces the same ordered subtuple. -/
theorem normalFirst_delete (T : Finset (Fin (w+(q+1)))) (U : Finset (Fin (w+q)))
    (hT : T.card=w) (hU : U.card=w) (k : Fin (w+(q+1))) (ℓ : Fin (q+1))
    (hk : normalFirst T hT (Fin.natAdd w ℓ)=k)
    (hu : ∀ j,j∈U ↔ k.succAbove j∈T) (j : Fin (w+q)) :
    normalFirst T hT ((Fin.natAdd w ℓ).succAbove j) = k.succAbove (normalFirst U hU j) := by
  obtain ⟨i,hi⟩ | ⟨i,hi⟩ := Fin.addCases (motive:=fun j : Fin (w+q) =>
    (∃i:Fin w,Fin.castAdd q i=j) ∨ (∃i:Fin q,Fin.natAdd w i=j)) (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) j
  · subst j
    rw [delete_left]
    have h₁ := Finset.orderEmbOfFin_unique hT (normalFirst_left T hT) (left_increasing T hT)
    have h₂ := Finset.orderEmbOfFin_unique hT (fun i : Fin w => (hu _).1 (normalFirst_left U hU i))
      ((Fin.strictMono_succAbove k).comp (left_increasing U hU))
    exact congrFun (h₁.trans h₂.symm) i
  · subst j
    rw [delete_right]
    let C := Finset.univ \ insert k T
    have hk' : k∉T := hk ▸ normalFirst_right T hT ℓ
    have hc : C.card=q := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,Finset.card_insert_of_notMem hk',hT]
      omega
    have h₁ := Finset.orderEmbOfFin_unique hc (fun i : Fin q => by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Finset.mem_insert]
      exact not_or_intro (fun e => (ℓ.succAbove_ne i) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val ((normalFirst T hT).injective (e.trans hk.symm))))))
        (normalFirst_right T hT _))
      ((right_increasing T hT).comp (Fin.strictMono_succAbove ℓ))
    have h₂ := Finset.orderEmbOfFin_unique hc (fun i : Fin q => by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Finset.mem_insert]
      exact not_or_intro (k.succAbove_ne _) (fun h => normalFirst_right U hU i ((hu _).2 h)))
      ((Fin.strictMono_succAbove k).comp (right_increasing U hU))
    exact congrFun (h₁.trans h₂.symm) i

/-- The explicit normal-first orientations satisfy the sign rule for
the de Rham differential on each residue face. -/
theorem normalFirst_differential_sign (T : Finset (Fin (w+(q+1)))) (U : Finset (Fin (w+q)))
    (hT : T.card=w) (hU : U.card=w) (k : Fin (w+(q+1))) (ℓ : Fin (q+1))
    (hk : normalFirst T hT (Fin.natAdd w ℓ)=k) (hu : ∀ j,j∈U ↔ k.succAbove j∈T) :
    Perm.sign (normalFirst T hT) * (-1:ℤˣ)^k.val =
      (-1:ℤˣ)^w * (-1:ℤˣ)^ℓ.val * Perm.sign (normalFirst U hU) :=
  sign_residue_derivative _ _ _ _ hk (normalFirst_delete T U hT hU k ℓ hk hu)

/-- Restricting to the survivor block commutes with deleting one of its
slots, as an equality in the larger ambient tuple. -/
theorem normalFirst_survivor_delete (T : Finset (Fin (w+(q+1)))) (U : Finset (Fin (w+q)))
    (hT : T.card=w) (hU : U.card=w) (k : Fin (w+(q+1))) (ℓ : Fin (q+1))
    (hk : normalFirst T hT (Fin.natAdd w ℓ)=k) (hu : ∀ j,j∈U ↔ k.succAbove j∈T)
    (a : Fin q) :
    normalFirst T hT (Fin.natAdd w (ℓ.succAbove a)) =
      k.succAbove (normalFirst U hU (Fin.natAdd w a)) := by
  rw [← delete_right]
  exact normalFirst_delete T U hT hU k ℓ hk hu _

end BinomialPowerSums.CrossingResidue
