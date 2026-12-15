import BinomialPowerSums.KatzCechRows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Differential on the ordered Čech total

A cochain may be evaluated on any smaller open and in any matching degree.
This gives the alternating face formula there without dependent transports.
-/
namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite Finset
open KatzTwist (sign sign_sq sign_erase)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {X : TopCat.{0}} {σ : Type}
variable (U : σ → Opens X) (A : Cx X) (n : ℤ) (V : Opens X)

theorem degree_eq (s : Cell σ) : n - deg s = n+1-s.val.card := by
  have := card_pos.mpr s.prop
  unfold deg
  omega

theorem entry_empty (k : ℤ) (W : Opens X) (x : Row U A n V) :
    entry U A n V ∅ k W x = 0 := by
  simp [entry]

theorem entry_restrict (s : Finset σ) (k : ℤ) {W T : Opens X}
    (h : W ≤ V ⊓ region U s) (ht : T ≤ W) (x : Row U A n V) :
    (A.X k).obj.map (homOfLE ht).op (entry U A n V s k W x) =
    entry U A n V s k T x := by
  by_cases hs : s.Nonempty
  · by_cases he : n - deg ⟨s, hs⟩ = k
    · subst k
      rw [entry_eq U A n V ⟨s,hs⟩ _ h, entry_eq U A n V ⟨s,hs⟩ _ (ht.trans h)]
      exact (ConcreteCategory.congr_hom ((A.X _).obj.map_comp
        (homOfLE h).op (homOfLE ht).op) _).symm
    · have hx (W : Opens X) : ¬∃ hs : s.Nonempty,
          W ≤ V ⊓ region U s ∧ n - deg ⟨s,hs⟩ = k := fun hh => he hh.choose_spec.2
      simp only [entry,dif_neg (hx _),LinearMap.zero_apply,map_zero]
  · rw [not_nonempty_iff_eq_empty.mp hs,entry_empty,entry_empty,map_zero]

variable [LinearOrder σ]

theorem horizontal_apply (x : Row U A n V) (s : Cell σ) :
    horizontal U A n V x s = ∑ i ∈ s.val, sign s.val i •
      entry U A n V (s.val.erase i) (n+1 - deg s) (V ⊓ meet U s) x := by
  simp [horizontal,LinearMap.sum_apply]

omit [LinearOrder σ] in
theorem vertical_apply (x : Row U A n V) (s : Cell σ) :
    vertical U A n V x s = ((-1 : ℤ) ^ deg s) •
      (A.d (n - deg s) (n+1 - deg s)).hom.app (op (V ⊓ meet U s)) (x s) := rfl

theorem entry_horizontal (s : Finset σ) (k : ℤ) (W : Opens X)
    (h : W ≤ V ⊓ region U s) (hk : n+1+1-s.card = k) (x : Row U A n V) :
    entry U A (n+1) V s k W (horizontal U A n V x) =
    ∑ i ∈ s, sign s i • entry U A n V (s.erase i) k W x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [entry_empty,sum_empty]
  have he := (degree_eq (n+1) ⟨s,hs⟩).trans hk
  clear hk
  subst k
  rw [entry_eq U A (n+1) V ⟨s,hs⟩ _ h,horizontal_apply,map_sum]
  apply sum_congr rfl
  intro i hi
  erw [map_zsmul, entry_restrict U A n V _ _ (inf_le_inf_left V
    (region_anti U (erase_subset i s))) h]

private theorem signs_cancel {M : Type} [AddCommGroup M] (s : Finset σ)
    (x : Finset σ → M) :
    ∑ i ∈ s, sign s i • ∑ j ∈ s.erase i, sign (s.erase i) j • x ((s.erase i).erase j) = 0 := by
  simp_rw [Finset.smul_sum,← mul_smul]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    dsimp
    rw [sign_erase s hi hj hne.symm,neg_smul,erase_right_comm,neg_add_cancel]
  · rintro ⟨i,j⟩ hp _ he
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [mem_sigma,mem_erase]; exact ⟨hj,hne.symm,hi⟩
  · intro p _
    rfl

theorem horizontal_squared (x : Row U A n V) :
    horizontal U A (n+1) V (horizontal U A n V x) = 0 := by
  funext s
  rw [horizontal_apply]
  refine Eq.trans ?_ (signs_cancel s.val
    (fun t => entry U A n V t (n+1+1 - deg s) (V ⊓ meet U s) x))
  apply sum_congr rfl
  intro i hi
  erw [entry_horizontal U A n V _ (n+1+1 - deg s) _ (inf_le_inf_left V (region_anti U (erase_subset i s.val)))
    (by have := card_erase_add_one hi; unfold deg; omega)]; rfl

omit [LinearOrder σ] in
theorem vertical_squared (x : Row U A n V) :
    vertical U A (n+1) V (vertical U A n V x) = 0 := by
  funext s
  rw [vertical_apply,vertical_apply,map_zsmul]
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app (op (V ⊓ meet U s)))
      (A.d_comp_d (n-deg s) (n+1-deg s) (n+1+1-deg s))) (x s)
  change (A.d _ _).hom.app _ ((A.d _ _).hom.app _ _) = 0 at h
  rw [h,smul_zero,smul_zero]
  rfl

omit [LinearOrder σ] in
theorem entry_vertical (s : Finset σ) (k l : ℤ) (W : Opens X)
    (h : W ≤ V ⊓ region U s) (hk : n+1-s.card = k) (hl : n+1+1-s.card = l)
    (x : Row U A n V) :
    entry U A (n+1) V s l W (vertical U A n V x) =
      ((-1 : ℤ)^(s.card-1)) • (A.d k l).hom.app (op W) (entry U A n V s k W x) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [entry_empty,entry_empty,map_zero,smul_zero]
  have h₁ := (degree_eq n ⟨s,hs⟩).trans hk
  have h₂ := (degree_eq (n+1) ⟨s,hs⟩).trans hl
  clear hk hl
  subst k l
  rw [entry_eq U A (n+1) V ⟨s,hs⟩ _ h,entry_eq U A n V ⟨s,hs⟩ _ h,vertical_apply,map_zsmul]
  exact congrArg (((-1 : ℤ)^(s.card-1)) • ·)
    (ConcreteCategory.congr_hom ((A.d _ _).hom.naturality (homOfLE h).op).symm _)

theorem horizontal_vertical (x : Row U A n V) :
    horizontal U A (n+1) V (vertical U A n V x) =
      -vertical U A (n+1) V (horizontal U A n V x) := by
  funext s
  rw [horizontal_apply,Pi.neg_apply,vertical_apply,horizontal_apply,map_sum,
    Finset.smul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := card_erase_add_one hi
  erw [entry_vertical U A n V _ (n+1 - deg s) (n+1+1 - deg s) _
    (inf_le_inf_left V (region_anti U (erase_subset i s.val)))
    (by unfold deg; omega) (by unfold deg; omega), map_zsmul]
  by_cases he : (s.val.erase i).Nonempty
  · have hc := card_pos.mpr he
    have hd : deg s = ((s.val.erase i).card - 1) + 1 := by unfold deg; omega
    rw [show ((-1:ℤ)^deg s) = -((-1:ℤ)^((s.val.erase i).card - 1)) by
      rw [hd,pow_succ,mul_neg_one],neg_smul,neg_neg, smul_comm]; rfl
  · rw [not_nonempty_iff_eq_empty.mp he,entry_empty,map_zero]
    simp [entry_empty]

theorem d_squared (x : Row U A n V) : d U A (n+1) V (d U A n V x) = 0 := by
  simp only [d,LinearMap.add_apply,map_add,horizontal_squared,vertical_squared,
    horizontal_vertical,zero_add,add_zero,add_neg_cancel]

end
end BinomialPowerSums.KatzCech
