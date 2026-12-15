import BinomialPowerSums.KatzCechAugment
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# The ordered Čech total commutes with shift

The comparison multiplies the component of Čech degree p by (-1)^p.
This sign compensates for the shift of the horizontal differential.
-/

namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite Finset
open KatzTwist (sign)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {σ : Type}
variable (U : σ → Opens X) (A : Cx X) (n : ℤ) (V : Opens X)

def shiftRows : Row U A (n+1) V →ₗ[ℚ] Row U (A⟦(1:ℤ)⟧) n V :=
  LinearMap.pi fun s => ((-1:ℤ)^deg s) •
    entry U A (n+1) V s.val (n-deg s + 1) (V ⊓ meet U s)

theorem shiftRows_apply (x : Row U A (n+1) V) (s : Cell σ) :
    shiftRows U A n V x s = ((-1:ℤ)^deg s) •
      entry U A (n+1) V s.val (n-deg s + 1) (V ⊓ meet U s) x := rfl

theorem entry_shiftRows (s : Finset σ) (k : ℤ) (W : Opens X)
    (h : W ≤ V ⊓ region U s) (hk : n+1-s.card = k) (x : Row U A (n+1) V) :
    entry U (A⟦(1:ℤ)⟧) n V s k W (shiftRows U A n V x) =
      ((-1:ℤ)^(s.card-1)) • entry U A (n+1) V s (k+1) W x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [entry_empty,entry_empty,smul_zero]
  have he := (degree_eq n ⟨s,hs⟩).trans hk
  clear hk
  subst k
  rw [entry_eq U (A⟦(1:ℤ)⟧) n V ⟨s,hs⟩ _ h,shiftRows_apply,map_zsmul]
  exact congrArg (((-1:ℤ)^(s.card-1)) • ·)
    (entry_restrict U A (n+1) V s _ le_rfl h x)

private def unshiftRows : Row U (A⟦(1:ℤ)⟧) n V →ₗ[ℚ] Row U A (n+1) V :=
  LinearMap.pi fun s => ((-1:ℤ)^deg s) •
    ((eqToHom (show Sec (A⟦(1:ℤ)⟧) (n-deg s) (V ⊓ meet U s) =
        Sec A (n+1-deg s) (V ⊓ meet U s) from
      congrArg (fun k => Sec A k (V ⊓ meet U s))
        (show n-deg s+1=n+1-deg s by omega))).hom.comp (LinearMap.proj s))

private theorem unshiftRows_eq (y : Row U (A⟦(1:ℤ)⟧) n V) (s : Cell σ) :
    unshiftRows U A n V y s = ((-1:ℤ)^deg s) •
      (eqToHom (congrArg (fun k => Sec A k (V ⊓ meet U s))
        (show n-deg s+1=n+1-deg s by omega))) (y s) := rfl

theorem entry_cast (s : Cell σ) {k : ℤ} (e : n-deg s = k) (x : Row U A n V) :
    entry U A n V s.val k (V ⊓ meet U s) x =
      (eqToHom (congrArg (fun l => Sec A l (V ⊓ meet U s)) e)) (x s) := by
  subst k
  exact entry_self U A n V s x

theorem shiftRows_bijective : Function.Bijective (shiftRows U A n V) := by
  have h (s : Cell σ) : ((-1:ℤ)^deg s) * ((-1:ℤ)^deg s) = 1 := by rw [← mul_pow]; simp
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨unshiftRows U A n V,?_,?_⟩
  · intro x
    funext s
    rw [unshiftRows_eq,shiftRows_apply,entry_cast U A (n+1) V s (by omega),
      map_zsmul,← mul_smul,h,one_smul,← ConcreteCategory.comp_apply,eqToHom_trans,eqToHom_refl]
    rfl
  · intro y
    funext s
    rw [shiftRows_apply,entry_cast U A (n+1) V s (by omega),unshiftRows_eq,
      map_zsmul,← mul_smul,h,one_smul,← ConcreteCategory.comp_apply,eqToHom_trans,eqToHom_refl]
    rfl

def shiftTerm : term U A (n+1) ⟶ term U (A⟦(1:ℤ)⟧) n :=
  ⟨{ app := fun V => ModuleCat.ofHom (shiftRows U A n V.unop)
     naturality := by
       intro V W i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       funext s
       change shiftRows U A n W.unop (res U A (n+1) i.unop.le x) s =
         (A.X (n - deg s + 1)).obj.map (homOfLE (inf_le_inf_right (meet U s) i.unop.le)).op
           (shiftRows U A n V.unop x s)
       rw [shiftRows_apply,shiftRows_apply,map_zsmul,
         entry_res U A (n+1) i.unop.le _ _ (W.unop ⊓ meet U s) le_rfl]
       exact congrArg (((-1:ℤ)^deg s) • ·)
         (entry_restrict U A (n+1) V.unop s.val _ le_rfl
           (inf_le_inf_right (meet U s) i.unop.le) x).symm }⟩

instance shiftTerm_iso : IsIso (shiftTerm U A n) := by
  have (V : (Opens X)ᵒᵖ) : IsIso ((shiftTerm U A n).hom.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (shiftRows_bijective U A n V.unop)
  have : IsIso (shiftTerm U A n).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).map (shiftTerm U A n)) := this
  exact (fullyFaithfulSheafToPresheaf _ _).isIso_of_isIso_map _

variable [LinearOrder σ]

theorem horizontal_shift (x : Row U A (n+1) V) :
    horizontal U (A⟦(1:ℤ)⟧) n V (shiftRows U A n V x) =
      -shiftRows U A (n+1) V (horizontal U A (n+1) V x) := by
  funext s
  rw [horizontal_apply,Pi.neg_apply,shiftRows_apply,
    entry_horizontal U A (n+1) V s.val (n+1-deg s+1) (V ⊓ meet U s) le_rfl
      (by have := card_pos.mpr s.prop; unfold deg; omega),Finset.smul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have hc := card_erase_add_one hi
  rw [entry_shiftRows U A n V (s.val.erase i) (n+1-deg s) (V ⊓ meet U s)
    (inf_le_inf_left V (region_anti U (erase_subset i s.val))) (by unfold deg; omega)]
  by_cases he : (s.val.erase i).Nonempty
  · have := card_pos.mpr he
    have hd : deg s = ((s.val.erase i).card - 1) + 1 := by unfold deg; omega
    have hz : ((-1:ℤ)^deg s) = -((-1:ℤ)^((s.val.erase i).card - 1)) := by
      rw [hd,pow_succ,mul_neg_one]
    rw [hz,neg_smul,neg_neg,smul_comm]
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp [entry_empty]

omit [LinearOrder σ] in
theorem vertical_shift (x : Row U A (n+1) V) :
    vertical U (A⟦(1:ℤ)⟧) n V (shiftRows U A n V x) =
      -shiftRows U A (n+1) V (vertical U A (n+1) V x) := by
  funext s
  rw [vertical_apply,Pi.neg_apply,shiftRows_apply,shiftRows_apply,
    entry_vertical U A (n+1) V s.val (n-deg s+1) (n+1-deg s+1) (V ⊓ meet U s)
      le_rfl (by have := card_pos.mpr s.prop; unfold deg; omega)
      (by have := card_pos.mpr s.prop; unfold deg; omega),
    CochainComplex.shiftFunctor_obj_d',Int.negOnePow_one,Units.neg_smul,one_smul,map_zsmul]
  rw [← smul_neg,← smul_neg]
  rfl

def total_shiftIso : (total U A)⟦(1:ℤ)⟧ ≅ total U (A⟦(1:ℤ)⟧) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => asIso (shiftTerm U A n)) ?_
  intro n m hnm
  change n+1=m at hnm
  subst m
  rw [CochainComplex.shiftFunctor_obj_d',Int.negOnePow_one,Units.neg_smul,one_smul,
    total_d,total_d]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change d U (A⟦(1:ℤ)⟧) n V.unop (shiftRows U A n V.unop x) =
    shiftRows U A (n+1) V.unop (-d U A (n+1) V.unop x)
  rw [d,d,LinearMap.add_apply,horizontal_shift,vertical_shift,LinearMap.add_apply,
    map_neg,map_add,neg_add]

theorem total_shiftIso_apply (x : Row U A (n+1) V) (s : Cell σ) :
    ((total_shiftIso U A).hom.f n).hom.app (op V) x s = ((-1:ℤ)^deg s) •
      entry U A (n+1) V s.val (n-deg s + 1) (V ⊓ meet U s) x := rfl

theorem aug_shift :
    (aug U A)⟦(1:ℤ)⟧' ≫ (total_shiftIso U A).hom = aug U (A⟦(1:ℤ)⟧) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  change shiftRows U A n V.unop (augRows U A (n+1) V.unop x) s =
    augRows U (A⟦(1:ℤ)⟧) n V.unop x s
  rw [shiftRows_apply,entry_aug U A (n+1) V.unop s.val (n-deg s+1) (V.unop ⊓ meet U s)
      le_rfl (by have := card_pos.mpr s.prop; unfold deg; omega),augRows_apply]
  generalize he : n-deg s = k
  by_cases hd : deg s = 0
  · have : k = n := by omega
    clear he
    subst k
    rw [hd,pow_zero,one_smul,read_eq,read_eq]
    rfl
  · rw [read_ne A (n+1) _ (by omega),read_ne (A⟦(1:ℤ)⟧) n _ (by omega)]
    simp

end
end BinomialPowerSums.KatzCech
