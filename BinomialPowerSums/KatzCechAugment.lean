import BinomialPowerSums.KatzCechTotal
import BinomialPowerSums.KatzCechCone

/-!
# Augmentation of the ordered Čech total

Restrictions at the vertices define a morphism of complexes. On an
open contained in a cover member the projection to that vertex is a
left inverse.
-/
namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite Finset
open KatzTwist (sign)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {X : TopCat.{0}} {σ : Type}
variable (U : σ → Opens X) (A : Cx X) (n : ℤ) (V : Opens X)

def read (k : ℤ) (W : Opens X) (h : W ≤ V) : Sec A n V →ₗ[ℚ] Sec A k W :=
  if e : n = k then
    (eqToHom (congrArg (fun i => Sec A i W) e)).hom.comp
      ((A.X n).obj.map (homOfLE h).op).hom
  else 0

theorem read_eq (W : Opens X) (h : W ≤ V) (x : Sec A n V) :
    read A n V n W h x = (A.X n).obj.map (homOfLE h).op x := by
  rw [read,dif_pos rfl]
  rfl

theorem read_ne {k : ℤ} (hne : n ≠ k) (W : Opens X) (h : W ≤ V) :
    read A n V k W h = 0 := by rw [read,dif_neg hne]

def augRows : Sec A n V →ₗ[ℚ] Row U A n V :=
  LinearMap.pi fun s => read A n V (n-deg s) (V ⊓ meet U s) inf_le_left

theorem augRows_apply (x : Sec A n V) (s : Cell σ) :
    augRows U A n V x s = read A n V (n-deg s) (V ⊓ meet U s) inf_le_left x := rfl

theorem augRows_zero (x : Sec A n V) (s : Cell σ) (hs : deg s ≠ 0) :
    augRows U A n V x s = 0 := by
  rw [augRows_apply,read_ne A n V (by omega),LinearMap.zero_apply]

theorem entry_aug (s : Finset σ) (k : ℤ) (W : Opens X) (h : W ≤ V ⊓ region U s)
    (hk : n+1-s.card = k) (x : Sec A n V) :
    entry U A n V s k W (augRows U A n V x) =
      read A n V k W (h.trans inf_le_left) x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [entry_empty,read_ne A n V (by simp at hk; omega),LinearMap.zero_apply]
  have he := (degree_eq n ⟨s,hs⟩).trans hk
  clear hk
  subst k
  rw [entry_eq U A n V ⟨s,hs⟩ _ h,augRows_apply]
  by_cases hd : deg ⟨s,hs⟩ = 0
  · generalize he : n - deg ⟨s,hs⟩ = k
    have : k = n := by omega
    clear he
    subst k
    rw [read_eq,read_eq]
    exact (ConcreteCategory.congr_hom ((A.X n).obj.map_comp
      (homOfLE (inf_le_left : V ⊓ region U s ≤ V)).op (homOfLE h).op) x).symm
  · rw [read_ne A n V (by omega),read_ne A n V (by omega)]
    simp

theorem augRows_res {V W : Opens X} (h : W ≤ V) (x : Sec A n V) :
    augRows U A n W ((A.X n).obj.map (homOfLE h).op x) = res U A n h (augRows U A n V x) := by
  funext s
  change _ = (A.X _).obj.map (homOfLE (inf_le_inf_right (meet U s) h)).op
    (augRows U A n V x s)
  rw [augRows_apply,augRows_apply]
  by_cases hd : deg s = 0
  · generalize he : n - deg s = k
    have : k = n := by omega
    clear he
    subst k
    rw [read_eq,read_eq,← ConcreteCategory.comp_apply,← Functor.map_comp,
      ← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  · rw [read_ne A n W (by omega),read_ne A n V (by omega)]
    simp

def augTerm : A.X n ⟶ term U A n :=
  ⟨{ app := fun V => ModuleCat.ofHom (augRows U A n V.unop)
     naturality := by
       intro V W i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       exact augRows_res U A n i.unop.le }⟩

variable [LinearOrder σ]

private theorem sum_two {M : Type} [AddCommGroup M] (s : Finset σ) (hs : s.card = 2) (a : M) :
    ∑ i ∈ s, sign s i • a = 0 := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
  have he := KatzTwist.sign_erase {i,j} (mem_insert_self i {j}) (mem_insert_of_mem
    (mem_singleton_self j)) hij
  have h₁ : sign ({i,j} : Finset σ) i = -sign {i,j} j := by
    have hs (i : σ) : sign {i} i = 1 := by
      rw [sign,filter_singleton,if_neg (lt_irrefl _),card_empty,pow_zero]
    rw [erase_insert (by simp [hij]), hs, mul_one, erase_insert_of_ne hij,
      erase_singleton, insert_empty_eq, hs, mul_one] at he
    exact he
  rw [sum_insert (by simp [hij]),sum_singleton,h₁,neg_smul,neg_add_cancel]

theorem horizontal_aug (x : Sec A n V) :
    horizontal U A n V (augRows U A n V x) = 0 := by
  funext s
  rw [horizontal_apply]
  let a := read A n V (n+1 - deg s) (V ⊓ meet U s) inf_le_left x
  change _ = (0 : Sec A (n+1 - deg s) (V ⊓ meet U s))
  refine Eq.trans (b := ∑ i ∈ s.val, sign s.val i • a) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    have := card_erase_add_one hi
    exact congrArg (sign s.val i • ·) (entry_aug U A n V _ _ _
      (inf_le_inf_left V (region_anti U (erase_subset i s.val))) (by unfold deg; omega) x)
  · by_cases hs : s.val.card = 2
    · exact sum_two s.val hs a
    · dsimp [a]
      rw [read_ne A n V (by unfold deg; omega)]
      simp

omit [LinearOrder σ] in
theorem vertical_aug (x : Sec A n V) :
    vertical U A n V (augRows U A n V x) =
      augRows U A (n+1) V ((A.d n (n+1)).hom.app (op V) x) := by
  funext s
  rw [vertical_apply]
  by_cases hd : deg s = 0
  · rw [augRows_apply,augRows_apply]
    generalize he : n - deg s = k
    generalize hf : n + 1 - deg s = l
    have : k = n := by omega
    have : l = n+1 := by omega
    clear he hf
    subst k l
    rw [hd,pow_zero,one_smul,read_eq,read_eq]
    exact ConcreteCategory.congr_hom ((A.d n (n+1)).hom.naturality
      (homOfLE (inf_le_left : V ⊓ meet U s ≤ V)).op) x
  · rw [augRows_zero U A n V _ _ hd,augRows_zero U A (n+1) V _ _ hd,map_zero,smul_zero]

def aug : A ⟶ total U A :=
  CochainComplex.ofHom (augTerm U A) fun n => by
    rw [total_d]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change d U A n V.unop (augRows U A n V.unop x) =
      augRows U A (n+1) V.unop ((A.d n (n+1)).hom.app V x)
    rw [d,LinearMap.add_apply,horizontal_aug,vertical_aug,zero_add]

theorem aug_naturality {A B : Cx X} (f : A ⟶ B) :
    aug U A ≫ totalMap U f = f ≫ aug U B := by
  apply HomologicalComplex.hom_ext
  intro n
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext s
  change (f.f (n-deg s)).hom.app (op (V.unop ⊓ meet U s)) (augRows U A n V.unop x s) =
    augRows U B n V.unop ((f.f n).hom.app V x) s
  by_cases hd : deg s = 0
  · rw [augRows_apply,augRows_apply]
    generalize he : n - deg s = k
    have : k = n := by omega
    clear he
    subst k
    rw [read_eq,read_eq]
    exact ConcreteCategory.congr_hom ((f.f n).hom.naturality
      (homOfLE (inf_le_left : V.unop ⊓ meet U s ≤ V.unop)).op) x
  · rw [augRows_zero U A n _ _ _ hd,augRows_zero U B n _ _ _ hd,map_zero]

end
end BinomialPowerSums.KatzCech
