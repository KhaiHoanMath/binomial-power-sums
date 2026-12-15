import BinomialPowerSums.KatzCechDiff

/-!
# Functorial total complex of sheaves

The cochain differential commutes with restriction and with maps of
coefficient complexes. Thus it defines a functor on the category of complexes.
-/
namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite Finset
open KatzTwist (sign)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {X : TopCat.{0}} {σ : Type}
variable (U : σ → Opens X) (A : Cx X) (n : ℤ) (V : Opens X)

theorem entry_res {V W : Opens X} (h : W ≤ V) (s : Finset σ) (k : ℤ)
    (T : Opens X) (ht : T ≤ W ⊓ region U s) (x : Row U A n V) :
    entry U A n W s k T (res U A n h x) = entry U A n V s k T x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [entry_empty,entry_empty]
  by_cases he : n - deg ⟨s,hs⟩ = k
  · subst k
    rw [entry_eq U A n W ⟨s,hs⟩ _ ht,entry_eq U A n V ⟨s,hs⟩ _
      (ht.trans (inf_le_inf_right _ h))]
    exact (ConcreteCategory.congr_hom ((A.X _).obj.map_comp
      (homOfLE (inf_le_inf_right (region U s) h)).op (homOfLE ht).op) _).symm
  · have hx (V : Opens X) : ¬∃ hs : s.Nonempty,
        T ≤ V ⊓ region U s ∧ n - deg ⟨s,hs⟩ = k := fun hh => he hh.choose_spec.2
    simp only [entry,dif_neg (hx _),LinearMap.zero_apply]

variable [LinearOrder σ]

theorem d_res {V W : Opens X} (h : W ≤ V) (x : Row U A n V) :
    d U A n W (res U A n h x) = res U A (n+1) h (d U A n V x) := by
  unfold d
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add]
  congr 1
  · funext s
    change _ = (A.X _).obj.map (homOfLE (inf_le_inf_right (meet U s) h)).op
      (horizontal U A n V x s)
    rw [horizontal_apply,horizontal_apply,map_sum]
    apply sum_congr rfl
    intro i hi
    have hs := region_anti U (erase_subset i s.val)
    erw [map_zsmul,entry_res U A n h _ _ _ (inf_le_inf_left _ hs),
      entry_restrict U A n V _ _ (inf_le_inf_left _ hs)]; rfl
  · funext s
    change _ = (A.X _).obj.map (homOfLE (inf_le_inf_right (meet U s) h)).op
      (vertical U A n V x s)
    rw [vertical_apply,vertical_apply,map_zsmul]
    exact congrArg (((-1:ℤ)^deg s) • ·) (ConcreteCategory.congr_hom
      ((A.d _ _).hom.naturality (homOfLE (inf_le_inf_right (meet U s) h)).op) (x s))

def differential : term U A n ⟶ term U A (n+1) :=
  ⟨{ app := fun V => ModuleCat.ofHom (d U A n V.unop)
     naturality := by
       intro V W f
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       exact d_res U A n f.unop.le }⟩

theorem differential_squared : differential U A n ≫ differential U A (n+1) = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact d_squared U A n V.unop

def total : Cx X := CochainComplex.of (term U A) (fun n => differential U A n) (fun n => differential_squared U A n)

theorem total_d : (total U A).d n (n+1) = differential U A n := by
  apply CochainComplex.of_d

variable {A B : Cx X} (f : A ⟶ B)

def mapRows : Row U A n V →ₗ[ℚ] Row U B n V :=
  LinearMap.pi fun s => ((f.f (n-deg s)).hom.app (op (V ⊓ meet U s))).hom.comp (LinearMap.proj s)

omit [LinearOrder σ] in
theorem entry_map (s : Finset σ) (k : ℤ) (W : Opens X) (h : W ≤ V ⊓ region U s)
    (x : Row U A n V) :
    entry U B n V s k W (mapRows U n V f x) =
      (f.f k).hom.app (op W) (entry U A n V s k W x) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [entry_empty,entry_empty,map_zero]
  by_cases he : n - deg ⟨s,hs⟩ = k
  · subst k
    rw [entry_eq U A n V ⟨s,hs⟩ _ h,entry_eq U B n V ⟨s,hs⟩ _ h]
    exact ConcreteCategory.congr_hom ((f.f _).hom.naturality (homOfLE h).op).symm _
  · have hx : ¬∃ hs : s.Nonempty,
        W ≤ V ⊓ region U s ∧ n - deg ⟨s,hs⟩ = k := fun hh => he hh.choose_spec.2
    simp only [entry,dif_neg hx,LinearMap.zero_apply,map_zero]

theorem d_map (x : Row U A n V) :
    d U B n V (mapRows U n V f x) = mapRows U (n+1) V f (d U A n V x) := by
  unfold d
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add]
  congr 1
  · funext s
    change _ = (f.f _).hom.app (op (V ⊓ meet U s)) (horizontal U A n V x s)
    rw [horizontal_apply,horizontal_apply,map_sum]
    apply sum_congr rfl
    intro i hi
    erw [map_zsmul,entry_map U n V f _ _ _ (inf_le_inf_left V (region_anti U (erase_subset i s.val)))]; rfl
  · funext s
    change _ = (f.f _).hom.app (op (V ⊓ meet U s)) (vertical U A n V x s)
    rw [vertical_apply,vertical_apply,map_zsmul]
    exact congrArg (((-1:ℤ)^deg s) • ·) (ConcreteCategory.congr_hom
      (congrArg (fun g => g.hom.app (op (V ⊓ meet U s))) (f.comm (n-deg s) (n+1-deg s))) (x s))

def mapTerm : term U A n ⟶ term U B n :=
  ⟨{ app := fun V => ModuleCat.ofHom (mapRows U n V.unop f)
     naturality := by
       intro V W i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       funext s
       exact ConcreteCategory.congr_hom
         ((f.f _).hom.naturality (homOfLE (inf_le_inf_right (meet U s) i.unop.le)).op) _ }⟩

def totalMap : total U A ⟶ total U B :=
  CochainComplex.ofHom (fun n => mapTerm U n f) fun n => by
    rw [total_d,total_d]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact d_map U n V.unop f

def totalFunctor : Cx X ⥤ Cx X where
  obj := fun A => total U A
  map := fun f => totalMap U f
  map_id _ := by apply HomologicalComplex.hom_ext; intro n; rfl
  map_comp _ _ := by apply HomologicalComplex.hom_ext; intro n; rfl

instance : (totalFunctor U).Additive where
  map_add := by intros; apply HomologicalComplex.hom_ext; intro n; rfl

end
end BinomialPowerSums.KatzCech
