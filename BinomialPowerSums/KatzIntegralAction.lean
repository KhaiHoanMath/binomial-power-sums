import BinomialPowerSums.KatzIntegralTotal

/-!
# The integral connection on the ordered total complex

The alternating sum of changes of spatial splitting has a second
sign from the shift of the kernel complex. Both the differential
and this corrected Lie action are triangular in Čech degree.
-/

namespace BinomialPowerSums.Katz

open Finset KatzTwist KatzCoherent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {σ R : Type} [LinearOrder σ] [CommRing R]

namespace Operators

variable {F : ℕ → Presheaf σ R} {m : ℤ} {s : Finset σ} {n : ℕ}
variable (O : Operators F) {j p : ℕ}

def localLie (m : ℤ) (s : Finset σ) : Fiber F m s →+ Fiber F m s where
  toFun x := ⟨fun n => O.L s n (x.val n),
    fun n h => by simp only [off x h,map_zero]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem local_apply (x : Fiber F m s) (n : ℕ) :
    (O.localLie m s x).val n = O.L s n (x.val n) := rfl

def correction (m : ℤ) : Term F m →+ Term F m where
  toFun x s := pack (F:=F) _ fun n => ((-1 : ℤ)^depth s) •
    ∑ i ∈ s.attach, sign s i.val • O.edge s i.val i.prop n ((x (s.erase i.val)).val (n+1))
  map_zero' := by
    apply term_ext
    intro s n h
    rw [pack_eq _ h]
    simp
  map_add' x y := by
    apply term_ext
    intro s n h
    simp only [Pi.add_apply,Submodule.coe_add,pack_eq _ h,map_add,smul_add,sum_add_distrib]

def action (m : ℤ) : Term F m →+ Term F m :=
  (AddMonoidHom.pi fun s => (O.localLie m s).comp (Pi.evalAddMonoidHom _ s)) + O.correction m

theorem action_apply (x : Term F m) (h : (n:ℤ) + s.card = m+1) :
    (O.action m x s).val n = O.L s n ((x s).val n) + ((-1 : ℤ)^depth s) •
      ∑ i ∈ s.attach, sign s i.val • O.edge s i.val i.prop n ((x (s.erase i.val)).val (n+1)) :=
  congrArg (O.L s n ((x s).val n) + ·) (pack_eq _ h)

include O in
private theorem face_zero (x : Term F m) (hx : ∀ t, depth t < depth s → x t = 0)
    (i : s) (n : ℕ) : (x (s.erase i.val)).val n = 0 := by
  by_cases h : (s.erase i.val).Nonempty
  · have h₁ := card_pos.mpr h
    have h₂ := card_erase_add_one i.prop
    rw [hx _ (by unfold depth; omega)]
    rfl
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact O.empty _ _


theorem triangular (m : ℤ) :
    Triangular depth (O.action m) (O.localLie m) := by
  intro s x hx
  apply fiber_ext
  intro n h
  rw [O.action_apply _ h,O.local_apply]
  simp only [O.face_zero x hx,map_zero,smul_zero,sum_const_zero,add_zero]

include O in
theorem no_faces (x : Term F m) (hx : ∀ t, depth t < depth s → x t = 0) :
    hor F m x s = 0 := by
  apply fiber_ext
  intro n h
  rw [hor_apply _ h]
  simp only [O.face_zero x hx,map_zero,smul_zero,sum_const_zero]
  rfl

theorem d_triangular (m : ℤ) :
    Triangular depth (O.diff m).toAddMonoidHom
      (fun s => (O.vert m s).toAddMonoidHom) := by
  intro s x hx
  exact (O.diff_apply x s).trans (by rw [O.no_faces x hx,zero_add]; rfl)

def fromPrev (j : ℕ) (s : Finset σ) :
    Fiber F ((j:ℤ)-1) s →+ Fiber F (j:ℤ) s where
  toFun x := ⟨(O.vert _ s x).val,fun _ h => off _ (by omega)⟩
  map_zero' := Subtype.ext (by rw [map_zero]; rfl)
  map_add' x y := Subtype.ext (by rw [map_add]; rfl)

theorem prev_triangular (j : ℕ) :
    Triangular depth (O.prev j).toAddMonoidHom (O.fromPrev j) := by
  intro s x hx
  apply Subtype.ext
  change (O.prev j x s).val = (O.vert _ s (x s)).val
  rw [O.prev_apply,O.diff_apply,O.no_faces x hx,zero_add]

end Operators

end
end BinomialPowerSums.Katz
