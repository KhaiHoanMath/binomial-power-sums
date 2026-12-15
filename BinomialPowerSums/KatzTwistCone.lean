import BinomialPowerSums.KatzTwistSigns
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The cone operator at a vertex

Work on all faces, including the empty face. On the monomial part of
the twist complex, the chosen vertex will have a nonnegative exponent.
The primitive at the empty face then vanishes for mixed signs.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type} [LinearOrder σ] {q : ℕ} {M : Type} [AddCommGroup M]

def grow (s : Face σ q) (j : σ) (hj : j ∉ s.val) : Face σ (q+1) :=
  ⟨insert j s.val,by rw [card_insert_of_notMem hj,s.prop]⟩

theorem face_grow (s : Face σ q) (j : σ) (hj : j ∉ s.val) :
    face (grow s j hj) j (mem_insert_self _ _) = s :=
  Subtype.ext (erase_insert hj)

theorem grow_face (s : Face σ (q+1)) (j : σ) (hj : j ∈ s.val) :
    grow (face s j hj) j (notMem_erase _ _) = s :=
  Subtype.ext (insert_erase hj)

def entry (x : Face σ q → M) (s : Face σ (q+1)) (i : σ) : M :=
  if hi : i ∈ s.val then sign s.val i • x (face s i hi) else 0

def delta (x : Face σ q → M) (s : Face σ (q+1)) : M :=
  ∑ i ∈ s.val, entry x s i

theorem delta_attach (x : Face σ q → M) (s : Face σ (q+1)) :
    delta x s = ∑ i ∈ s.val.attach, sign s.val i.val • x (face s i.val i.prop) := by
  rw [delta,← sum_attach s.val]
  exact sum_congr rfl fun i _ => dif_pos i.prop

def cone (j : σ) (x : Face σ (q+1) → M) (s : Face σ q) : M :=
  if hj : j ∈ s.val then 0 else
    sign (insert j s.val) j • x (grow s j hj)

private theorem included (x : Face σ (q+1) → M) (s : Face σ (q+1))
    {j : σ} (hj : j ∈ s.val) : delta (cone j x) s = x s := by
  rw [delta,sum_eq_single_of_mem j hj]
  · rw [entry,dif_pos hj,cone,dif_neg (show j ∉ (face s j hj).val from notMem_erase _ _)]
    change sign s.val j • sign (insert j (s.val.erase j)) j •
      x (grow (face s j hj) j _) = x s
    rw [grow_face,insert_erase hj,← mul_smul,sign_sq,one_smul]
  · intro i hi hij
    have hm : j ∈ (face s i hi).val := mem_erase.mpr ⟨hij.symm,hj⟩
    rw [entry,dif_pos hi,cone,dif_pos hm,smul_zero]

private theorem outside_term (x : Face σ (q+1) → M) (s : Face σ (q+1))
    {j : σ} (hj : j ∉ s.val) {i : σ} (hi : i ∈ s.val) :
    sign (grow s j hj).val j • entry (cone j x) s i = -entry x (grow s j hj) i := by
  have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
  have hn : j ∉ (face s i hi).val := fun h => hj (mem_erase.mp h).2
  have hi' : i ∈ (grow s j hj).val := mem_insert_of_mem hi
  have hj' : j ∈ (grow s j hj).val := mem_insert_self _ _
  have he : grow (face s i hi) j hn = face (grow s j hj) i hi' :=
    Subtype.ext (erase_insert_of_ne hji).symm
  have hs : sign (grow s j hj).val j * sign s.val i =
      -(sign (grow s j hj).val i * sign ((grow s j hj).val.erase i) j) := by
    have h := sign_erase _ hj' hi' hji
    rwa [show (grow s j hj).val.erase j = s.val from erase_insert hj] at h
  rw [entry,dif_pos hi,cone,dif_neg hn,entry,dif_pos hi',he]
  have hs' : insert j (face s i hi).val = (grow s j hj).val.erase i :=
    (erase_insert_of_ne hji).symm
  rw [hs',← mul_smul,← mul_smul,hs,neg_mul,mul_assoc,sign_sq,mul_one,neg_smul]

theorem delta_cone (j : σ) (x : Face σ (q+1) → M) (hx : ∀ s, delta x s = 0)
    (s : Face σ (q+1)) : delta (cone j x) s = x s := by
  by_cases hj : j ∈ s.val
  · exact included x s hj
  have he : sign (grow s j hj).val j • delta (cone j x) s =
      -∑ i ∈ s.val, entry x (grow s j hj) i := by
    rw [delta,smul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun _ hi => outside_term x s hj hi
  have h := hx (grow s j hj)
  rw [delta,show (grow s j hj).val = insert j s.val from rfl,sum_insert hj,
    entry,dif_pos (show j ∈ (grow s j hj).val from mem_insert_self _ _),face_grow] at h
  have h' := congrArg (sign (grow s j hj).val j • ·) (he.trans (eq_neg_of_add_eq_zero_left h).symm)
  simpa only [← mul_smul,sign_sq,one_smul] using h'

end
end BinomialPowerSums.KatzTwist
