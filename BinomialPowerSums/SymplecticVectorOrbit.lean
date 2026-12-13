import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The nonzero-vector orbit of a symplectic space

Explicit symplectic transvections send any nonzero vector to any other.
If the two vectors pair nontrivially, one transvection suffices. Otherwise
a vector pairing nontrivially with both supplies a product of two.
The proof works for any alternating nondegenerate form over any field.
-/

namespace BinomialPowerSums.SymplecticVectorOrbit

noncomputable section
variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]
  (B : LinearMap.BilinForm C V) (ha : B.IsAlt)

def transvection (v : V) (a : C) : V ≃ₗ[C] V where
  toFun x := x + (a * B v x) • v
  invFun x := x - (a * B v x) • v
  map_add' x y := by
    simp only [map_add,mul_add,add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]
    rw [mul_left_comm a c]
  left_inv x := by simp [map_add,map_smul,ha v]
  right_inv x := by simp [map_sub,map_smul,ha v]

theorem transvection_apply (v x : V) (a : C) :
    transvection B ha v a x = x + (a * B v x) • v := rfl

theorem transvection_preserves (v : V) (a : C) (x y : V) :
    B (transvection B ha v a x) (transvection B ha v a y) = B x y := by
  rw [transvection_apply,transvection_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [ha v,← ha.neg_eq v x]
  ring

include ha in
/-- One explicit symplectic transvection joins two nonorthogonal vectors. -/
theorem send_of_pair_ne_zero (x y : V) (h : B y x ≠ 0) :
    ∃ e : V ≃ₗ[C] V, (∀ a b, B (e a) (e b) = B a b) ∧ e x = y := by
  have hd : B (y-x) x ≠ 0 := by simpa [map_sub,ha x] using h
  refine ⟨transvection B ha (y-x) (B (y-x) x)⁻¹,
    transvection_preserves B ha (y-x) _,?_⟩
  rw [transvection_apply,inv_mul_cancel₀ hd,one_smul]
  abel

/-- There is a vector pairing nontrivially with each of two nonzero vectors. -/
theorem common_nonorthogonal (hn : B.Nondegenerate) (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) : ∃ z : V, B z x ≠ 0 ∧ B z y ≠ 0 := by
  have hu : ∃ u : V, B u x ≠ 0 := by
    by_contra! h
    exact hx (hn.2 x h)
  have hv : ∃ v : V, B v y ≠ 0 := by
    by_contra! h
    exact hy (hn.2 y h)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  by_cases huy : B u y = 0
  · by_cases hvx : B v x = 0
    · refine ⟨u+v,?_,?_⟩ <;> simp [map_add,huy,hvx,hu,hv]
    · exact ⟨v,hvx,hv⟩
  · exact ⟨u,hu,huy⟩

include ha in
/-- The isometry group of a nondegenerate alternating form is transitive
on its nonzero vectors. -/
theorem exists_isometry_sending (hn : B.Nondegenerate) (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, (∀ a b, B (e a) (e b) = B a b) ∧ e x = y := by
  obtain ⟨z,hzx,hzy⟩ := common_nonorthogonal B hn x y hx hy
  have hyz : B y z ≠ 0 := by
    rw [← ha.neg_eq z y]
    exact neg_ne_zero.mpr hzy
  obtain ⟨e,he,hex⟩ := send_of_pair_ne_zero B ha x z hzx
  obtain ⟨f,hf,hfz⟩ := send_of_pair_ne_zero B ha z y hyz
  refine ⟨e.trans f,?_,?_⟩
  · intro a b
    change B (f (e a)) (f (e b)) = B a b
    rw [hf,he]
  · change f (e x) = y
    rw [hex,hfz]

end
end BinomialPowerSums.SymplecticVectorOrbit
