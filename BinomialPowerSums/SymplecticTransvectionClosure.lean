import BinomialPowerSums.SymplecticVectorOrbit
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Closing a family of symplectic transvection axes

A group containing every parameter of a transvection also contains all
parameters on every conjugate axis. If its axes span the space and can
avoid any three specified nonzero orthogonality hyperplanes, those axes
form the whole space. The resulting group is transitive on nonzero
vectors. This is an elementary orbit criterion; it does not assume an
algebraic-group classification theorem.
-/

namespace BinomialPowerSums.SymplecticTransvectionClosure

open SymplecticVectorOrbit
noncomputable section
variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]
  (B : LinearMap.BilinForm C V) (ha : B.IsAlt)
  (G : Subgroup (V ≃ₗ[C] V))

/-- An axis is available when every transvection parameter occurs in the group. -/
def Axis (v : V) : Prop := ∀ t : C, transvection B ha v t ∈ G

theorem zero_axis : Axis B ha G 0 := by
  intro t
  have he : transvection B ha (0 : V) t = 1 := by
    ext x
    simp [transvection_apply]
  rw [he]
  exact G.one_mem

theorem smul_axis {v : V} (hv : Axis B ha G v) (c : C) : Axis B ha G (c • v) := by
  intro t
  have he : transvection B ha (c • v) t = transvection B ha v (t*c*c) := by
    ext x
    simp only [transvection_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]
    congr 1
    congr 1
    ring
  rw [he]
  exact hv _

theorem conjugate_transvection (e : V ≃ₗ[C] V)
    (he : ∀ x y, B (e x) (e y) = B x y) (v : V) (t : C) :
    e * transvection B ha v t * e⁻¹ = transvection B ha (e v) t := by
  ext x
  change e (transvection B ha v t (e.symm x)) = transvection B ha (e v) t x
  rw [transvection_apply,transvection_apply,map_add,map_smul,e.apply_symm_apply]
  have hp := he v (e.symm x)
  rw [e.apply_symm_apply] at hp
  rw [hp]

theorem conjugate_axis (e : V ≃ₗ[C] V) (heG : e ∈ G)
    (he : ∀ x y, B (e x) (e y) = B x y) {v : V}
    (hv : Axis B ha G v) : Axis B ha G (e v) := by
  intro t
  rw [← conjugate_transvection B ha e he]
  exact G.mul_mem (G.mul_mem heG (hv t)) (G.inv_mem heG)

theorem add_axis_of_pair_ne_zero {x y : V}
    (hx : Axis B ha G x) (hy : Axis B ha G y) (hxy : B y x ≠ 0) :
    Axis B ha G (x+y) := by
  let e := transvection B ha y (B y x)⁻¹
  have he : e x = x+y := by
    rw [transvection_apply,inv_mul_cancel₀ hxy,one_smul]
  rw [← he]
  exact conjugate_axis B ha G e (hy _) (transvection_preserves B ha y _) hx

/-- A supply of axes avoiding three prescribed nonzero orthogonality hyperplanes. -/
def AvoidsThreeHyperplanes : Prop :=
  ∀ x y z : V, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    ∃ a : V, Axis B ha G a ∧ B a x ≠ 0 ∧ B a y ≠ 0 ∧ B a z ≠ 0

theorem add_axis (hs : AvoidsThreeHyperplanes B ha G)
    {x y : V} (hx : Axis B ha G x) (hy : Axis B ha G y) : Axis B ha G (x+y) := by
  by_cases hx0 : x = 0
  · simpa only [hx0,zero_add] using hy
  by_cases hy0 : y = 0
  · simpa only [hy0,add_zero] using hx
  by_cases hsum : x+y = 0
  · rw [hsum]
    exact zero_axis B ha G
  by_cases hxy : B y x = 0
  · obtain ⟨z,hz,hzx,hzy,hzsum⟩ := hs x y (x+y) hx0 hy0 hsum
    have hxz := add_axis_of_pair_ne_zero B ha G hx hz hzx
    have hnegz := smul_axis B ha G hz (-1)
    have hny : B (-z) y ≠ 0 := by
      simpa only [map_neg,LinearMap.neg_apply,neg_ne_zero] using hzy
    have hyz : Axis B ha G (y-z) := by
      simpa only [neg_one_smul,sub_eq_add_neg] using
        add_axis_of_pair_ne_zero B ha G hy hnegz (by simpa only [neg_one_smul] using hny)
    have hp : B (y-z) (x+z) ≠ 0 := by
      have he : B (y-z) (x+z) = -B z (x+y) := by
        simp only [map_sub,map_add,LinearMap.sub_apply,hxy,ha z]
        rw [← ha.neg_eq z y]
        ring
      rw [he]
      exact neg_ne_zero.mpr hzsum
    have h := add_axis_of_pair_ne_zero B ha G hxz hyz hp
    convert h using 1
    abel
  · exact add_axis_of_pair_ne_zero B ha G hx hy hxy

/-- The axis family is a linear subspace once the three-hyperplane
avoidance condition has been proved. -/
def axisSubmodule (hs : AvoidsThreeHyperplanes B ha G) : Submodule C V where
  carrier := {v | Axis B ha G v}
  zero_mem' := zero_axis B ha G
  add_mem' := add_axis B ha G hs
  smul_mem' c _ hv := smul_axis B ha G hv c

theorem all_axes_of_span (hs : AvoidsThreeHyperplanes B ha G)
    (hspan : Submodule.span C {v | Axis B ha G v} = ⊤) (v : V) : Axis B ha G v := by
  have hle : Submodule.span C {v | Axis B ha G v} ≤ axisSubmodule B ha G hs :=
    Submodule.span_le.mpr fun _ hv => hv
  rw [hspan] at hle
  exact hle Submodule.mem_top

/-- In finite dimension, the hyperplane-avoidance supply itself forces
the axis subspace to be the whole nondegenerate symplectic space. -/
theorem all_axes_of_avoidance [FiniteDimensional C V] (hn : B.Nondegenerate)
    (hs : AvoidsThreeHyperplanes B ha G) (v : V) : Axis B ha G v := by
  let S := axisSubmodule B ha G hs
  have ho : B.orthogonal S = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hne
    obtain ⟨a,haA,hax,_,_⟩ := hs x x x hne hne hne
    exact hax (hx a haA)
  have ht : S = ⊤ := by
    rw [← B.orthogonal_orthogonal hn ha.isRefl S,ho,B.orthogonal_bot]
  have hv : v ∈ S := by rw [ht]; trivial
  exact hv

private theorem send_of_pair_ne_zero_in_group (hall : ∀ v : V, Axis B ha G v)
    (x y : V) (h : B y x ≠ 0) : ∃ e : V ≃ₗ[C] V, e ∈ G ∧ e x = y := by
  have hd : B (y-x) x ≠ 0 := by simpa [map_sub,ha x] using h
  refine ⟨transvection B ha (y-x) (B (y-x) x)⁻¹,hall _ _,?_⟩
  rw [transvection_apply,inv_mul_cancel₀ hd,one_smul]
  abel

/-- Having all symplectic transvections gives a full nonzero vector orbit. -/
theorem transitive_of_all_axes (hn : B.Nondegenerate)
    (hall : ∀ v : V, Axis B ha G v) (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, e ∈ G ∧ e x = y := by
  obtain ⟨z,hzx,hzy⟩ := common_nonorthogonal B hn x y hx hy
  have hyz : B y z ≠ 0 := by rw [← ha.neg_eq z y]; exact neg_ne_zero.mpr hzy
  obtain ⟨e,he,hex⟩ := send_of_pair_ne_zero_in_group B ha G hall x z hzx
  obtain ⟨f,hf,hfz⟩ := send_of_pair_ne_zero_in_group B ha G hall z y hyz
  exact ⟨f*e,G.mul_mem hf he,by change f (e x) = y; rw [hex,hfz]⟩

theorem transitive_of_span_and_avoidance (hn : B.Nondegenerate)
    (hs : AvoidsThreeHyperplanes B ha G)
    (hspan : Submodule.span C {v | Axis B ha G v} = ⊤)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, e ∈ G ∧ e x = y :=
  transitive_of_all_axes B ha G hn (all_axes_of_span B ha G hs hspan) x y hx hy

theorem transitive_of_avoidance [FiniteDimensional C V] (hn : B.Nondegenerate)
    (hs : AvoidsThreeHyperplanes B ha G)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, e ∈ G ∧ e x = y :=
  transitive_of_all_axes B ha G hn (all_axes_of_avoidance B ha G hn hs) x y hx hy

end
end BinomialPowerSums.SymplecticTransvectionClosure
