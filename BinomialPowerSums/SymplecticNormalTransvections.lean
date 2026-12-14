import BinomialPowerSums.SymplecticTransvectionGeneration

/-!
# Normal subgroups containing a symplectic transvection flow

A subgroup normalized by every symplectic isometry and containing one
nonzero full transvection flow contains the whole symplectic group.
This is a direct consequence of the nonzero-vector orbit and elementary
transvection generation, over an arbitrary field.
-/

namespace BinomialPowerSums.SymplecticNormalTransvections

open SymplecticVectorOrbit SymplecticTransvectionClosure
noncomputable section

variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]
  (B : LinearMap.BilinForm C V) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (H : Subgroup (V ≃ₗ[C] V))

include ha hn in
/-- Normality under all isometries propagates one nonzero axis to every axis. -/
theorem all_axes_of_normal
    (hconj : ∀ e : V ≃ₗ[C] V, (∀ x y, B (e x) (e y) = B x y) →
      ∀ g ∈ H, e*g*e⁻¹ ∈ H)
    (v : V) (hv : v ≠ 0) (hflow : Axis B ha H v) (w : V) :
    Axis B ha H w := by
  by_cases hw : w = 0
  · rw [hw]
    exact zero_axis B ha H
  obtain ⟨e,he,hev⟩ := exists_isometry_sending B ha hn v w hv hw
  intro t
  rw [← hev,← conjugate_transvection B ha e he]
  exact hconj e he _ (hflow t)

include ha hn in
/-- One nonzero full transvection flow in a normal subgroup gives every
symplectic isometry, without an algebraic-group closure operation. -/
theorem isometry_mem_of_normal [FiniteDimensional C V]
    (hconj : ∀ e : V ≃ₗ[C] V, (∀ x y, B (e x) (e y) = B x y) →
      ∀ g ∈ H, e*g*e⁻¹ ∈ H)
    (v : V) (hv : v ≠ 0) (hflow : Axis B ha H v)
    (e : V ≃ₗ[C] V) (he : ∀ x y, B (e x) (e y) = B x y) : e ∈ H :=
  SymplecticTransvectionGeneration.isometry_mem B ha hn H
    (all_axes_of_normal B ha hn H hconj v hv hflow) e he

include ha hn in
/-- The same normal-flow argument gives the full nonzero-vector orbit. -/
theorem transitive_of_normal
    (hconj : ∀ e : V ≃ₗ[C] V, (∀ x y, B (e x) (e y) = B x y) →
      ∀ g ∈ H, e*g*e⁻¹ ∈ H)
    (v : V) (hv : v ≠ 0) (hflow : Axis B ha H v)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, e ∈ H ∧ e x = y :=
  transitive_of_all_axes B ha H hn
    (all_axes_of_normal B ha hn H hconj v hv hflow) x y hx hy

end
end BinomialPowerSums.SymplecticNormalTransvections
