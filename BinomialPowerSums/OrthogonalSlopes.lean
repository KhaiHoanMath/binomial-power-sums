import BinomialPowerSums.OrthogonalMirror

/-!
# Two reflections and a projective line

For normals x and y of equal nonzero norm, put a = 2 B(y,x)/B(y,y).
The slopes available in both orientations are stable under
t ↦ −1/(a+t). If ‖a‖ ≥ 2 this transformation maps the open unit disk
into itself and omits zero there. Hence the slopes are infinite.
-/

namespace BinomialPowerSums.OrthogonalClosure

open Module Polynomial UnipotentOrbit
noncomputable section
set_option maxHeartbeats 550000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (G : Subgroup (V ≃ₗ[ℂ] V))

private theorem large {a t : ℂ} (ha : 2 ≤ ‖a‖) (ht : ‖t‖ < 1) :
    1 < ‖a+t‖ := by
  have h := norm_sub_le (a+t) t
  rw [add_sub_cancel_right] at h
  linarith

private theorem infinite_slopes {a : ℂ} (ha : 2 ≤ ‖a‖) (S : Set ℂ)
    (h0 : 0 ∈ S) (hstep : ∀ t ∈ S, a+t ≠ 0 → -(a+t)⁻¹ ∈ S) : S.Infinite := by
  intro hf
  let T := {t ∈ S | ‖t‖ < 1}
  let f (t : ℂ) := -(a+t)⁻¹
  have ht : T.Finite := hf.subset fun _ h => h.1
  have hi : Set.InjOn f T := by
    intro s _ t _ he
    exact add_left_cancel (inv_injective (neg_injective he))
  have hn (t : ℂ) (ht : t ∈ T) : a+t ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (large ha ht.2))
  have hm : Set.MapsTo f T T := by
    intro t ht
    refine ⟨hstep t ht.1 (hn _ ht),?_⟩
    rw [show f t = -(a+t)⁻¹ from rfl,norm_neg,norm_inv]
    exact inv_lt_one_of_one_lt₀ (large ha ht.2)
  have hsur := ((ht.injOn_iff_bijOn_of_mapsTo hm).mp hi).surjOn
  obtain ⟨t,ht,he⟩ := hsur (show 0 ∈ T from ⟨h0,by simp⟩)
  exact (neg_ne_zero.mpr (inv_ne_zero (hn t ht))) he

private theorem swap (hp : Preserved B G) {x y : V} (hy : Axis B G y)
    (hn : B y y ≠ 0) {a t : ℂ} (ha : 2 * B y x / B y y = a) (ht : a+t ≠ 0)
    (h : Axis B G (x+t • y)) : Axis B G (y + (-(a+t)⁻¹) • x) := by
  have hu := conjugate B G hp h (mirror B y) hy
  have he : mirror B y (x + t • y) = x - (a+t) • y := by
    rw [mirror_apply,map_add,map_smul,smul_eq_mul,add_sub_assoc,← sub_smul]
    have heq : t - 2 * (B y x + t * B y y) / B y y = -(a+t) := by
      rw [← ha]
      field_simp
      ring
    rw [heq,neg_smul,← sub_eq_add_neg]
  rw [he] at hu
  have hs := scale B G hu (-(a+t)⁻¹)
  rwa [smul_sub,smul_smul,neg_mul,inv_mul_cancel₀ ht,neg_one_smul,
    sub_neg_eq_add,add_comm] at hs

theorem dihedral (hs : B.IsSymm) (hp : Preserved B G) (hc : ClosedAxes B G)
    {x y : V} (hx : Axis B G x) (hy : Axis B G y)
    (hn : B x x ≠ 0) (hq : B y y = B x x) (ha : 2 ≤ ‖2 * B x y / B x x‖) :
    Line B G x y := by
  apply full_line B G hc
  let S := {t : ℂ | Axis B G (x + t • y) ∧ Axis B G (y + t • x)}
  refine (infinite_slopes ha S ?_ ?_).mono (fun _ ht => ht.1)
  · simp [S,hx,hy]
  intro t ht hne
  exact ⟨swap B G hp hx hn rfl hne ht.2,
    swap B G hp hy (hq.trans_ne hn) (by rw [hs.eq y x,hq]) hne ht.1⟩

end
end BinomialPowerSums.OrthogonalClosure
