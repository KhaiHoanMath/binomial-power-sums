import BinomialPowerSums.SymplecticTransvectionClosure
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Isometries with one-dimensional variation

Let the image of `g - 1` be the line spanned by `v`. Invariance of
the pairing forces its coefficient functional to be a nonzero multiple
of `B v`, even before any symmetry of the form is given. The line is
either isotropic and fixed, or anisotropic and negated. These alternatives
give the transvection and reflection formulas respectively.
-/

namespace BinomialPowerSums.SeedJordanVariation

open SymplecticVectorOrbit
noncomputable section
set_option maxHeartbeats 500000

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V)

/-- A rank-one formula with the specified axis, for an arbitrary
nondegenerate bilinear form. -/
theorem rank_one (hn : B.Nondegenerate) (g : V ≃ₗ[ℂ] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hne : g ≠ 1) (v : V) (hv : v ≠ 0)
    (hline : ∀ x, ∃ c : ℂ, g x - x = c • v) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ x, g x = x + (t * B v x) • v := by
  obtain ⟨y,hy⟩ : ∃ y, g y ≠ y := by
    by_contra! he
    exact hne (LinearEquiv.ext he)
  obtain ⟨d,hd⟩ := hline y
  have hd0 : d ≠ 0 := by
    intro h
    rw [h,zero_smul] at hd
    exact hy (sub_eq_zero.mp hd)
  have relation (x : V) (c : ℂ) (hc : g x - x = c • v) :
      c * B (g y) v = -(d * B v x) := by
    have he := hg y x
    have hgy : B (g y) x = d * B v x + B y x := by
      rw [sub_eq_iff_eq_add.mp hd, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
    rw [sub_eq_iff_eq_add.mp hc, map_add, map_smul, smul_eq_mul, hgy] at he
    linear_combination he
  have hz : B (g y) v ≠ 0 := by
    intro h
    apply hv
    apply hn.1
    intro x
    obtain ⟨c,hc⟩ := hline x
    have he := relation x c hc
    rw [h,mul_zero,eq_comm,neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hd0
  refine ⟨-d / B (g y) v, div_ne_zero (neg_ne_zero.mpr hd0) hz, fun x => ?_⟩
  obtain ⟨c,hc⟩ := hline x
  have hcoeff : -d / B (g y) v * B v x = c := by
    rw [div_mul_eq_mul_div, div_eq_iff hz, relation x c hc, neg_mul]
  rw [hcoeff, add_comm, ← sub_eq_iff_eq_add, hc]

/-- The transvection formula in the alternating case, with a nonzero
parameter and a nonzero axis. -/
theorem alternating (ha : B.IsAlt) (hn : B.Nondegenerate) (g : V ≃ₗ[ℂ] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hne : g ≠ 1) (hline : ∃ v : V, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v) :
    ∃ v : V, v ≠ 0 ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ x, g x = x + (t * B v x) • v := by
  obtain ⟨v,hv,hv'⟩ := hline
  obtain ⟨t,ht,he⟩ := rank_one B hn g hg hne v hv hv'
  have hg' : g = transvection B ha v t := LinearEquiv.ext he
  exact ⟨v,hv,t,ht,fun x => by rw [hg',transvection_apply]⟩

/-- The transpose relation on the variation line follows from
invariance. It also specifies the eigenvalue on that line. -/
theorem transpose_line (hn : B.Nondegenerate) (g : V ≃ₗ[ℂ] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    {v : V} (hv : v ≠ 0) {t : ℂ} (ht : t ≠ 0)
    (he : ∀ x, g x = x + (t * B v x) • v) (x : V) :
    B x v = -(1+t*B v v) * B v x := by
  obtain ⟨y,hy⟩ : ∃ y, B v y ≠ 0 := by
    by_contra! h
    exact hv (hn.1 v h)
  have h := hg x y
  rw [he, he] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero ht hy)
  linear_combination h

/-- Without assuming a symmetry type, the isotropic case fixes the
line and the nonisotropic case negates it. -/
theorem dichotomy (hn : B.Nondegenerate) (g : V ≃ₗ[ℂ] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hne : g ≠ 1) (hline : ∃ v : V, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v) :
    ∃ v : V, v ≠ 0 ∧
      ((B v v = 0 ∧ g v = v ∧ (∀ x, B x v = -B v x) ∧
        (∃ t : ℂ, t ≠ 0 ∧ ∀ x, g x = x + (t * B v x) • v) ∧
        ∀ x, g (g x - x) = g x - x) ∨
       (B v v ≠ 0 ∧ g v = -v ∧ (∀ x, B x v = B v x) ∧
        (∀ x, g x = x - (2 * B v x / B v v) • v) ∧ g^2 = 1)) := by
  obtain ⟨v,hv,hv'⟩ := hline
  obtain ⟨t,ht,he⟩ := rank_one B hn g hg hne v hv hv'
  have hpair := transpose_line B hn g hg hv ht he
  refine ⟨v,hv,?_⟩
  by_cases hz : B v v = 0
  · left
    have hgv : g v = v := by rw [he,hz,mul_zero,zero_smul,add_zero]
    refine ⟨hz,hgv,fun x => ?_,⟨t,ht,he⟩,fun x => ?_⟩
    · rw [hpair,hz,mul_zero,add_zero,neg_one_mul]
    · obtain ⟨c,hc⟩ := hv' x
      rw [hc,map_smul,hgv]
  · right
    have hvv : t * B v v = -2 := by
      apply mul_right_cancel₀ hz
      linear_combination hpair v
    have hgv : g v = -v := by
      rw [he,hvv,neg_smul,two_smul]
      abel
    refine ⟨hz,hgv,fun x => ?_,fun x => ?_,?_⟩
    · rw [hpair,hvv]
      ring
    · have hcoeff : t * B v x = -(2 * B v x / B v v) := by
        rw [← neg_div, eq_div_iff hz, mul_right_comm, hvv, neg_mul]
      rw [he,hcoeff,neg_smul,sub_eq_add_neg]
    · rw [pow_two]
      apply LinearEquiv.ext
      intro x
      change g (g x) = x
      obtain ⟨c,hc⟩ := hv' x
      have h := congrArg g hc
      rw [map_sub,map_smul,hgv,smul_neg,← hc] at h
      rw [neg_sub] at h
      exact sub_left_inj.mp h

/-- The orthogonal alternative gives precisely the reflection in the
hyperplane perpendicular to the variation axis. -/
theorem symmetric (hs : B.IsSymm) (hn : B.Nondegenerate) (g : V ≃ₗ[ℂ] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hne : g ≠ 1) (hline : ∃ v : V, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v) :
    ∃ v : V, B v v ≠ 0 ∧ g v = -v ∧
      (∀ x, g x = x - (2 * B v x / B v v) • v) ∧ g^2 = 1 := by
  obtain ⟨v,hv,htrans|href⟩ := dichotomy B hn g hg hne hline
  · exfalso
    apply hv
    apply hn.1
    intro x
    have he := htrans.2.2.1 x
    rw [hs.eq x v] at he
    linear_combination he / 2
  · exact ⟨v,href.1,href.2.1,href.2.2.2⟩

end
end BinomialPowerSums.SeedJordanVariation
