import BinomialPowerSums.SeedGaloisAction
import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation of automorphisms with square-zero variation

If every generator x has (σ − 1)²x = 0 then the integer iterates on that
generator are x + n(σx − x). The orbit of every polynomial expression
is therefore polynomial in n. Specialization at an arbitrary parameter
in the base gives a well-defined action on the generated algebra.
-/

namespace BinomialPowerSums.SeedGalois.Interpolation

open Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  (σ : F ≃ₐ[K] F) (s : Set F)

/-- The generators have affine orbits and their images remain in the algebra. -/
structure Affine : Prop where
  step : ∀ x ∈ s, σ (σ x - x) = σ x - x
  stable : ∀ x ∈ s, σ x ∈ Algebra.adjoin K s

variable {σ s} (h : Affine σ s)

def Orbit (σ : F ≃ₐ[K] F) (x : F) (p : F[X]) : Prop :=
  ∀ n : ℕ, p.eval (n : F) = (σ^n) x

theorem Orbit.unique [CharZero F] {p q : F[X]} {x : F}
    (hp : Orbit σ x p) (hq : Orbit σ x q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := F))).mono
  rintro _ ⟨n,rfl⟩
  exact (hp n).trans (hq n).symm

theorem Orbit.line {x : F} (hx : σ (σ x - x) = σ x - x) :
    Orbit σ x (C x + X * C (σ x - x)) := by
  intro n
  simp only [eval_add,eval_mul,eval_X,eval_C]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change _ = σ ((σ^n) x)
    rw [← ih,map_add,map_mul,map_natCast,hx,Nat.cast_succ]
    ring

include h in
theorem exists_orbit (x : F) (hx : x ∈ Algebra.adjoin K s) :
    ∃ p : F[X], Orbit σ x p := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨_,Orbit.line (h.step x hx)⟩
  | algebraMap a => exact ⟨C _,fun n => by rw [eval_C,(σ^n).commutes]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p+q,fun n => by rw [eval_add,hp n,hq n,map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p*q,fun n => by rw [eval_mul,hp n,hq n,map_mul]⟩

namespace Affine

variable [CharZero F]

def orbitPoly (h : Affine σ s) (x : Algebra.adjoin K s) : F[X] :=
  (exists_orbit h x x.prop).choose

omit [CharZero F] in
theorem orbit_spec (h : Affine σ s) (x : Algebra.adjoin K s) :
    Orbit σ x (h.orbitPoly x) := (exists_orbit h x x.prop).choose_spec

/-- Evaluate the orbit polynomial at a scalar in K. -/
def specialize (h : Affine σ s) (t : K) : Algebra.adjoin K s →ₐ[K] F where
  toFun x := (h.orbitPoly x).eval (algebraMap K F t)
  map_zero' := by
    have hz : Orbit σ (0:F) 0 := fun n => by rw [eval_zero,map_zero]
    rw [(h.orbit_spec 0).unique hz,eval_zero]
  map_one' := by
    have ho : Orbit σ (1:F) 1 := fun n => by rw [eval_one,map_one]
    rw [(h.orbit_spec 1).unique ho,eval_one]
  map_add' x y := by
    have ha : Orbit σ ((x:F)+y) (h.orbitPoly x + h.orbitPoly y) := fun n => by
      rw [eval_add,h.orbit_spec x n,h.orbit_spec y n,map_add]
    rw [(h.orbit_spec (x+y)).unique ha,eval_add]
  map_mul' x y := by
    have hm : Orbit σ ((x:F)*y) (h.orbitPoly x * h.orbitPoly y) := fun n => by
      rw [eval_mul,h.orbit_spec x n,h.orbit_spec y n,map_mul]
    rw [(h.orbit_spec (x*y)).unique hm,eval_mul]
  commutes' a := by
    have hc : Orbit σ (algebraMap K F a) (C (algebraMap K F a)) := fun n => by
      rw [eval_C,(σ^n).commutes]
    rw [(h.orbit_spec (algebraMap K _ a)).unique hc,eval_C]

theorem specialize_line (h : Affine σ s) (t : K) (x : Algebra.adjoin K s)
    (hx : σ (σ x - x) = σ x - x) :
    h.specialize t x = (x:F) + algebraMap K F t * (σ x - x) := by
  change (h.orbitPoly x).eval _ = _
  rw [(h.orbit_spec x).unique (Orbit.line hx),eval_add,eval_C,eval_mul,eval_X,eval_C]

theorem specialize_mem (h : Affine σ s) (t : K) (x : Algebra.adjoin K s) :
    h.specialize t x ∈ Algebra.adjoin K s := by
  let A := Algebra.adjoin K s
  obtain ⟨x,hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [h.specialize_line _ _ (h.step x hx)]
    exact A.add_mem (Algebra.subset_adjoin hx)
      (A.mul_mem (A.algebraMap_mem _) (A.sub_mem (h.stable x hx) (Algebra.subset_adjoin hx)))
  | algebraMap a =>
    change h.specialize t (algebraMap K A a) ∈ A
    rw [AlgHom.commutes]
    exact A.algebraMap_mem _
  | add x y mx my hx hy =>
    change h.specialize t (⟨x,mx⟩ + ⟨y,my⟩) ∈ A
    rw [map_add]
    exact A.add_mem hx hy
  | mul x y mx my hx hy =>
    change h.specialize t (⟨x,mx⟩ * ⟨y,my⟩) ∈ A
    rw [map_mul]
    exact A.mul_mem hx hy

def shift (h : Affine σ s) (t : K) : Algebra.adjoin K s →ₐ[K] Algebra.adjoin K s :=
  (h.specialize t).codRestrict _ (h.specialize_mem t)

theorem shift_line (h : Affine σ s) (t : K) (x : Algebra.adjoin K s)
    (hx : σ (σ x - x) = σ x - x) :
    (h.shift t x : F) = (x:F) + algebraMap K F t * (σ x - x) :=
  h.specialize_line t x hx

theorem inverse (h : Affine σ s) (t : K) :
    Function.LeftInverse (h.shift (-t)) (h.shift t) := by
  have he : (h.shift (-t)).comp (h.shift t) = AlgHom.id K (Algebra.adjoin K s) := by
    apply AlgHom.adjoin_ext
    intro x hx
    let y : Algebra.adjoin K s := ⟨x,Algebra.subset_adjoin hx⟩
    have hd : σ (σ (h.shift t y) - h.shift t y) = σ (h.shift t y) - h.shift t y := by
      rw [h.shift_line t y (h.step _ hx),map_add,map_mul,σ.commutes,h.step _ hx,
        add_sub_add_right_eq_sub,h.step _ hx]
    apply Subtype.ext
    change (h.shift (-t) (h.shift t y) : F) = y
    rw [h.shift_line _ _ hd,h.shift_line _ _ (h.step x hx),map_add σ,map_mul σ,
      σ.commutes,h.step _ hx,map_neg]
    ring
  exact fun x => DFunLike.congr_fun he x

def equivalence (h : Affine σ s) (t : K) : Algebra.adjoin K s ≃ₐ[K] Algebra.adjoin K s :=
  { h.shift t with
    invFun := h.shift (-t)
    left_inv := h.inverse t
    right_inv := by
      have hi := h.inverse (-t)
      rw [neg_neg] at hi
      exact hi }

end Affine
end
end BinomialPowerSums.SeedGalois.Interpolation
