import BinomialPowerSums.SeedGaloisInterpolationField

/-!
# Specialization of rational families of involutions

Suppose a generating family has prescribed images along infinitely
many field automorphisms. If those images vary rationally, every
relation persists at a regular specialization. An involution on
generators therefore extends to a field automorphism.
-/

namespace BinomialPowerSums.OrthogonalClosure.Specialization

open Polynomial
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option maxHeartbeats 550000

variable {K F ι : Type} [Field K] [Field F] [Algebra K F]
  {α : ι → F} {s : F} {σ : ι → F ≃ₐ[K] F}

/-- The relation is written with denominators cleared. Only the target
parameter must be a regular point of the chosen rational expression. -/
def Special (α : ι → F) (σ : ι → F ≃ₐ[K] F) (s x y : F) : Prop :=
  ∃ p q : F[X], q.eval s ≠ 0 ∧ p.eval s = y * q.eval s ∧
    ∀ i, p.eval (α i) = σ i x * q.eval (α i)

variable {x y z w : F}

theorem Special.unique (h : Special α σ s x y) (g : Special α σ s x z)
    (ha : (Set.range α).Infinite) : y = z := by
  obtain ⟨p,q,hq,hy,hp⟩ := h
  obtain ⟨r,t,ht,hz,hr⟩ := g
  have he : p*t = r*q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ha.mono
    rintro _ ⟨i,rfl⟩
    change (p*t).eval (α i) = (r*q).eval (α i)
    rw [eval_mul,eval_mul,hp,hr]
    ring
  have eq := congrArg (Polynomial.eval s) he
  rw [eval_mul,eval_mul,hy,hz] at eq
  apply mul_right_cancel₀ (mul_ne_zero hq ht)
  rw [← mul_assoc,eq,mul_right_comm,mul_assoc]

theorem special_base (a : K) : Special α σ s (algebraMap K F a) (algebraMap K F a) :=
  ⟨C (algebraMap K F a),1,by simp,by simp,fun i => by simp⟩

theorem Special.add (h : Special α σ s x y) (g : Special α σ s z w) :
    Special α σ s (x+z) (y+w) := by
  obtain ⟨p,q,hq,hy,hp⟩ := h
  obtain ⟨r,t,ht,hw,hr⟩ := g
  refine ⟨p*t+r*q,q*t,by rw [eval_mul]; exact mul_ne_zero hq ht,?_,fun i => ?_⟩
  · simp only [eval_add,eval_mul,hy,hw]; ring
  · simp only [eval_add,eval_mul,hp,hr,map_add]; ring

theorem Special.mul (h : Special α σ s x y) (g : Special α σ s z w) :
    Special α σ s (x*z) (y*w) := by
  obtain ⟨p,q,hq,hy,hp⟩ := h
  obtain ⟨r,t,ht,hw,hr⟩ := g
  refine ⟨p*r,q*t,by rw [eval_mul]; exact mul_ne_zero hq ht,?_,fun i => ?_⟩
  · simp only [eval_mul,hy,hw]; ring
  · simp only [eval_mul,hp,hr,map_mul]; ring


theorem Special.inv (h : Special α σ s x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    Special α σ s x⁻¹ y⁻¹ := by
  obtain ⟨p,q,hq,he,hp⟩ := h
  refine ⟨q,p,by rw [he]; exact mul_ne_zero hy hq,?_,fun i => ?_⟩
  · rw [he,inv_mul_cancel_left₀ hy]
  · rw [hp,map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero_iff _ (σ i).injective).mpr hx)]

/-- Rationally specified images, reversible on a set of field generators. -/
structure Data (α : ι → F) (σ : ι → F ≃ₐ[K] F) (s : F) (S : Set F) : Prop where
  infinite : (Set.range α).Infinite
  generates : IntermediateField.adjoin K S = ⊤
  paired : ∀ x ∈ S, ∃ y, Special α σ s x y ∧ Special α σ s y x

variable {S : Set F}

theorem special_zero : Special α σ s 0 0 := by
  simpa using (special_base (α := α) (σ := σ) (s := s) (0:K))

theorem special_one : Special α σ s 1 1 := by
  simpa using (special_base (α := α) (σ := σ) (s := s) (1:K))

namespace Data

variable (h : Data α σ s S)

include h in
theorem all (x : F) : ∃ y, Special α σ s x y ∧ Special α σ s y x := by
  have hx : x ∈ IntermediateField.adjoin K S := by rw [h.generates]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact h.paired a ha
  | algebraMap a => exact ⟨_,special_base _,special_base _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,h₁,h₂⟩ := hx
    obtain ⟨b,h₃,h₄⟩ := hy
    exact ⟨_,h₁.add h₃,h₂.add h₄⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,h₁,h₂⟩ := hx
    obtain ⟨b,h₃,h₄⟩ := hy
    exact ⟨_,h₁.mul h₃,h₂.mul h₄⟩
  | inv x _ hx =>
    obtain ⟨y,h₁,h₂⟩ := hx
    by_cases hx0 : x = 0
    · rw [hx0,inv_zero]
      exact ⟨_,special_zero,special_zero⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hx0 (h₂.unique special_zero h.infinite)
    exact ⟨_,h₁.inv hx0 hy0,h₂.inv hy0 hx0⟩

def image (h : Data α σ s S) (x : F) : F := (h.all x).choose

theorem spec (h : Data α σ s S) (x : F) : Special α σ s x (h.image x) :=
  (h.all x).choose_spec.1

theorem invol (h : Data α σ s S) : Function.Involutive h.image :=
  fun x => (h.spec _).unique (h.all x).choose_spec.2 h.infinite

def lift (h : Data α σ s S) : F ≃ₐ[K] F where
  toFun := h.image
  invFun := h.image
  left_inv := h.invol
  right_inv := h.invol
  map_mul' a b := (h.spec _).unique ((h.spec a).mul (h.spec b)) h.infinite
  map_add' a b := (h.spec _).unique ((h.spec a).add (h.spec b)) h.infinite
  commutes' a := (h.spec _).unique (special_base a) h.infinite

theorem lift_eq (h : Data α σ s S) (he : Special α σ s x y) : h.lift x = y :=
  (h.spec x).unique he h.infinite

end Data

end
end BinomialPowerSums.OrthogonalClosure.Specialization
