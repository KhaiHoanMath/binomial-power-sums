import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Extending a homomorphism through a quadratic compositum

Suppose two maps commute with the value of a square, and agree on
linear relations involving its chosen square root. Writing elements
of the compositum in the form χa+b gives an explicit extension. This
construction includes the case where χ was already in the field.
-/

namespace BinomialPowerSums.SeedGalois.QuadraticExtension

noncomputable section
set_option maxHeartbeats 500000
variable {F V : Type*} [Field F] [Field V] (f g : F →+* V) (χ : V)

def expr (a b : F) : V := χ * f a + f b

theorem expr_zero (b : F) : expr f χ 0 b = f b := by simp [expr]

theorem expr_one : expr f χ 1 0 = χ := by simp [expr]

theorem expr_add (a b c d : F) :
    expr f χ (a+c) (b+d) = expr f χ a b + expr f χ c d := by
  simp only [expr,map_add,mul_add]
  abel

theorem expr_sub (a b c d : F) :
    expr f χ (a-c) (b-d) = expr f χ a b - expr f χ c d := by
  simp only [expr,map_sub,mul_sub]
  abel

theorem expr_mul {z : F} (hz : f z = χ^2) (a b c d : F) :
    expr f χ (a*d+b*c) (z*a*c+b*d) = expr f χ a b * expr f χ c d := by
  simp only [expr,map_add,map_mul,hz]
  ring

theorem expr_inv {z : F} (hz : f z = χ^2) (a b : F) :
    ∃ c d, expr f χ c d = (expr f χ a b)⁻¹ := by
  by_cases h : expr f χ a b = 0
  · exact ⟨0,0,by simp [h,expr_zero]⟩
  by_cases hconj : expr f χ (-a) b = 0
  · have h2 : expr f χ a b = f (b+b) := by
      rw [← zero_add (expr f χ a b),← hconj,← expr_add,neg_add_cancel,expr_zero]
    exact ⟨0,(b+b)⁻¹,by rw [expr_zero,map_inv₀,h2]⟩
  let t := b^2 - z*a^2
  have ht : f t = expr f χ a b * expr f χ (-a) b := by
    simp only [t,expr,map_sub,map_mul,map_neg,map_pow,hz]
    ring
  refine ⟨-a/t,b/t,?_⟩
  rw [expr,map_div₀,map_div₀,← mul_div_assoc,← add_div,ht]
  change expr f χ (-a) b / _ = _
  field_simp

def compositum {z : F} (hz : f z = χ^2) : Subfield V where
  carrier := {x | ∃ a b : F, expr f χ a b = x}
  zero_mem' := ⟨0,0,(expr_zero f χ _).trans (map_zero _)⟩
  one_mem' := ⟨0,1,(expr_zero f χ _).trans (map_one _)⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_,_,expr_add f χ a b c d⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_,_,expr_mul f χ hz a b c d⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by simp [expr,add_comm]⟩
  inv_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact expr_inv f χ hz a b

theorem extension {z : F} (hz : f z = χ^2) (hg : g z = χ^2)
    (hrel : ∀ a b, expr f χ a b = 0 → expr g χ a b = 0) :
    ∃ S : Subfield V, (∀ a, f a ∈ S) ∧ χ ∈ S ∧
      ∃ φ : S →+* V, (∀ a (ha : f a ∈ S), φ ⟨f a,ha⟩ = g a) ∧
        ∀ hx : χ ∈ S, φ ⟨χ,hx⟩ = χ := by
  let S := compositum f χ hz
  have h (x : S) : ∃ a b : F, expr f χ a b = x.val := x.prop
  choose a b hab using h
  let u (x : S) := expr g χ (a x) (b x)
  have hu (x : S) (s t : F) (he : expr f χ s t = x.val) : u x = expr g χ s t := by
    apply sub_eq_zero.mp
    unfold u
    rw [← expr_sub]
    apply hrel
    rw [expr_sub,hab,he,sub_self]
  have hzero (x : S) (t : F) (ht : f t = x.val) : u x = g t := by
    rw [hu x 0 t ((expr_zero _ _ _).trans ht),expr_zero]
  let φ : S →+* V := {
    toFun := u
    map_zero' := (hzero _ _ (map_zero f)).trans (map_zero g)
    map_one' := (hzero _ _ (map_one f)).trans (map_one g)
    map_add' := by
      intro x y
      have hh : expr f χ (a x+a y) (b x+b y) = (x+y).val := by
        rw [expr_add,hab,hab]; rfl
      rw [hu _ _ _ hh,expr_add]
    map_mul' := by
      intro x y
      have hh : expr f χ (a x*b y+b x*a y) (z*a x*a y+b x*b y) = (x*y).val := by
        rw [expr_mul _ _ hz,hab,hab]; rfl
      rw [hu _ _ _ hh,expr_mul _ _ hg] }
  refine ⟨S,fun t => ⟨0,t,expr_zero _ _ _⟩,⟨1,0,expr_one _ _⟩,φ,?_,?_⟩
  · exact fun t _ => hzero _ t rfl
  · exact fun _ => (hu _ 1 0 (expr_one f χ)).trans (expr_one g χ)

end
end BinomialPowerSums.SeedGalois.QuadraticExtension
