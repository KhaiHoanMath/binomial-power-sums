module

public import BinomialPowerSums.SeedOrthogonalThreeContinuation
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Opposite root groups from irreducibility in dimension three

An irreducible subgroup of the split complex orthogonal group containing
one whole unipotent root group contains the opposite root group. The proof
moves its fixed isotropic axis, normalizes the image by an available upper
unipotent, and checks the resulting conjugation by matrix entries.
-/

@[expose] public section
namespace BinomialPowerSums.OrthogonalThreeOppositeRoot

open Matrix SeedOrthogonalThreeContinuation
noncomputable section
set_option maxHeartbeats 400000

abbrev Vector3 := Fin 3 → ℂ

/-- Irreducibility of the actual matrix action, expressed by invariant subspaces. -/
def Irreducible (S : Subgroup Matrix3ˣ) : Prop :=
  ∀ W : Submodule ℂ Vector3,
    (∀ g : Matrix3ˣ, g ∈ S → ∀ v ∈ W, (g : Matrix3).mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- An irreducible orthogonal subgroup moves the first isotropic axis
outside its orthogonal coordinate plane. -/
theorem exists_moving_first_axis (S : Subgroup Matrix3ˣ)
    (hS : ∀ g : Matrix3ˣ, g ∈ S → (g : Matrix3).transpose * gram * (g : Matrix3) = gram)
    (hI : Irreducible S) : ∃ g : Matrix3ˣ, g ∈ S ∧ (g : Matrix3) 2 0 ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  let e : Vector3 := Pi.single 0 1
  let W : Submodule ℂ Vector3 := Submodule.span ℂ {e}
  have hw : ∀ g : Matrix3ˣ, g ∈ S → ∀ v ∈ W, (g : Matrix3).mulVec v ∈ W := by
    intro g hg v hv
    have h20 : (g : Matrix3) 2 0 = 0 := hn g hg
    have h10 : (g : Matrix3) 1 0 = 0 := by
      have h := first_column_isotropic (hS g hg)
      simp only [h20,mul_zero,zero_sub,neg_eq_zero] at h
      exact sq_eq_zero_iff.mp h
    have he : (g : Matrix3).mulVec e = (g : Matrix3) 0 0 • e := by
      ext i
      fin_cases i <;> simp [e,Matrix.col_apply,h10,h20]
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [Matrix.mulVec_smul,he]
    exact W.smul_mem c (W.smul_mem _ (Submodule.mem_span_singleton_self e))
  have hb : W ≠ ⊥ := by
    intro h
    have he : e = 0 := Submodule.span_singleton_eq_bot.mp h
    have hz := congrFun he 0
    norm_num [e] at hz
  have ht : W ≠ ⊤ := by
    intro h
    have hm : (Pi.single (2 : Fin 3) (1 : ℂ)) ∈ W := by rw [h]; trivial
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have hz := congrFun hc 2
    norm_num [e,Pi.smul_apply,Pi.single_apply] at hz
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [if_neg h20] at hz
    exact zero_ne_one hz
  rcases hI W hw with h | h
  · exact hb h
  · exact ht h

/-- An isometry exchanging the two isotropic coordinate axes conjugates
the upper root group to the lower one with a nonzero parameter scale. -/
theorem intertwines_opposite_roots (A : Matrix3)
    (hA : A.transpose * gram * A = gram)
    (h00 : A 0 0 = 0) (h10 : A 1 0 = 0) (hc : A 2 0 ≠ 0) :
    ∃ q : ℂ, q ≠ 0 ∧ ∀ t : ℂ, A * upper t = lower (q*t) * A := by
  have h01 : A 0 1 = 0 := by
    have h : A 2 0 * A 0 1 = 0 := by
      simpa [h00,h10,gram] using pair_columns hA 0 1
    exact (mul_eq_zero.mp h).resolve_left hc
  have hca : A 2 0 * A 0 2 = 1 := by
    simpa [h00,h10,gram] using pair_columns hA 0 2
  have hd : (A 1 1)^2 = 1 := by
    have h := pair_columns hA 1 1
    simp [h01,gram] at h
    simpa only [pow_two] using h
  have hd0 : A 1 1 ≠ 0 := by
    intro hz
    simp [hz] at hd
  have he : A 2 1 = A 2 0*A 1 1*A 1 2 := by
    have h := pair_columns hA 1 2
    simp [h01,gram] at h
    linear_combination A 2 0*h-A 2 1*hca
  let q : ℂ := A 2 0*A 1 1
  have hqa : q*A 0 2 = A 1 1 := by
    dsimp [q]
    linear_combination A 1 1*hca
  have hqd : q*A 1 1 = A 2 0 := by
    dsimp [q]
    linear_combination A 2 0*hd
  have hq2a : q^2*A 0 2 = A 2 0 := by
    calc
      q^2*A 0 2 = q*(q*A 0 2) := by ring
      _ = q*A 1 1 := by rw [hqa]
      _ = A 2 0 := hqd
  have hqb : q*A 1 2 = A 2 1 := he.symm
  refine ⟨q,mul_ne_zero hc hd0,?_⟩
  intro t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,Matrix.mul_apply,Fin.sum_univ_three,h00,h10,h01]
  · linear_combination -t*hqa
  · linear_combination -t*hqd
  · linear_combination -(t^2/2)*hq2a-t*hqb

/-- A single group element moving the first isotropic axis supplies every
opposite root element by an explicit normalization and conjugation. -/
theorem lower_mem_of_moving_first_axis (S : Subgroup Matrix3ˣ)
    (hS : ∀ g : Matrix3ˣ, g ∈ S → (g : Matrix3).transpose * gram * (g : Matrix3) = gram)
    (hu : ∀ t : ℂ, upperUnit t ∈ S)
    (g : Matrix3ˣ) (hg : g ∈ S) (hg20 : (g : Matrix3) 2 0 ≠ 0)
    (t : ℂ) : lowerUnit t ∈ S := by
  let s : ℂ := -(g : Matrix3) 1 0/(g : Matrix3) 2 0
  let a : Matrix3ˣ := upperUnit s*g
  have ha : a ∈ S := S.mul_mem (hu s) hg
  have hA : (a : Matrix3).transpose * gram * (a : Matrix3) = gram := hS a ha
  have h20 : (a : Matrix3) 2 0 = (g : Matrix3) 2 0 := by
    change (upper s*(g : Matrix3)) 2 0 = _
    simp [upper,Matrix.mul_apply,Fin.sum_univ_three]
  have hc : (a : Matrix3) 2 0 ≠ 0 := h20 ▸ hg20
  have h10 : (a : Matrix3) 1 0 = 0 := by
    change (upper s*(g : Matrix3)) 1 0 = 0
    simp [s,upper,Matrix.mul_apply,Fin.sum_univ_three]
    field_simp [hg20]
    ring
  have h00 : (a : Matrix3) 0 0 = 0 := by
    have h := first_column_isotropic hA
    have hh : (2 : ℂ)*(a : Matrix3) 0 0*(a : Matrix3) 2 0 = 0 := by
      simpa [h10] using h
    have hh' : (2 : ℂ)*(a : Matrix3) 0 0 = 0 := (mul_eq_zero.mp hh).resolve_right hc
    exact (mul_eq_zero.mp hh').resolve_left (by norm_num)
  obtain ⟨q,hq,he⟩ := intertwines_opposite_roots (a : Matrix3) hA h00 h10 hc
  have hconj (u : ℂ) : a*upperUnit u*a⁻¹ = lowerUnit (q*u) := by
    apply Units.ext
    change ((a : Matrix3)*upper u)*((a⁻¹ : Matrix3ˣ) : Matrix3) = lower (q*u)
    rw [he,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  have hm : lowerUnit (q*(t/q)) ∈ S := by
    rw [← hconj]
    exact S.mul_mem (S.mul_mem ha (hu _)) (S.inv_mem ha)
  have ht : q*(t/q) = t := by field_simp [hq]
  simpa only [ht] using hm

/-- Irreducibility and the whole upper root group force the whole lower
root group. No algebraic subgroup classification or closure is assumed. -/
theorem lower_mem_of_irreducible (S : Subgroup Matrix3ˣ)
    (hS : ∀ g : Matrix3ˣ, g ∈ S → (g : Matrix3).transpose * gram * (g : Matrix3) = gram)
    (hu : ∀ t : ℂ, upperUnit t ∈ S) (hI : Irreducible S)
    (t : ℂ) : lowerUnit t ∈ S := by
  obtain ⟨g,hg,hg20⟩ := exists_moving_first_axis S hS hI
  exact lower_mem_of_moving_first_axis S hS hu g hg hg20 t

/-- The resulting subgroup contains every determinant-one isometry. -/
theorem specialOrthogonal_mem_of_irreducible (S : Subgroup Matrix3ˣ)
    (hS : ∀ g : Matrix3ˣ, g ∈ S → (g : Matrix3).transpose * gram * (g : Matrix3) = gram)
    (hu : ∀ t : ℂ, upperUnit t ∈ S) (hI : Irreducible S)
    (A : Matrix3ˣ) (hA : (A : Matrix3).transpose * gram * (A : Matrix3) = gram)
    (hd : (A : Matrix3).det = 1) : A ∈ S :=
  units_mem_of_upper_lower S hu (lower_mem_of_irreducible S hS hu hI) A hA hd

end
end BinomialPowerSums.OrthogonalThreeOppositeRoot
