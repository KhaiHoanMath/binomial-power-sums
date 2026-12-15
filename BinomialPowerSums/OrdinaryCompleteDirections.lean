import BinomialPowerSums.OrdinarySecondDigitCoordinates

/-!
# Separate ordinary directions over the field of all seed derivatives

The tangent rule for rational series can be extended by scalars. On
each finite list, choose a basis of the rational span from the list
itself. Its lifted elements remain independent over the field of all
seed derivatives. The same change-of-basis matrix computes the values
and their tangents. This permits relations with coefficients in that
field, including relations between different prime weights.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PrimeJet HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

variable {ι : Type*} [Fintype ι] {e : ι → ℕ}

theorem Combined.smul {f : ℚ⟦X⟧} {t : ι → ℚ⟦X⟧} (h : Combined e f t) (a : ℚ) :
    Combined e (a • f) (a • t) := by
  convert (Combined.constant a).mul h using 1
  · rw [PowerSeries.smul_eq_C_mul]
  · funext i
    simp [PowerSeries.smul_eq_C_mul]

theorem Combined.unique {f : ℚ⟦X⟧} {t u : ι → ℚ⟦X⟧} (he : Function.Injective e)
    (hr : ∀ i, 3 ≤ e i) (h : Combined e f t) (k : Combined e f u) : t = u := by
  have hz : Combined e 0 (t-u) := by
    simpa [sub_eq_add_neg] using h.add (k.smul (-1))
  exact sub_eq_zero.mp (hz.zero_tangent he hr)

private theorem lift_combination {κ : Type*} [Fintype κ] (f : κ → ℚ⟦X⟧) (a : κ → ℚ) :
    rationalLift (∑ j, a j • f j) = ∑ j, (a j : L) * rationalLift (f j) := by
  simp only [map_sum, PowerSeries.smul_eq_C_mul, map_mul, rationalLift_C]

/-- The relation on the tangents is valid with nonconstant coefficients
from the whole seed field, simultaneously for all labels. -/
theorem combined_seed_relation {κ : Type*} [Fintype κ]
    (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (f : κ → ℚ⟦X⟧) (t : κ → ι → ℚ⟦X⟧) (h : ∀ j, Combined e (f j) (t j))
    (c : κ → K) (hz : ∑ j, (c j).val * rationalLift (f j) = 0) (i : ι) :
    ∑ j, (c j).val * rationalLift (t j i) = 0 := by
  classical
  obtain ⟨ν,b,hb,hspan,hlin⟩ := exists_linearIndependent' ℚ f
  let _ : Fintype ν := Fintype.ofInjective b hb
  have hex (j : κ) : ∃ a : ν → ℚ, ∑ k, a k • f (b k) = f j := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ (v := f ∘ b)).mp
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose a ha using hex
  have ht (j : κ) : ∑ k, a j k • t (b k) i = t j i := by
    have hc := Combined.sum univ (fun k ↦ a j k • f (b k)) (fun k ↦ a j k • t (b k))
      (fun k _ ↦ (h (b k)).smul _)
    rw [ha] at hc
    simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun (hc.unique he hr (h j)) i
  let d (k : ν) : K := ∑ j, c j * (a j k : K)
  have expand (F : κ → ℚ⟦X⟧) (hF : ∀ j, ∑ k, a j k • F (b k) = F j) :
      ∑ j, (c j).val * rationalLift (F j) = ∑ k, (d k).val * rationalLift (F (b k)) := by
    have hd (k : ν) : (d k).val = ∑ j, (c j).val * (a j k : L) := by
      change algebraMap K L (∑ j, c j * (a j k : K)) = _
      simp only [map_sum, map_mul, map_ratCast]
      rfl
    simp only [hd, sum_mul]
    rw [sum_comm (f := fun k j ↦ (c j).val * (a j k : L) * rationalLift (F (b k)))]
    apply sum_congr rfl
    intro j _
    conv_lhs => rw [← hF j, lift_combination, mul_sum]
    simp only [mul_assoc]
  rw [expand f ha] at hz
  have hd := Fintype.linearIndependent_iff.mp
    (combined_linear (f ∘ b) (t ∘ b) (fun k ↦ h (b k)) hlin) d hz
  rw [expand (fun j ↦ t j i) ht]
  exact sum_eq_zero fun k _ ↦ by rw [hd]; simp

/-- A coordinate of a lifted tangent, with a finite presentation. -/
def Lifted (e : ι → ℕ) (i : ι) (x u : L) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : κ → ℚ⟦X⟧) (t : κ → ι → ℚ⟦X⟧) (c : κ → K),
    (∀ j, Combined e (f j) (t j)) ∧
    (∑ j, (c j).val * rationalLift (f j)) = x ∧
    (∑ j, (c j).val * rationalLift (t j i)) = u

variable {i : ι} {x y u v : L}

theorem Lifted.zero_tangent (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (h : Lifted e i 0 u) : u = 0 := by
  obtain ⟨_,_,f,t,c,h,hz,rfl⟩ := h
  exact combined_seed_relation he hr f t h c hz i

theorem Lifted.of_combined {f : ℚ⟦X⟧} {t : ι → ℚ⟦X⟧}
    (h : Combined e f t) : Lifted e i (rationalLift f) (rationalLift (t i)) :=
  ⟨Unit, inferInstance, fun _ ↦ f, fun _ ↦ t, fun _ ↦ 1, fun _ ↦ h, by simp, by simp⟩

theorem Lifted.scalar (a : K) : Lifted e i a.val 0 :=
  ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ a,
    fun _ ↦ Combined.one, by simp, by simp⟩

theorem Lifted.add (hx : Lifted e i x u) (hy : Lifted e i y v) :
    Lifted e i (x+y) (u+v) := by
  obtain ⟨κ,_,f,t,c,h,rfl,rfl⟩ := hx
  obtain ⟨ν,_,g,w,d,k,rfl,rfl⟩ := hy
  refine ⟨κ ⊕ ν, inferInstance, Sum.elim f g, Sum.elim t w, Sum.elim c d,
    ?_, by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr],
    by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]⟩
  rintro (j|j)
  · exact h j
  · exact k j

theorem Lifted.mul (hx : Lifted e i x u) (hy : Lifted e i y v) :
    Lifted e i (x*y) (u*y+x*v) := by
  obtain ⟨κ,_,f,t,c,h,rfl,rfl⟩ := hx
  obtain ⟨ν,_,g,w,d,k,rfl,rfl⟩ := hy
  refine ⟨κ × ν, inferInstance, fun z ↦ f z.1 * g z.2,
    fun z j ↦ t z.1 j * g z.2 + f z.1 * w z.2 j, fun z ↦ c z.1 * d z.2,
    fun z ↦ (h z.1).mul (k z.2), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, sum_mul, mul_sum, map_mul, IntermediateField.coe_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring
  · simp only [Fintype.sum_prod_type, sum_mul, mul_sum, map_mul, map_add,
      IntermediateField.coe_mul, ← sum_add_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring

end
end BinomialPowerSums.Coincident.DigitTangent
