import BinomialPowerSums.OrdinarySecondDigitField

/-!
# Inhomogeneous sums of ordinary digit laws

Keep a finite presentation by terms of single weight. A product
uses all pairs of terms. The presentation is auxiliary because the
separate tangents are uniquely determined by the value of the sum.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset AperyConstants
open scoped PowerSeries
noncomputable section

variable {ι : Type*} [Fintype ι] {e : ι → ℕ}

def Combined (e : ι → ℕ) (f : ℚ⟦X⟧) (t : ι → ℚ⟦X⟧) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℕ)
    (F : κ → ℚ⟦X⟧) (T : κ → ι → ℚ⟦X⟧),
    (∀ k,Law e (w k) (F k) (T k)) ∧ ∑ k,F k = f ∧ ∑ k,T k = t

variable {f g : ℚ⟦X⟧} {t u : ι → ℚ⟦X⟧}

theorem Law.combined {d : ℕ} (h : Law e d f t) : Combined e f t := by
  exact ⟨Unit,inferInstance,fun _ ↦ d,fun _ ↦ f,fun _ ↦ t,fun _ ↦ h,by simp,by simp⟩

theorem Combined.constant (q : ℚ) : Combined e (PowerSeries.C q) 0 :=
  (Law.constant q).combined

theorem Combined.one : Combined e 1 0 := Law.one.combined

theorem Combined.add (hf : Combined e f t) (hg : Combined e g u) :
    Combined e (f+g) (t+u) := by
  obtain ⟨κ,_,w,F,T,h,rfl,rfl⟩ := hf
  obtain ⟨ν,_,v,G,U,h',rfl,rfl⟩ := hg
  refine ⟨κ ⊕ ν,inferInstance,Sum.elim w v,Sum.elim F G,Sum.elim T U,?_,?_,?_⟩
  · rintro (i|j)
    · exact h i
    · exact h' j
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]

theorem Combined.mul (hf : Combined e f t) (hg : Combined e g u) :
    Combined e (f*g) (fun i ↦ t i*g+f*u i) := by
  obtain ⟨κ,_,w,F,T,h,rfl,rfl⟩ := hf
  obtain ⟨ν,_,v,G,U,h',rfl,rfl⟩ := hg
  refine ⟨κ × ν,inferInstance,fun z ↦ w z.1 + v z.2,fun z ↦ F z.1 * G z.2,
    fun z i ↦ T z.1 i * G z.2 + F z.1 * U z.2 i,fun z ↦ (h z.1).mul (h' z.2),?_,?_⟩
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  · funext i
    simp only [Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum,sum_add_distrib,Finset.sum_apply]

theorem Combined.sum {σ : Type*} (s : Finset σ) (F : σ → ℚ⟦X⟧) (T : σ → ι → ℚ⟦X⟧)
    (h : ∀ k ∈ s, Combined e (F k) (T k)) :
    Combined e (∑ k ∈ s,F k) (∑ k ∈ s,T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Law.zero (e:=e) 0).combined
  | insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk]
    exact (h k (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Combined.zero_tangent (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (h : Combined e 0 t) : t = 0 := by
  obtain ⟨κ,_,w,F,T,h,hF,rfl⟩ := h
  funext i
  have hh : ∑ d ∈ univ.image w, ∑ k, (if w k=d then T k i else 0) = 0 :=
    sum_eq_zero fun d _ ↦ (relation he hr w F T h hF d).2 i
  rw [sum_comm] at hh
  simpa using hh

/-- Every polynomial combination of the ratios at one exponent has
only the Euler direction of that exponent. -/
theorem individual [DecidableEq ι] (i : ι) (hr : 2 ≤ e i)
    (hf : f ∈ Algebra.adjoin ℚ (Set.range (ratio (e i)))) :
    Combined e f (fun j ↦ if j=i then euler f else 0) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    exact (Law.quotient i hr (2*k)).combined
  | algebraMap a =>
    change Combined e (PowerSeries.C a) (fun j ↦ if j=i then euler (PowerSeries.C a) else 0)
    simpa [euler,Pi.zero_def] using Combined.constant (e:=e) a
  | add x y _ _ hx hy =>
    convert hx.add hy using 1
    funext j
    simp [euler,mul_add,ite_add_ite]
  | mul x y _ _ hx hy =>
    convert hx.mul hy using 1
    funext j
    rw [euler_mul]
    split_ifs <;> simp

end
end BinomialPowerSums.Coincident.DigitTangent
