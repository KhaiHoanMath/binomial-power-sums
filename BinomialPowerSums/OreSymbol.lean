import BinomialPowerSums.OreDivision
import BinomialPowerSums.MomentSymbol
import Mathlib.Algebra.Polynomial.Taylor

/-! # Leading characteristic polynomials of left multiples

Translation of the parameter preserves its highest coefficient. Passing to
the highest parameter degree in a cleared Ore product therefore gives the
ordinary product of its two characteristic polynomials.
-/

namespace BinomialPowerSums.OreSymbol

open Finset Polynomial Filter MinimalAnnihilator Moment

noncomputable section

def extend {d : ℕ} (p : Fin (d+1) → ℂ[X]) (i : ℕ) : ℂ[X] :=
  if h : i<d+1 then p ⟨i,h⟩ else 0

@[simp] theorem extend_fin {d : ℕ} (p : Fin (d+1) → ℂ[X]) (i : Fin (d+1)) :
    extend p i.val = p i := dif_pos _

theorem column_coeff {d : ℕ} (p : Fin (d+1) → ℂ[X]) (D i : ℕ) :
    (leadingColumn p D).coeff i = (extend p i).coeff D := by
  classical
  simp only [leadingColumn,finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases hi : i<d+1
  · rw [sum_eq_single (⟨i,hi⟩ : Fin (d+1))]
    · simp [extend,hi]
    · intro b _ hb
      have hh : b.val ≠ i := fun h ↦ hb (Fin.ext h)
      simp [Ne.symm hh]
    · simp
  · simp only [extend,dif_neg hi,coeff_zero]
    apply sum_eq_zero
    intro j _
    exact if_neg (show i ≠ j.val by have := j.isLt; omega)

def maxDegree {d : ℕ} (p : Fin (d+1) → ℂ[X]) : ℕ := univ.sup (fun i ↦ (p i).natDegree)

theorem degree_le_max {d : ℕ} (p : Fin (d+1) → ℂ[X]) (i : Fin (d+1)) :
    (p i).natDegree ≤ maxDegree p := Finset.le_sup (f:=fun j ↦ (p j).natDegree) (mem_univ i)

theorem extend_degree {d D : ℕ} {p : Fin (d+1) → ℂ[X]}
    (hd : ∀ i, (p i).natDegree ≤ D) (i : ℕ) : (extend p i).natDegree ≤ D := by
  by_cases hi : i<d+1
  · simpa [extend,hi] using hd ⟨i,hi⟩
  · simp [extend,hi]

theorem column_ne_zero {d : ℕ} {p : Fin (d+1) → ℂ[X]} (hp : ∃ i, p i ≠ 0) :
    leadingColumn p (maxDegree p) ≠ 0 := by
  intro he
  by_cases h : maxDegree p = 0
  · obtain ⟨i,hi⟩ := hp
    have hh := congrArg (fun f : ℂ[X] ↦ f.coeff i.val) he
    simp only [column_coeff,extend_fin,coeff_zero] at hh
    exact leadingCoeff_ne_zero.mpr hi (by simpa [leadingCoeff,show (p i).natDegree=maxDegree p by have := degree_le_max p i; omega] using hh)
  · have hn : (univ : Finset (Fin (d+1))).Nonempty := ⟨0,mem_univ _⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ hn (fun j ↦ (p j).natDegree)
    change maxDegree p = _ at hi
    have hh := congrArg (fun f : ℂ[X] ↦ f.coeff i.val) he
    simp only [column_coeff,extend_fin,coeff_zero,hi] at hh
    exact h (hi.trans (by simp [show p i=0 from leadingCoeff_eq_zero.mp hh]))

theorem coeff_translate (p : ℂ[X]) (D : ℕ) (h : p.natDegree ≤ D) (t : ℂ) :
    (p.comp (X+C t)).coeff D = p.coeff D := by
  change (p.taylor t).coeff D = _
  rcases h.eq_or_lt with he|he
  · rw [← he,coeff_taylor_natDegree]; rfl
  · rw [coeff_eq_zero_of_natDegree_lt he,coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  
private theorem translation_bound {d D : ℕ} (p : Fin (d+1) → ℂ[X])
    (h : ∀ i,(p i).natDegree ≤ D) (t i : ℕ) : (translated (extend p) t i).natDegree ≤ D := by
  unfold translated
  split_ifs with ht
  · change ((extend p (i-t)).taylor _).natDegree ≤ D
    simpa only [natDegree_taylor] using extend_degree h (i-t)
  · simp

private theorem product_column {d k D A : ℕ} (p : Fin (d+1) → ℂ[X])
    (c : Fin (k+1) → ℂ[X]) (hd : ∀ i,(p i).natDegree ≤ D) (ha : ∀ t,(c t).natDegree ≤ A) (i : ℕ) :
    (∑ t, c t * translated (extend p) t.val i).coeff (A+D) =
      (leadingColumn c A * leadingColumn p D).coeff i := by
  rw [show leadingColumn c A * leadingColumn p D =
      ∑ t, C ((c t).coeff A) * (X^t.val * leadingColumn p D) by
        unfold leadingColumn; rw [sum_mul]; simp only [mul_assoc]]
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow_mul']
  apply sum_congr rfl
  intro t _
  rw [coeff_mul_add_eq_of_natDegree_le (ha t) (translation_bound p hd _ _)]
  by_cases ht : t.val ≤ i
  · simp only [ht,translated,if_true,column_coeff]
    rw [coeff_translate _ D (extend_degree hd _) _]
  · simp [ht,translated]

/-- In a cleared operator identity, the symbol of the right factor divides
the symbol of the product. Degrees are taken in the parameter. -/
theorem dvd_of_identity {d k : ℕ} (p : Fin (d+1) → ℂ[X]) (v : Fin (k+1) → ℂ[X])
    (hp : ∃ i,p i ≠ 0) (hv : ∃ i,v i ≠ 0) (B : ℂ[X]) (hB : B ≠ 0)
    (c : Fin (k+1) → ℂ[X])
    (he : ∀ i, B * extend v i = ∑ t, c t * translated (extend p) t.val i) :
    leadingColumn p (maxDegree p) ∣ leadingColumn v (maxDegree v) := by
  classical
  have hc : ∃ t,c t ≠ 0 := by
    by_contra! hz
    obtain ⟨i,hi⟩ := hv
    exact (mul_ne_zero hB hi) (by simpa [hz] using he i.val)
  let E := B.natDegree + maxDegree v
  let F := maxDegree c + maxDegree p
  have hR (i) := product_column p c (degree_le_max p) (degree_le_max c) i
  have hL (i : ℕ) : (B * extend v i).coeff E = B.leadingCoeff*(leadingColumn v (maxDegree v)).coeff i := by
    rw [column_coeff,coeff_mul_add_eq_of_natDegree_le (le_refl _) (extend_degree (degree_le_max v) i)]
    rfl
  have hprod := mul_ne_zero (column_ne_zero hc) (column_ne_zero hp)
  have hE : E=F := by
    rcases lt_trichotomy E F with h|h|h
    · exfalso
      apply hprod
      ext i
      rw [coeff_zero,←hR i,←he i]
      exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add_left (extend_degree (degree_le_max v) i) _)).trans_lt h)
    · exact h
    · exfalso
      apply column_ne_zero hv
      ext i
      rw [coeff_zero]
      apply (mul_eq_zero.mp ?_).resolve_left (leadingCoeff_ne_zero.mpr hB)
      rw [← hL i,he i]
      apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt _ h
      apply natDegree_sum_le_of_forall_le
      intro t _
      exact natDegree_mul_le.trans (Nat.add_le_add (degree_le_max c t) (translation_bound p (degree_le_max p) _ _))
  have heq : C B.leadingCoeff * leadingColumn v (maxDegree v) =
      leadingColumn c (maxDegree c) * leadingColumn p (maxDegree p) := by
    ext i
    rw [coeff_C_mul,←hL i,hE,he i,hR]
  use C B.leadingCoeff⁻¹ * leadingColumn c (maxDegree c)
  calc
    leadingColumn v (maxDegree v) = C B.leadingCoeff⁻¹ * (C B.leadingCoeff * leadingColumn v (maxDegree v)) := by
      rw [←mul_assoc,← C_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hB),C_1,one_mul]
    _ = _ := by rw [heq]; ring

theorem dvd_of_minimal {d k : ℕ} {f : ℕ → ℂ} (p : Fin (d+1) → ℂ[X])
    (hl : p (Fin.last d) ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d (extend p) f)
    (v : Fin (k+1) → ℂ[X]) (hv : ∃ i, v i ≠ 0) (hvan : Vanishes k (extend v) f) :
    leadingColumn p (maxDegree p) ∣ leadingColumn v (maxDegree v) := by
  obtain ⟨B,hB,c,he⟩ := polynomial_left_multiple (extend p) (show extend p d ≠ 0 from (extend_fin p (Fin.last d)).symm ▸ hl)
    (minimalWidth_of_least hm) hf k (extend v) hvan
  have trim {m : ℕ} (a : Fin (m+1) → ℂ[X]) : truncate m (extend a) = extend a := by
    funext i
    by_cases hi : i≤m
    · simp [truncate,hi]
    · simp [truncate,hi,extend,show ¬i<m+1 by omega]
  exact dvd_of_identity p v ⟨_,hl⟩ hv B hB c (by simpa only [trim] using he)

end
end BinomialPowerSums.OreSymbol
