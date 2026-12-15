import Mathlib.Algebra.Module.LinearMap.Rat
import BinomialPowerSums.SignedFreedomSlices

/-!
# Linear independence at all signed exponents

Clearing the denominators belonging to smaller exponents leaves the
largest numerator and its seed multiplied by functions converging past
their first common endpoint. An endpoint obstruction excludes
this relation, regardless of the number or spacing of the exponents.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries Spectra Coincident.SignedHarmonicDigits
open scoped PowerSeries
noncomputable section

variable (q u : ℕ → ℝ⟦X⟧) (w : ℕ → ℝ) (hw : ∀ s,w s ≠ 0)
    (hu : ∀ s, evenSeries s * q s = C (w s) * u s)
    (hc : ∀ {s : ℕ} {R : ℝ}, 1 ≤ s → alternatingValue (s+1) 0 < R → Converges R (u s))

include hu hc in
private theorem clear_lower {ι : Type*} (s : ι → ℕ) (a : ι → ℝ) (T : Finset ι)
    {R : ℝ} (hR : 0 < R)
    (hs : ∀ i ∈ T, 1 ≤ s i) (hT : ∀ i ∈ T, alternatingValue (s i+1) 0 < R) :
    ∃ A : ℝ⟦X⟧, constantCoeff A = 1 ∧ Converges R A ∧
      Converges R (A * ∑ i ∈ T, a i • q (s i)) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1,by simp,Converges.one R, by simp [Converges.zero]⟩
  | @insert i T hi ih =>
    obtain ⟨A,hA,ha,hb⟩ := ih
      (fun j hj => hs j (mem_insert_of_mem hj)) (fun j hj => hT j (mem_insert_of_mem hj))
    have he := (pair_converges (hs i (mem_insert_self _ _)) (hT i (mem_insert_self _ _))).1
    have ho := hc (hs i (mem_insert_self _ _)) (hT i (mem_insert_self _ _))
    refine ⟨A * evenSeries (s i),by simp [hA],ha.mul he hR,?_⟩
    rw [sum_insert hi,mul_add,mul_assoc,mul_smul_comm,hu,
      PowerSeries.smul_eq_C_mul,mul_comm A (evenSeries _),mul_assoc (evenSeries _)]
    exact (ha.mul ((Converges.const _ _).mul ((Converges.const _ _).mul ho hR) hR)
      hR).add (he.mul hb hR) hR

private theorem first_two {N : ℕ} (hN : 2 ≤ N) (u : ℕ → ℝ)
    (ha : StrictAnti (fun i : Fin N => u i.val)) (hp : ∀ i : Fin N,0 < u i.val) :
    0 < u 1 ∧ u 1 < u 0 :=
  ⟨hp ⟨1,hN⟩,ha (show (⟨0,by omega⟩ : Fin N) < ⟨1,hN⟩ from Nat.zero_lt_one)⟩

private theorem radius_gap {s : ℕ} (hs : 3 ≤ s) :
    ∃ R : ℝ, 0 < R ∧ alternatingValue (s+1) 1 < R ∧
      alternatingValue s 0 < R ∧ R < alternatingValue (s+1) 0 := by
  obtain ⟨hp,h₁⟩ := first_two (by omega : 2 ≤ (s+1)/2) (alternatingValue (s+1))
    (alternating_strictAnti _) (alternatingValue_pos _)
  have h₀ : alternatingValue s 0 < alternatingValue (s+1) 0 :=
    CompanionJets.alternating_leading_strictMono hs (Nat.le_succ_of_le hs) (Nat.lt_succ_self _)
  obtain ⟨R,hR,hR'⟩ := exists_between (max_lt h₁ h₀)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hR
  exact ⟨R,hp.trans ha,ha,hb,hR'⟩

set_option maxHeartbeats 300000 in
include hu hc hw in
theorem independent_of_endpoint
    (ho : ∀ {s : ℕ} {R : ℝ} {A B : ℝ⟦X⟧}, 3 ≤ s → alternatingValue (s+1) 1 < R →
      R < alternatingValue (s+1) 0 → Converges R A → Converges R B → constantCoeff A ≠ 0 →
      A * u s + B * evenSeries s ≠ 0) {ι : Type*} (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hinj : Function.Injective s) :
    LinearIndependent ℝ (fun i => q (s i)) := by
  classical
  rw [linearIndependent_iff']
  intro T a he i hi
  by_contra hne
  let U := T.filter fun j => a j ≠ 0
  obtain ⟨m,hm,hmax⟩ := U.exists_max_image s ⟨i,mem_filter.mpr ⟨hi,hne⟩⟩
  have ham := (mem_filter.mp hm).2
  have hs' := hs m
  obtain ⟨R,hRpos,hR₁,hR₀,hR'⟩ := radius_gap hs'
  have hsmall (j : ι) (hj : j ∈ U.erase m) : alternatingValue (s j+1) 0 < R := by
    obtain ⟨hne',hj'⟩ := mem_erase.mp hj
    have hlt : s j < s m := lt_of_le_of_ne (hmax _ hj') (hinj.ne hne')
    exact (CompanionJets.alternating_leading_strictMono.monotoneOn
      (Nat.le_succ_of_le (hs j)) hs' hlt).trans_lt hR₀
  obtain ⟨A,hA,ha,hb⟩ := clear_lower q u w hu hc s a (U.erase m) hRpos
    (fun j _ => le_trans (by decide) (hs j)) hsmall
  have hsum : ∑ j ∈ U, a j • q (s j) = 0 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) he
    intro j hj h
    have hz : a j = 0 := by_contra fun hn => h (mem_filter.mpr ⟨hj,hn⟩)
    rw [hz,zero_smul]
  rw [← add_sum_erase _ _ hm] at hsum
  let v := w (s m)
  have hv : v ≠ 0 := hw _
  apply ho hs' hR₁ hR'
    (((Converges.const R (a m)).mul ha hRpos).mul (Converges.const R v) hRpos) hb
    (by simpa [hA] using mul_ne_zero ham hv)
  rw [mul_assoc (_ * A),show C v * u (s m) = _ from (hu (s m)).symm]
  rw [PowerSeries.smul_eq_C_mul] at hsum
  calc
    _ = A * evenSeries (s m) * (C (a m) * q (s m) + ∑ j ∈ U.erase m, a j • q (s j)) := by ring
    _ = 0 := by rw [hsum,mul_zero]

end
end BinomialPowerSums.SignedFreedom
