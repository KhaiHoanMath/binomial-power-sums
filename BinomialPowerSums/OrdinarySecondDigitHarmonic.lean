import BinomialPowerSums.OrdinaryPrescribedComplete

/-!
# Independence of the uncorrected harmonic quotients

The analytic boundary obstruction separates every exponent at least
five from its predecessors. The remaining two quotients are distinguished
by the first two coefficients. No affine normalization is required.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Filter Topology Finset PowerSeries HarmonicDigits HarmonicRank RealEvaluation
open scoped PowerSeries
noncomputable section

private theorem two_quotients {a b : ℚ} (h : a • normalized 3 + b • normalized 4 = 0) :
    a = 0 ∧ b = 0 := by
  have h₁ := congrArg (coeff 1) h
  have h₂ := congrArg (coeff 2) h
  simp only [map_add, coeff_smul, smul_eq_mul, normalized_one, normalized_two, map_zero] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

abbrev Exponent := {r : ℕ // 3 ≤ r}

private theorem small_family (t : Finset Exponent) (a : Exponent → ℚ)
    (h : ∑ j ∈ t, a j • normalized j.val = 0)
    (hs : ∀ j ∈ t, j.val ≤ 4) (j : Exponent) (hj : j ∈ t) : a j = 0 := by
  classical
  let p : Exponent := ⟨3,by decide⟩
  let q : Exponent := ⟨4,by decide⟩
  have hpq : p ≠ q := by decide
  let b := fun i ↦ if i ∈ t then a i else 0
  have hm (i : Exponent) (hi : i ∈ t) : i = p ∨ i = q := by
    have hlo := i.property
    have hhi := hs i hi
    rcases (show i.val = 3 ∨ i.val = 4 by omega) with he | he
    · exact .inl (Subtype.ext he)
    · exact .inr (Subtype.ext he)
  have he : ∑ i ∈ ({p,q} : Finset Exponent), b i • normalized i.val = 0 := by
    rw [← h]
    calc
      _ = ∑ i ∈ t,b i • normalized i.val := by
        symm
        apply sum_subset (fun i hi ↦ by simpa using hm i hi)
        intro i _ hi
        simp [b,hi]
      _ = _ := sum_congr rfl fun i hi ↦ by simp [b,hi]
  rw [sum_insert (by simp [hpq]),sum_singleton] at he
  have hh := two_quotients (a := b p) (b := b q) he
  have hz : b j = 0 := (hm j hj).elim (fun h ↦ h.symm ▸ hh.1) (fun h ↦ h.symm ▸ hh.2)
  simpa [b,hj] using hz

theorem normalized_independent : LinearIndependent ℚ (fun r : Exponent ↦ normalized r.val) := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra hai
  let t := s.filter fun j ↦ a j ≠ 0
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hai⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := t.max'_mem ht
  have hcm : a m ≠ 0 := (mem_filter.mp hm).2
  have hrel : ∑ j ∈ t,a j • normalized j.val=0 := by
    rw [← ha]
    apply sum_subset (filter_subset _ _)
    intro j hj hjt
    have hzero : a j=0 := by simpa [t,mem_filter,hj] using hjt
    simp [hzero]
  have hle (j : Exponent) (hj : j ∈ t) : j.val ≤ m.val := t.le_max' j hj
  by_cases hm5 : 5 ≤ m.val
  case neg =>
    exact hcm (small_family t a hrel (fun j hj ↦ (hle j hj).trans (by omega)) m hm)
  have hlt (j : Exponent) (hj : j ∈ t.erase m) : j.val < m.val :=
    lt_of_le_of_ne (hle j (mem_of_mem_erase hj)) (by
      intro he
      exact (mem_erase.mp hj).1 (Subtype.ext he))
  let S : ℝ → ℝ := fun x ↦ ∑ j ∈ t.erase m,(a j:ℝ)*harmonicValue j.val m.val x
  let q : ℝ → ℝ := fun x ↦ -S x / ((a m:ℝ)*m.val)
  apply OrdinaryPrescribedComplete.boundary_nonextension m.val hm5
  refine ⟨q,?_,?_⟩
  · have hS : AnalyticAt ℝ S 1 := by
      apply Finset.analyticAt_fun_sum
      intro j hj
      exact analyticAt_const.mul (smaller_harmonic_analytic j.val m.val
        (by have := j.property; omega) (hlt j hj))
    exact hS.neg.div_const
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x hx1 hx0
    have h1 (j : Exponent) : 1 ≤ j.val := by have := j.property; omega
    have hseed (j : Exponent) (hj : j ∈ t) : seedValue j.val m.val x ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num)
        (seedValue_ge_one j.val m.val (h1 j) hx0.le (scaled_interior (hle j hj) hx0.le hx1)))
    have he := quotient_relation t (fun j ↦ normalized j.val)
      (fun j ↦ seed j.val) (fun j ↦ HarmonicDigits.harmonic j.val)
      (fun j ↦ seedValue j.val m.val x) (fun j ↦ (j.val:ℝ)*rawValue j.val m.val x) a
      (fun j _ ↦ seed_normalized j.val)
      (fun j hj ↦ seed_hasValue j.val m.val (h1 j) (scaled_interior (hle j hj) hx0.le hx1))
      (fun j hj ↦ harmonic_hasValue j.val m.val (h1 j) (scaled_interior (hle j hj) hx0.le hx1))
      hseed hrel
    have hs : S x + (a m:ℝ)*harmonicValue m.val m.val x=0 := by
      unfold S
      rw [sum_erase_add _ _ hm]
      exact he
    have hcoeff : (a m:ℝ) ≠ 0 := by exact_mod_cast hcm
    have hmR : (m.val:ℝ) ≠ 0 := by exact_mod_cast (show m.val ≠ 0 by omega)
    change S x+(a m:ℝ)*((m.val:ℝ)*rawValue m.val m.val x/seedValue m.val m.val x)=0 at hs
    change rawValue m.val m.val x=q x*seedValue m.val m.val x
    dsimp only [q]
    field_simp [hseed m hm,hcoeff,hmR] at hs ⊢
    linear_combination hs

end
end BinomialPowerSums.Coincident.DigitTangent
