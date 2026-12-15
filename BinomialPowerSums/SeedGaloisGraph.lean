import BinomialPowerSums.FifthComplexField

/-!
# Transfer from Euler derivatives to a rescaled derivation

Take the span of the pairs of Euler jets of two vectors. This span
is stable under any rational multiple of the Euler derivation. If it
is a graph over its first projection, every differential relation on
the first vector transfers to the second one, also after a change of
parameter with rational logarithmic derivative.
-/

namespace BinomialPowerSums.SeedGalois

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem transfer_scaled (δ : Derivation ℤ F F)
    (hδ : ∀ a : K, ∃ b : K, δ (algebraMap K F a) = algebraMap K F b)
    (D : Derivation ℤ F F) (c : K) (hc : ∀ x, D x = algebraMap K F c * δ x)
    (φ : K →+* F) (hφ : ∀ a, ∃ b : K, φ a = algebraMap K F b)
    (x y : F)
    (ht : ∀ {ι : Type} [Fintype ι] (a : ι → K) (k : ι → ℕ),
      (∑ i, algebraMap K F (a i) * δ^[k i] x) = 0 →
      (∑ i, algebraMap K F (a i) * δ^[k i] y) = 0)
    {m : ℕ} (R : Fin m → K) (h : ∑ i, φ (R i) * D^[i.val] x = 0) :
    ∑ i, φ (R i) * D^[i.val] y = 0 := by
  let u (k : ℕ) := (δ^[k] x, δ^[k] y)
  let S := Submodule.span K (Set.range u)
  have hd (z : F × F) (hz : z ∈ S) : (δ z.1,δ z.2) ∈ S := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      exact Submodule.subset_span ⟨k+1,by simp only [u,Function.iterate_succ_apply']⟩
    | zero => simp only [Prod.fst_zero,Prod.snd_zero,map_zero]; exact S.zero_mem
    | add v w _ _ hv hw =>
      simp only [Prod.fst_add,Prod.snd_add,map_add]; exact S.add_mem hv hw
    | smul a z hz ih =>
      obtain ⟨b,hb⟩ := hδ a
      convert S.add_mem (S.smul_mem b hz) (S.smul_mem a ih) using 1
      have he (v : F) : δ (a • v) = b • v + a • δ v := by
        rw [Algebra.smul_def,Derivation.leibniz,hb]
        simp only [smul_eq_mul,Algebra.smul_def]
        ring
      apply Prod.ext
      · exact he z.1
      · exact he z.2
  have hi (k : ℕ) : (D^[k] x,D^[k] y) ∈ S := by
    induction k with
    | zero => exact Submodule.subset_span ⟨0,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hc,hc]
      rw [← Algebra.smul_def,← Algebra.smul_def]
      exact S.smul_mem c (hd _ ih)
  have hs : ((0:F),∑ i,φ (R i) * D^[i.val] y) ∈ S := by
    have he : (0,∑ i,φ (R i) * D^[i.val] y) =
        ∑ i,(φ (R i) * D^[i.val] x,φ (R i) * D^[i.val] y) := by
      ext <;> simp only [Prod.fst_sum,Prod.snd_sum,h]
    rw [he]
    apply S.sum_mem
    intro i _
    obtain ⟨b,hb⟩ := hφ (R i)
    rw [hb,← Algebra.smul_def,← Algebra.smul_def]
    exact S.smul_mem b (hi _)
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  have hx := congrArg Prod.fst ha
  have hy := congrArg Prod.snd ha
  simp only [Finsupp.sum,Prod.fst_sum,Prod.snd_sum] at hx hy
  change ∑ i ∈ a.support, a i • δ^[i] x = 0 at hx
  change ∑ i ∈ a.support, a i • δ^[i] y = _ at hy
  simp only [Algebra.smul_def] at hx hy
  rw [← hy,← Finset.sum_attach]
  rw [← Finset.sum_attach] at hx
  exact ht (fun i : a.support => a i.val) Subtype.val hx

end
end BinomialPowerSums.SeedGalois
