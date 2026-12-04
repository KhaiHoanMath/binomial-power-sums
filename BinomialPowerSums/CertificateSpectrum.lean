import BinomialPowerSums.BackwardLeading
import BinomialPowerSums.ScaledCertificate
import BinomialPowerSums.LeadingNodes
import BinomialPowerSums.AlternatingCertificate

/-! # Spectral roots of the actual cleared recurrence coefficients -/

namespace BinomialPowerSums.Telescoping

open Polynomial Finset LeadingCertificate Spectra
noncomputable section

private theorem reverse_roots {m : ℕ} (a : Fin (m+1) → ℂ) (v : ℂ) (hv : v≠0)
    (h : ∑ i, a i/v^i.val=0) : ∑ i, a i*v^(m-i.val)=0 := by
  calc
    _ = ∑ i, v^m*(a i/v^i.val) := by
      apply sum_congr rfl
      intro i _
      field_simp
      have he := Nat.sub_add_cancel (show i.val≤m by have := i.isLt; omega)
      rw [mul_assoc,← pow_add,he]
    _ = 0 := by rw [←mul_sum,h,mul_zero]

private theorem top_bound {r p : ℕ} (T : ClearedCertificate r p) (hp : p≤1)
    (D : ℕ) (hD : ∀ i,(T.backward i).natDegree≤D) (i : Fin (width r p+1))
    (hi : (T.shifts i).map (algebraMap ℚ ℂ) ≠ 0) :
    ((T.shifts i).map (algebraMap ℚ ℂ)).natDegree+r*((2-p)*i.val)≤D := by
  have hi' : T.shifts i≠0 := by rintro h; simp [h] at hi
  rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,← T.backward_natDegree hp i hi']
  exact hD i

/-- Every ordinary spectral point is a root of the reversed leading column of a cleared certificate. -/
theorem ClearedCertificate.ordinary_reversed_root {r : ℕ} (T : ClearedCertificate r 1) (hr : 0<r)
    (D : ℕ) (hD : ∀ i,(T.backward i).natDegree≤D) (k : Fin ((r+1)/2)) :
    ∑ i, ((T.backward i).coeff D : ℂ)*(ordinaryValue r k : ℂ)^(width r 1-i.val)=0 := by
  let c (i : Fin (width r 1+1)) := (T.shifts i).map (algebraMap ℚ ℂ)
  let d (j : ℕ) := (T.weights j).map (algebraMap ℚ ℂ)
  let v : ℂ := ordinaryValue r k
  have hv : v≠0 := by dsimp [v]; exact_mod_cast ordinaryValue_ne_zero r k
  have h := ordinary_node_equation r D hr c T.indices d T.index_bound T.scaled_identity
    (fun i hi => by simpa [c] using top_bound T (by decide) D hD i hi) k
  apply reverse_roots _ v hv
  calc
    _ = (1/2 : ℂ)^D * ∑ i, topCoeff (c i) (r*i.val) D * (2^(r*i.val)/v^i.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [T.backward_top (by decide) i D (hD i)]
      norm_num [c,v]
      ring
    _ = 0 := by rw [h,mul_zero]

/-- All alternating spectral values occur in the leading column of the selected signed telescope. -/
theorem ClearedCertificate.alternating_reversed_root {r : ℕ} (T : ClearedCertificate r 0) (hr : 0<r)
    (D : ℕ) (hD : ∀ i,(T.backward i).natDegree≤D) (k : Fin (r/2)) :
    ∑ i, ((T.signedBackward i).coeff D : ℂ)*(alternatingValue r k : ℂ)^(width r 0-i.val)=0 := by
  let c (i : Fin (width r 0+1)) := (T.shifts i).map (algebraMap ℚ ℂ)
  let d (j : ℕ) := (T.weights j).map (algebraMap ℚ ℂ)
  let v : ℂ := alternatingValue r k
  have hv : v≠0 := by dsimp [v]; exact_mod_cast (alternatingValue_pos r k).ne'
  have h := alternating_node_equation r D hr c T.indices d T.index_bound T.scaled_identity
    (fun i hi => by simpa [c] using top_bound T (by decide) D hD i hi) k
  apply reverse_roots _ v hv
  calc
    _ = ∑ i, topCoeff (c i) (r*(2*i.val)) D * ((-1:ℂ)^i.val*2^(r*(2*i.val))/v^i.val) := by
      apply sum_congr rfl
      intro i _
      simp only [ClearedCertificate.signedBackward,coeff_C_mul,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_neg,Rat.cast_one]
      rw [T.backward_top (by decide) i D (hD i)]
      norm_num [c,v]
      ring
    _ = 0 := h

end

end BinomialPowerSums.Telescoping
