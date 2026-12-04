import BinomialPowerSums.BackwardSymbol
import BinomialPowerSums.CertificateSpectrum
import BinomialPowerSums.OrdinaryOrders

/-! # The full characteristic polynomial of ordinary binomial power sums

Every complex polynomial recurrence has all the `λ_{r,k}` in its top-degree
column. At the least width the column is precisely a scalar multiple of
the ordinary integral spectral polynomial.
-/

namespace BinomialPowerSums

open Polynomial Finset Filter Telescoping Characteristic Spectra Moment
noncomputable section

/-- Each simple ordinary spectral root belongs to every eventual complex polynomial recurrence. -/
theorem ordinary_recurrence_spectral_root {r m D : ℕ} (hr : 0<r)
    (v : Fin (m+1) → ℂ[X]) (hd : ∀ i,(v i).natDegree≤D)
    (hv : ∀ᶠ n : ℕ in atTop, ∑ i, (v i).eval (n:ℂ)*(ordinary r (n+i.val):ℂ)=0)
    (k : Fin ((r+1)/2)) : (leadingColumn v D).IsRoot (ordinaryValue r k : ℂ) := by
  obtain ⟨T⟩ := exists_clearedCertificate r 1 hr (by decide)
  let f (n : ℕ) : ℚ := ordinary r n
  have hm : HasLeastRecurrenceOrder (fun n => (f n:ℂ)) (width r 1) := by
    simpa only [f,Rat.cast_natCast,width] using ordinary_least_order r hr
  apply OreSymbol.root_of_backward (f:=f) T.backward (T.backward_nonzero (by decide)) (T.ordinary_backward hr) hm
    (ordinaryValue r k : ℂ) (fun B hB _ => T.ordinary_reversed_root hr B hB k) v hd
  simpa only [f,Rat.cast_natCast] using hv

/-- The complete ordinary integral spectral polynomial divides the leading
characteristic polynomial of every recurrence, including nonminimal ones. -/
theorem ordinary_characteristic_dvd {r m D : ℕ} (hr : 0<r) (v : Fin (m+1) → ℂ[X])
    (hd : ∀ i,(v i).natDegree≤D)
    (hv : ∀ᶠ n : ℕ in atTop, ∑ i, (v i).eval (n:ℂ)*(ordinary r (n+i.val):ℂ)=0) :
    spectrumPolynomial ℂ r r 1 1 ∣ leadingColumn v D := by
  classical
  by_cases hz : leadingColumn v D=0
  · rw [hz]; exact dvd_zero _
  let S := spectrum ℂ r r 1 1
  change (S.val.map (fun a : ℂ => X-C a)).prod ∣ leadingColumn v D
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hz _).2
  apply Finset.val_le_iff_val_subset.mpr
  intro x hx
  obtain ⟨k,rfl⟩ := (mem_ordinary_spectrum_iff hr x).mp (show x∈S from hx)
  exact (mem_roots hz).2 (ordinary_recurrence_spectral_root hr v hd hv k)

/-- At the proved minimal shift width the top column equals a scalar
multiple of the product of the ordinary linear factors. -/
theorem ordinary_minimal_characteristic {r : ℕ} (hr : 0<r) (v : Fin ((r+1)/2+1) → ℂ[X])
    (hn : ∃ i,v i ≠ 0)
    (hv : ∀ᶠ n : ℕ in atTop, ∑ i, (v i).eval (n:ℂ)*(ordinary r (n+i.val):ℂ)=0) :
    ∃ c : ℂ, c≠0 ∧ leadingColumn v (OreSymbol.maxDegree v) =
      C c*∏ k : Fin ((r+1)/2), (X-C (ordinaryValue r k : ℂ)) := by
  let χ := leadingColumn v (OreSymbol.maxDegree v)
  have hχ : χ ≠ 0 := OreSymbol.column_ne_zero hn
  refine ⟨χ.leadingCoeff,leadingCoeff_ne_zero.mpr hχ,?_⟩
  rw [← ordinary_product hr]
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (spectrumPolynomial_monic ..)
    (ordinary_characteristic_dvd hr v (OreSymbol.degree_le_max v) hv)
  have hdeg : χ.natDegree≤(r+1)/2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [χ,OreSymbol.column_coeff,OreSymbol.extend,show ¬j<(r+1)/2+1 by omega]
  rw [ordinary_product hr,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simpa using hdeg

end

end BinomialPowerSums
