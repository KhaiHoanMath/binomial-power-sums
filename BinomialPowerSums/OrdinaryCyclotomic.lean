import BinomialPowerSums.CyclotomicOrders
import BinomialPowerSums.OrdinaryDominantRoot

/-! # The two endpoint orbits for ordinary sums at prime exponents -/

namespace BinomialPowerSums

open Polynomial Spectra Characteristic Moment Finset Filter

/-- All indices coprime to `r` give conjugates of the ordinary value at
index one. The zero-index orbit contains the rational value `2^r`. -/
theorem ordinary_conjugate_root {r : ℕ} (hr : 0 < r) {q : ℚ[X]}
    (hq : aeval (ordinaryValue r 1 : ℂ) q = 0) (j : ℕ) (hj : r.Coprime j) :
    aeval (ordinaryValue r j : ℂ) q = 0 := by
  let ζ := phase r ^ 2
  let f : ℚ[X] := (1 + X)^r
  let p := q.comp f
  have hp (k : ℕ) : aeval (ζ^k) p = aeval (ordinaryValue r k : ℂ) q := by
    change aeval _ (q.comp f) = _
    rw [aeval_comp]
    simp only [f, ζ, map_pow, map_add, map_one, aeval_X, ← pow_mul, ordinary_eval hr]
  have hω : IsPrimitiveRoot (phase r) (2*r) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζ : IsPrimitiveRoot ζ r := by
    simpa [ζ] using hω.pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 r)
  have hζ' := hζ.pow_of_coprime j hj.symm
  have h₀ : aeval ζ p = 0 := by simpa using (hp 1).trans hq
  have hdiv := minpoly.dvd ℚ ζ h₀
  rw [← cyclotomic_eq_minpoly_rat hζ hr, cyclotomic_eq_minpoly_rat hζ' hr] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  rw [← hp, hb, map_mul, minpoly.aeval, zero_mul]

/-- For prime `r`, the two ordinary endpoint orbits already fill the
trigonometric root list. -/
theorem ordinary_prime_degree_bound {r : ℕ} (hp : r.Prime) {q : ℚ[X]} (hq : q ≠ 0)
    (h₀ : aeval (ordinaryValue r 0 : ℂ) q = 0)
    (h₁ : aeval (ordinaryValue r 1 : ℂ) q = 0) : (r+1)/2 ≤ q.natDegree := by
  have h (k : Fin ((r+1)/2)) : aeval (ordinaryValue r k : ℂ) q = 0 := by
    by_cases hk : k.val = 0
    · simpa [hk] using h₀
    have hkr : k.val < r := by have := k.isLt; have := hp.two_le; omega
    exact ordinary_conjugate_root hp.pos h₁ k (hp.coprime_iff_not_dvd.mpr (fun h ↦
      hkr.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h)))
  have hB := ordinary_root_bound r (q.map (algebraMap ℚ ℂ)) (Polynomial.map_ne_zero hq)
    (fun k ↦ (eval_map_algebraMap q _).trans (h k))
  exact hB.trans natDegree_map_le

/-- The lower ordinary endpoint together with the dominant endpoint yields
the exact order in every prime exponent. -/
theorem ordinary_prime_least_of_endpoint (r : ℕ) (hp : r.Prime)
    (hmin : ∀ {M D : ℕ} (p : Fin (M+1) → ℂ[X]), (∀ j, (p j).natDegree ≤ D) →
      (∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0) →
      (leadingColumn p D).IsRoot (ordinaryValue r 1 : ℂ)) :
    HasLeastRecurrenceOrder (fun n ↦ (ordinary r n : ℂ)) ((r+1)/2) := by
  classical
  have hlo (m : ℕ) (hm : HasPolynomialRecurrence (fun n ↦ (ordinary r n : ℂ)) m) : (r+1)/2 ≤ m := by
    have hr : HasPolynomialRecurrence (fun n ↦ (ordinary r n : ℚ)) m :=
      HasPolynomialRecurrence.to_rational (by simpa using hm)
    obtain ⟨P,h0,_,N,H⟩ := hr
    let S := univ.filter (fun j : Fin (m+1) ↦ P j ≠ 0)
    obtain ⟨i,hi,hD⟩ := S.exists_max_image (fun j ↦ (P j).natDegree)
      (show S.Nonempty from ⟨0, by simpa [S] using h0⟩)
    let D := (P i).natDegree
    let Cj := fun j : Fin (m+1) ↦ (P j).map (algebraMap ℚ ℂ)
    let q := leadingColumn (fun j : Fin (m+1) ↦ P j) D
    have hh (j : Fin (m+1)) : (Cj j).natDegree ≤ D := by
      apply natDegree_map_le.trans
      by_cases hj : P j = 0
      · simp [hj]
      exact hD j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have hg : ∀ᶠ n : ℕ in atTop, ∑ j, (Cj j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have he (j : Fin (m+1)) : (Cj j).eval (n:ℂ) = ((P j).eval (n:ℚ) : ℚ) := by
        change eval _ (map _ _) = _
        rw [eval_map, eval₂_at_natCast]
        rfl
      simp_rw [he]
      exact_mod_cast (Fin.sum_univ_eq_sum_range _ _).trans (H n hn)
    have hroot (x : ℂ) (hx : (leadingColumn Cj D).IsRoot x) : aeval x q = 0 := by
      simpa [q, leadingColumn, IsRoot, Cj, eval_finsetSum, aeval_def, eval₂_finsetSum] using hx
    have hq : q ≠ 0 := by
      intro he
      have hz' := congrArg (fun v : ℚ[X] ↦ v.coeff i.val) he
      simp only [q, leadingColumn, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hz'
      have hs : (∑ j : Fin (m+1), if i.val=j.val then (P j).coeff D else 0) = (P i).coeff D := by
        rw [sum_eq_single i]
        · simp
        · intro j _ hji; simp [show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]
        · simp
      exact (leadingCoeff_ne_zero.mpr (mem_filter.mp hi).2) (hs.symm.trans hz')
    have hdegree : q.natDegree ≤ m := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp only [q, leadingColumn, finsetSum_coeff, coeff_C_mul_X_pow]
      exact sum_eq_zero fun j _ ↦ if_neg (by have := j.isLt; omega)
    apply (ordinary_prime_degree_bound hp hq _ (hroot _ (hmin Cj hh hg))).trans hdegree
    apply hroot
    have h := ordinary_dominant_characteristic_root r hp.pos Cj hh hg
    simpa [ordinaryValue, angle] using h
  obtain ⟨m,hm,hrec⟩ := ordinary_order_upper_bound (r := r) hp.pos
  have hc : HasPolynomialRecurrence (fun n ↦ (ordinary r n:ℂ)) m := by simpa using hrec.of_rational (K := ℂ)
  exact ⟨le_antisymm hm (hlo m hc) ▸ hc, fun m h ↦ hlo m h⟩

end BinomialPowerSums
