import BinomialPowerSums.OrdinaryEndpointRoot

/-! # Characteristic divisibility on the cyclotomic endpoint orbits

A recurrence with complex coefficients projects coefficientwise onto rational
coordinate recurrences. Recombining the finitely many coordinates appearing
in its leading column brings all the conjugate-root constraints back to the
original complex characteristic polynomial.
-/

namespace BinomialPowerSums

open Polynomial Finset Filter Moment Spectra

noncomputable section

private theorem projected_relation {M : ℕ} (u : ℕ → ℚ) (p : Fin (M+1) → ℂ[X])
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0)
    (φ : Module.Dual ℚ ℂ) :
    ∀ᶠ n : ℕ in atTop, ∑ j, (projectPoly φ (p j)).eval (n:ℚ)*u (n+j.val) = 0 := by
  filter_upwards [hu] with n H
  have he (j : Fin (M+1)) : φ ((p j).eval (n:ℂ)*(u (n+j.val):ℂ)) =
      (projectPoly φ (p j)).eval (n:ℚ)*u (n+j.val) := by
    rw [projectPoly_eval]
    simpa [Algebra.smul_def,mul_comm] using φ.map_smul (u (n+j.val)) ((p j).eval (n:ℂ))
  simpa only [map_sum,map_zero,he] using congrArg φ H

/-- A characteristic-root constraint on all rational recurrences also holds
for arbitrary complex recurrences on the same rational sequence. -/
theorem lift_characteristic_root {M D : ℕ} (u : ℕ → ℚ) (z : ℂ)
    (H : ∀ q : Fin (M+1) → ℚ[X], (∀ j, (q j).natDegree ≤ D) →
      (∀ᶠ n : ℕ in atTop, ∑ j, (q j).eval (n:ℚ)*u (n+j.val) = 0) → aeval z (leadingColumn q D) = 0)
    (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0) :
    (leadingColumn p D).IsRoot z := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let a := fun j : Fin (M+1) => (p j).coeff D
  let S := univ.biUnion (fun j => (b.repr (a j)).support)
  have hcol (i) : ∑ j, (b.coord i (a j) : ℂ) * z^j.val = 0 := by
    have hD (j : Fin (M+1)) : (projectPoly (b.coord i) (p j)).natDegree ≤ D :=
      natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by
        simp [coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt hk)])
    have he := H _ hD (projected_relation u p hu (b.coord i))
    have hcast (x : ℚ) : algebraMap ℚ ℂ x = (x:ℂ) := by simp
    simpa only [leadingColumn,map_sum,map_mul,map_pow,aeval_C,aeval_X,projectPoly_coeff,a,hcast] using he
  have ha (j : Fin (M+1)) : a j = ∑ i ∈ S, (b.coord i (a j):ℂ) * b i := by
    have hs : (b.repr (a j)).support ⊆ S := subset_biUnion_of_mem (fun k => (b.repr (a k)).support) (mem_univ j)
    have he := b.linearCombination_repr (a j)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
    change a j = ∑ i ∈ S, (b.repr (a j) i:ℂ) * b i
    rw [← sum_subset hs (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
    simpa [Algebra.smul_def] using he.symm
  change (leadingColumn p D).eval z = 0
  simp only [leadingColumn,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  change ∑ j, a j * z^j.val = 0
  calc
    _ = ∑ j, ∑ i ∈ S, b i * ((b.coord i (a j):ℂ)* z^j.val) := by
      apply sum_congr rfl
      intro j _
      conv_lhs => rw [ha j]
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => by ring)
    _ = ∑ i ∈ S, b i * ∑ j, (b.coord i (a j):ℂ)*z^j.val := by rw [sum_comm]; simp [mul_sum]
    _ = 0 := sum_eq_zero (fun i _ => by rw [hcol i,mul_zero])

private theorem cast_relation {M : ℕ} (u : ℕ → ℚ) (p : Fin (M+1) → ℚ[X])
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℚ)*u (n+j.val) = 0) :
    ∀ᶠ n : ℕ in atTop, ∑ j, ((p j).map (algebraMap ℚ ℂ)).eval (n:ℂ)*(u (n+j.val):ℂ) = 0 := by
  filter_upwards [hu] with n H
  have he (j : Fin (M+1)) : ((p j).map (algebraMap ℚ ℂ)).eval (n:ℂ) = ((p j).eval (n:ℚ):ℚ) := by
    rw [eval_map,eval₂_at_natCast]
    rfl
  simp_rw [he]
  exact_mod_cast H

private theorem projected_root {M D : ℕ} (p : Fin (M+1) → ℚ[X]) (z : ℂ)
    (h : (leadingColumn (fun j => (p j).map (algebraMap ℚ ℂ)) D).IsRoot z) :
    aeval z (leadingColumn p D) = 0 := by
  simpa [leadingColumn,IsRoot,eval_finsetSum,aeval_def,eval₂_finsetSum] using h

/-- Primitive ordinary phases are characteristic roots for arbitrary complex
coefficients, independently of the degree of the parameter polynomials. -/
theorem ordinary_coprime_characteristic_root {r M D : ℕ} (hr : 3 ≤ r)
    (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0)
    (k : ℕ) (hk : r.Coprime k) :
    (leadingColumn p D).IsRoot (ordinaryValue r k : ℂ) := by
  let u := fun n => (ordinary r n:ℚ)
  have hu' : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0 := by
    simpa only [u,Rat.cast_natCast] using hu
  refine lift_characteristic_root u _ ?_ p hd hu'
  intro q hq hrec
  let Cj := fun j : Fin (M+1) => (q j).map (algebraMap ℚ ℂ)
  have hd' (j : Fin (M+1)) : (Cj j).natDegree ≤ D := natDegree_map_le.trans (hq j)
  have hc : ∀ᶠ n : ℕ in atTop, ∑ j, (Cj j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0 := by
    simpa only [u,Rat.cast_natCast,Cj] using cast_relation u q hrec
  exact ordinary_conjugate_root (r:=r) (by omega)
    (projected_root q _ (ordinary_minimum_characteristic_root hr Cj hd' hc)) k hk

/-- Primitive alternating phases are characteristic roots even for recurrences
whose coefficients are arbitrary complex polynomials. -/
theorem alternating_coprime_characteristic_root {r M D : ℕ} (hr : 2 ≤ r)
    (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0)
    (k : ℕ) (hk : (2*r).Coprime (2*k+1)) :
    (leadingColumn p D).IsRoot (alternatingValue r k : ℂ) := by
  let u := fun n => (alternating r n:ℚ)
  have hu' : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0 := by
    simpa only [u,Rat.cast_intCast] using hu
  refine lift_characteristic_root u _ ?_ p hd hu'
  intro q hq hrec
  let Cj := fun j : Fin (M+1) => (q j).map (algebraMap ℚ ℂ)
  have hd' (j : Fin (M+1)) : (Cj j).natDegree ≤ D := natDegree_map_le.trans (hq j)
  have hc : ∀ᶠ n : ℕ in atTop, ∑ j, (Cj j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0 := by
    simpa only [u,Rat.cast_intCast,Cj] using cast_relation u q hrec
  exact alternating_conjugate_root (r:=r) (by omega)
    (projected_root q _ (alternating_dominant_characteristic_root hr Cj hd' hc)) k hk

/-- The full trigonometric spectral polynomial divides every leading column
at prime ordinary exponents. -/
theorem ordinary_prime_characteristic_dvd {r M D : ℕ} (hp : r.Prime)
    (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0) :
    (∏ k : Fin ((r+1)/2), (X - C (ordinaryValue r k : ℂ))) ∣ leadingColumn p D := by
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (Complex.ofReal_injective.comp (ordinary_injective r)))
  intro k
  apply dvd_iff_isRoot.mpr
  by_cases hk : k.val=0
  · simpa [hk,ordinaryValue,angle] using ordinary_dominant_characteristic_root r hp.pos p hd hu
  have hkr : k.val < r := by have := k.isLt; have := hp.two_le; omega
  have h3 : 3 ≤ r := by have := k.isLt; omega
  exact ordinary_coprime_characteristic_root h3 p hd hu k.val
    (hp.coprime_iff_not_dvd.mpr (fun h => hkr.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h)))

/-- Whenever the dominant alternating orbit covers all representatives, the
complete trigonometric characteristic divides every complex leading column. -/
theorem alternating_characteristic_dvd_of_coprime {r M D : ℕ} (hr : 2 ≤ r)
    (hcop : ∀ k : Fin (r/2), (2*r).Coprime (2*k.val+1))
    (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0) :
    (∏ k : Fin (r/2), (X-C (alternatingValue r k : ℂ))) ∣ leadingColumn p D := by
  apply Fintype.prod_dvd_of_coprime
    (pairwise_coprime_X_sub_C (Complex.ofReal_injective.comp (alternating_strictAnti r).injective))
  exact fun k => dvd_iff_isRoot.mpr (alternating_coprime_characteristic_root hr p hd hu k (hcop k))

/-- At the full predicted width, characteristic divisibility fixes the
whole top column up to its leading coefficient. -/
theorem characteristic_eq_of_width {m : ℕ} (v : Fin m → ℂ) (p : Fin (m+1) → ℂ[X]) (D : ℕ)
    (h : (∏ j, (X-C (v j))) ∣ leadingColumn p D) :
    leadingColumn p D = C (leadingColumn p D).leadingCoeff * ∏ j, (X-C (v j)) := by
  refine eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (v j))) h ?_
  have hv : (∏ j, (X-C (v j))).natDegree = m := by
      rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (v j))]
      simp
  rw [hv]
  exact natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ j.isLt))

/-- For prime ordinary exponents, the minimum-width top characteristic is
the stated spectral product times its leading coefficient. -/
theorem ordinary_prime_characteristic_eq {r D : ℕ} (hp : r.Prime)
    (p : Fin ((r+1)/2+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0) :
    leadingColumn p D = C (leadingColumn p D).leadingCoeff *
      ∏ k : Fin ((r+1)/2), (X-C (ordinaryValue r k : ℂ)) :=
  characteristic_eq_of_width _ p D (ordinary_prime_characteristic_dvd hp p hd hu)

/-- The same full leading column formula holds for the single-orbit
alternating exponents, including all primes and all powers of two. -/
theorem alternating_characteristic_eq_of_coprime {r D : ℕ} (hr : 2 ≤ r)
    (hcop : ∀ k : Fin (r/2), (2*r).Coprime (2*k.val+1))
    (p : Fin (r/2+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0) :
    leadingColumn p D = C (leadingColumn p D).leadingCoeff *
      ∏ k : Fin (r/2), (X-C (alternatingValue r k : ℂ)) :=
  characteristic_eq_of_width _ p D (alternating_characteristic_dvd_of_coprime hr hcop p hd hu)

end
end BinomialPowerSums
