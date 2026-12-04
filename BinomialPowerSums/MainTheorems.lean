import BinomialPowerSums.AlternatingOrders
import BinomialPowerSums.AlternatingFullSpectrum
import BinomialPowerSums.OrdinaryCharacteristic
import BinomialPowerSums.PrincipalAnnihilator

/-! # Characteristic polynomials and companion bases of the minimal operators

The minimal width is known for every exponent in both families. Consequently
the common telescopers give the full characteristic of every minimal operator,
and the entire solution space of each minimal operator has the explicit
deformation companions as a basis.
-/

namespace BinomialPowerSums

open Polynomial Filter Finset Characteristic Spectra Moment Companions
open MinimalAnnihilator CommonBasis CompanionSolutionSpaces FactorCriterion

noncomputable section

/-- The full alternating integral spectral polynomial divides the characteristic
of every eventual polynomial recurrence over the complex numbers. -/
theorem alternating_characteristic_dvd {r m D : ℕ} (hr : 2≤r) (P : Fin (m+1) → ℂ[X])
    (hd : ∀ i, (P i).natDegree ≤ D)
    (hp : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(alternating r (n+i.val):ℂ)=0) :
    spectrumPolynomial ℂ r (2*r) (-1) (-1) ∣ leadingColumn P D := by
  rw [alternating_product (by omega : 0<r)]
  exact alternating_characteristic_dvd_of_least_order hr (alternating_least_order hr) P hd hp

/-- At minimal width the alternating characteristic is a nonzero scalar
times the product over all of its distinct trigonometric nodes. -/
theorem alternating_minimal_characteristic {r : ℕ} (hr : 2≤r) (P : Fin (r/2+1) → ℂ[X])
    (hn : ∃ i, P i ≠ 0)
    (hp : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(alternating r (n+i.val):ℂ)=0) :
    ∃ c : ℂ, c ≠ 0 ∧ leadingColumn P (OreSymbol.maxDegree P) =
      C c * ∏ k : Fin (r/2), (X-C (alternatingValue r k:ℂ)) := by
  exact ⟨_,leadingCoeff_ne_zero.mpr (OreSymbol.column_ne_zero hn),characteristic_eq_of_width _ _ _
    (alternating_characteristic_dvd_of_least_order hr (alternating_least_order hr) P
      (OreSymbol.degree_le_max P) hp)⟩

/-- The complex span of the germs represented by a finite rational family. -/
def companionSpan {q : ℕ} (u : Fin q → ℕ → ℚ) : Submodule ℂ (Germ (atTop : Filter ℕ) ℂ) :=
  Submodule.span ℂ (Set.range (fun i => ((fun n => (u i n:ℂ)) : Germ (atTop : Filter ℕ) ℂ)))

private theorem solves_of_span {d q : ℕ} (Q : Fin (d+1) → ℂ[X]) (u : Fin q → ℕ → ℚ)
    (hu : ∀ j, SolvesBackward Q (fun n => (u j n:ℂ))) (v : ℕ → ℂ)
    (hs : (v : Germ (atTop : Filter ℕ) ℂ) ∈ companionSpan u) : SolvesBackward Q v := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  have he := Germ.coe_eq.mp ((germ_combo c u).symm.trans hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_all.mpr hu,eventually_ge_atTop (N+d)] with n h hn
  calc
    ∑ i, (Q i).eval (n:ℂ)*v (n-i.val) =
        ∑ i, ∑ j, c j*((Q i).eval (n:ℂ)*(u j (n-i.val):ℂ)) := by
      apply sum_congr rfl
      intro i _
      rw [← hN (n-i.val) (by have := i.isLt; omega),mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [sum_comm]; simp only [← mul_sum,h,mul_zero,sum_const_zero]

private theorem kernel_basis {d : ℕ} (Q : Fin (d+1) → ℂ[X]) (hQ : ∃ i,Q i ≠ 0)
    (u : Fin d → ℕ → ℚ) (hu : ∀ j, SolvesBackward Q (fun n => (u j n:ℂ)))
    (hli : LinearIndependent ℂ (fun j => ((fun n => (u j n:ℂ)) : Germ (atTop : Filter ℕ) ℂ)))
    (f v : ℕ → ℂ) (hQf : SolvesBackward Q f) (hl : HasLeastRecurrenceOrder f d)
    (M : Coefficients) (hM : M d ≠ 0) (hf : Vanishes d M f) :
    Vanishes d M v ↔ (v : Germ (atTop : Filter ℕ) ℂ) ∈ companionSpan u := by
  let E := OreSymbol.extend Q
  have hback (w : ℕ → ℂ) : SolvesBackward Q w ↔ Vanishes d (forward d E) w := by
    rw [← backward_iff_forward]
    have he n : backwardAction d E w n = ∑ i, (Q i).eval (n:ℂ)*w (n-i.val) := by
      rw [backwardAction,← Fin.sum_univ_eq_sum_range]
      simp only [E,OreSymbol.extend_fin]
    simp only [SolvesBackward,he]
  have hfirst := (common_endpoints Q hQ _ hu hli).1
  have hend : forward d E d ≠ 0 := by
    rw [forward,Nat.sub_self]
    apply comp_X_add_C_ne_zero_iff.mpr
    change OreSymbol.extend Q (0 : Fin (d+1)).val ≠ 0
    rwa [OreSymbol.extend_fin]
  constructor
  · intro h
    exact span_of_common_backward Q hQ _ hu hli v ((hback v).mpr
      (solution_inclusion M hM (minimalWidth_of_least hl) hf h d _ ((hback f).mp hQf)))
  · intro h
    exact solution_inclusion _ hend (minimalWidth_of_least hl) ((hback f).mp hQf)
      ((hback v).mp (solves_of_span Q u hu v h)) d M hf

/-- A complex sequence solves a minimal polynomial recurrence of the ordinary
binomial sum exactly when its germ belongs to the span of the admissible
ordinary deformation companions. -/
theorem ordinary_solution_space {r : ℕ} (hr : 0<r) (M : Coefficients) (hM : M ((r+1)/2) ≠ 0)
    (hf : Vanishes ((r+1)/2) M (fun n => (ordinary r n:ℂ))) (v : ℕ → ℂ) :
    Vanishes ((r+1)/2) M v ↔ (v : Germ (atTop : Filter ℕ) ℂ) ∈
      companionSpan (fun j : Fin ((r+1)/2) => ordinaryCompanion r j.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨P,⟨a,ha⟩,hu,_⟩ := ordinary_common_basis s
  let j0 : Fin (((s+1)+1)/2) := ⟨0,by omega⟩
  exact kernel_basis (fun i => (P i).map (Rat.castHom ℂ)) ⟨a,Polynomial.map_ne_zero ha⟩ _
    (fun j => solves_cast (hu j)) (ordinaryCompanion_linearIndependent s _) _ v
    (by simpa [j0] using solves_cast (hu j0)) (ordinary_least_order _ hr) M hM hf

/-- The normalized alternating companion germs likewise span exactly the
solution space of every minimal polynomial recurrence of the alternating seed. -/
theorem alternating_solution_space {r : ℕ} (hr : 2≤r) (M : Coefficients) (hM : M (r/2) ≠ 0)
    (hf : Vanishes (r/2) M (fun n => (alternating r n:ℂ))) (v : ℕ → ℂ) :
    Vanishes (r/2) M v ↔ (v : Germ (atTop : Filter ℕ) ℂ) ∈
      companionSpan (fun j : Fin (r/2) => alternatingCompanion r j.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨P,⟨a,ha⟩,hu,_⟩ := alternating_common_basis s
  let j0 : Fin ((s+1)/2) := ⟨0,by omega⟩
  exact kernel_basis (fun i => (P i).map (Rat.castHom ℂ)) ⟨a,Polynomial.map_ne_zero ha⟩ _
    (fun j => solves_cast (hu j)) (alternatingCompanion_linearIndependent s) _ v
    (by simpa [j0] using solves_cast (hu j0)) (alternating_least_order hr) M hM hf

/-- The same ordinary companion basis for the principal monic operator over
the rational function field ℂ(n). -/
theorem ordinary_principal_solution_space {r : ℕ} (hr : 0<r)
    {L : Fin ((r+1)/2+1) → RatFunc ℂ}
    (h : PrincipalAnnihilator.IsPrincipal (fun n => (ordinary r n:ℂ)) L) (v : ℕ → ℂ) :
    Ann L v ↔ (v : Germ (atTop : Filter ℕ) ℂ) ∈
      companionSpan (fun j : Fin ((r+1)/2) => ordinaryCompanion r j.val) := by
  obtain ⟨M,hM,he⟩ := MinimalSolutionTransfer.clear_operator L
  exact (he v).symm.trans (ordinary_solution_space hr M ((hM (Fin.last _)).mpr
    (h.monic ▸ one_ne_zero)) ((he _).mpr h.annihilates) v)

/-- The same alternating companion basis for the principal monic operator
over the rational function field ℂ(n). -/
theorem alternating_principal_solution_space {r : ℕ} (hr : 2≤r)
    {L : Fin (r/2+1) → RatFunc ℂ}
    (h : PrincipalAnnihilator.IsPrincipal (fun n => (alternating r n:ℂ)) L) (v : ℕ → ℂ) :
    Ann L v ↔ (v : Germ (atTop : Filter ℕ) ℂ) ∈
      companionSpan (fun j : Fin (r/2) => alternatingCompanion r j.val) := by
  obtain ⟨M,hM,he⟩ := MinimalSolutionTransfer.clear_operator L
  exact (he v).symm.trans (alternating_solution_space hr M ((hM (Fin.last _)).mpr
    (h.monic ▸ one_ne_zero)) ((he _).mpr h.annihilates) v)

end
end BinomialPowerSums
