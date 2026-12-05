import BinomialPowerSums.CentralBinomialGeometry
import BinomialPowerSums.TorusResidue

/-! # The ordinary exponent-one period

At exponent one every solution of a least recurrence has tail `c · 2^n`.
The finitely many remaining coefficients contribute a polynomial, so the
generating series is the expansion of a class on the base point itself.
-/

namespace BinomialPowerSums.ExponentOneGeometry
open CentralBinomialGeometry PeriodSubquotient RelativePeriodAlgebra PowerSeries
open scoped PowerSeries LaurentSeries
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
noncomputable section

open AlgebraicGeometry CategoryTheory in
/-- The identity model of the parameter field is smooth and proper. -/
theorem identity_smooth_proper :
    let f := 𝟙 (Spec (CommRingCat.of Base))
    Etale f ∧ Smooth f ∧ IsProper f := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Degree-zero cohomology and the parameter connection for the identity
scheme over the rational function field. -/
def pointConnection : Connection Base (affineDeRhamH0 Base Base) :=
  (TorusResidue.scalarConnection (K := Base)).restrict _ (fun _ _ ↦ Subsingleton.elim _ _)

/-- Expansion of an actual relative degree-zero cohomology class at zero. -/
def pointExpansion : affineDeRhamH0 Base Base →ₗ[Base] Expansion :=
  (Algebra.linearMap Base Expansion).comp (affineDeRhamH0Equiv Base Base).toLinearMap

theorem pointExpansion_injective_horizontal :
    Function.Injective pointExpansion ∧ pointConnection.Horizontal expansionConnection pointExpansion :=
  ⟨(algebraMap Base Expansion).injective.comp (affineDeRhamH0Equiv Base Base).injective,
    fun x ↦ (expansionDerivative_rational x.val).symm⟩

/-- The Laurent expansion of an eventually geometric sequence, with the
polynomial correction expressed over the rational function field. -/
theorem eventually_geometric_expansion (u : ℕ → ℚ) (c : ℚ)
    (h : ∀ᶠ n in Filter.atTop, u n = c * 2^n) :
    ∃ p : Polynomial ℚ,
      (algebraMap Base Expansion) ((p : Base) + RatFunc.C c / (1 - 2 * RatFunc.X)) =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let g : ℚ⟦X⟧ := Companions.geometric 2
  let f := PowerSeries.mk u - C c * g
  let p := trunc N f
  have hp : (p : ℚ⟦X⟧) = f := by
    ext n
    simp only [p, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · simp [f, g, coeff_C_mul, hN n (Nat.le_of_not_gt hn)]
  have hseries : PowerSeries.mk u = (p : ℚ⟦X⟧) + C c * g := by rw [hp]; simp [f]
  let ψ := HahnSeries.ofPowerSeries ℤ ℚ
  let φ := algebraMap Base Expansion
  have den : φ (1 - 2 * RatFunc.X) = ψ (1 - C 2 * PowerSeries.X) := by
    rw [show C (2 : ℚ) = (2 : ℚ⟦X⟧) from map_ofNat C 2]
    simp only [φ, ψ, map_sub, map_mul, map_one, map_ofNat, HahnSeries.ofPowerSeries_X]
    rw [show algebraMap Base Expansion RatFunc.X = HahnSeries.single 1 1 from RatFunc.coe_X]
  have hg : ψ g * φ (1 - 2 * RatFunc.X) = 1 := by
    rw [den, ← map_mul, Companions.geometric_mul_one_sub, map_one]
  have hc : φ (RatFunc.C c) = ψ (C c) := by
    rw [← RatFunc.algebraMap_C, ← Polynomial.coe_C]
    exact (RatFunc.coe_coe (Polynomial.C c)).symm
  have hpoly : φ (p : Base) = ψ (p : ℚ⟦X⟧) := (RatFunc.coe_coe p).symm
  refine ⟨p, ?_⟩
  change φ (_ + _ / _) = ψ _
  rw [map_add, map_div₀, hseries, map_add, map_mul, hpoly, hc, div_eq_mul_inv,
    inv_eq_of_mul_eq_one_left hg]

open Filter FactorCriterion in
/-- Every rational representative of every least ordinary exponent-one
recurrence is realized horizontally on the identity scheme. Its generating
series is the expansion of `p(z) + c/(1-2z)` in degree-zero cohomology. -/
theorem ordinary_one_geometric_origin {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0) (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary 1 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary 1 n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ (c : ℚ) (p : Polynomial ℚ) (a : affineDeRhamH0 Base Base),
      (∀ᶠ n in atTop, u n = c * 2^n) ∧ a.val = (p : Base) + RatFunc.C c / (1 - 2 * RatFunc.X) ∧
      pointExpansion a = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) ∧
      (pointConnection.cyclic a).map pointExpansion =
        expansionConnection.cyclic (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u)) := by
  obtain ⟨v, hv⟩ := (AperySpace.ordinary_minimal_solution_iff (s := 0) Q hl hm hf u).mp hu
  have h : (fun n ↦ ∑ j : Fin 1, v j * Companions.ordinaryCompanion 1 j.val n) =ᶠ[atTop] u :=
    Germ.coe_eq.mp hv
  have htail : ∀ᶠ n in atTop, u n = v 0 * 2^n := by
    filter_upwards [h] with n hn
    simpa [Companions.ordinaryCompanion_zero, ordinary_one] using hn.symm
  obtain ⟨p,hp⟩ := eventually_geometric_expansion u (v 0) htail
  let a : affineDeRhamH0 Base Base :=
    ⟨(p : Base) + RatFunc.C (v 0) / (1 - 2 * RatFunc.X), Subsingleton.elim _ _⟩
  refine ⟨v 0, p, a, htail, rfl, hp, ?_⟩
  rw [← hp]
  exact cyclic_map pointConnection expansionConnection pointExpansion pointExpansion_injective_horizontal.2 a

end
end BinomialPowerSums.ExponentOneGeometry
