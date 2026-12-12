import BinomialPowerSums.DivisorialAdapted
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Smooth.Flat

/-! # Component ideals and the equation of a punctured chart

We read the complement of a family of closed subschemes from their
affine equations. Only the components through the chosen center need
equations, provided the other components are absent on the chart.
-/
namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Scheme.IdealSheafData
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- Each étale coordinate is a nonzerodivisor, including on disconnected charts. -/
theorem regular_of_etale_aeval {A : Type u} [CommRing A] [Algebra K A] {n : ℕ}
    (v : Fin n → A)
    (h : @Algebra.Etale _ _ _ _ (MvPolynomial.aeval (R := K) v).toRingHom.toAlgebra)
    (i : Fin n) : IsLeftRegular (v i) := by
  let P := MvPolynomial (Fin n) K
  let := (MvPolynomial.aeval (R := K) v).toRingHom.toAlgebra
  have : Algebra.Etale P A := h
  have hX : IsLeftRegular (MvPolynomial.X i : P) :=
    fun _ _ h => mul_left_cancel₀ (MvPolynomial.X_ne_zero i) h
  rw [← MvPolynomial.aeval_X (R := K) v i]
  exact IsSMulRegular.of_flat (R := P) (S := A) hX

/-- A reduced irreducible closed subscheme meeting the chart has a
prime ideal of sections there. This also applies to a chart in an open subscheme. -/
theorem prime_component_on_chart {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (Z : Closeds X) (hZ : IsIrreducible (Z : Set X)) (V : Y.affineOpens)
    {y : Y} (hy : y ∈ V.1) (hz : y ∈ ((vanishingIdeal Z).comap j).support) :
    (((vanishingIdeal Z).comap j).ideal V).IsPrime := by
  rw [support_comap] at hz
  have hyZ : j y ∈ (Z : Set X) := by
    rw [← coe_support_vanishingIdeal]
    exact hz
  let T : X.affineOpens := ⟨j ''ᵁ V.1, V.2.image_of_isOpenImmersion j⟩
  have hp : ((vanishingIdeal Z).ideal T).IsPrime := by
    rw [vanishingIdeal_ideal, ← PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime]
    apply hZ.preimage T.2.fromSpec.isOpenEmbedding
    rw [IsAffineOpen.range_fromSpec]
    exact ⟨j y, hyZ, (j.apply_mem_image_iff).mpr hy⟩
  rw [ideal_comap_of_isOpenImmersion]
  exact hp.comap _

/-- The complement of all components on the chart is the principal open
of the product, including the empty product when the boundary is absent. -/
theorem cut_of_component_equations {ι : Type u} (D : ι → X.IdealSheafData)
    (U : Opens X) (hU : ∀ y : X, y ∈ U ↔ ∀ i, y ∉ (D i).support)
    (V : X.affineOpens) (x : X) [Fintype {i : ι // x ∈ (D i).support}]
    (t : {i : ι // x ∈ (D i).support} → Γ(X, V.1))
    (he : ∀ i, (D i.val).ideal V = Ideal.span {t i})
    (ha : ∀ i, x ∉ (D i).support → (D i).comap V.1.ι = ⊤) :
    V.1 ⊓ U = X.basicOpen (∏ i, t i) := by
  ext y
  by_cases hy : y ∈ V.1
  · have hd (i : {i : ι // x ∈ (D i).support}) :
        y ∉ (D i.val).support ↔ IsUnit (X.presheaf.germ V.1 y hy (t i)) := by
      rw [mem_support_iff_of_mem (U := V) hy, he i, X.zeroLocus_span, X.zeroLocus_singleton]
      change ¬ (y ∉ X.basicOpen (t i)) ↔ _
      rw [not_not, X.mem_basicOpen _ _ hy]
    change y ∈ V.1 ∧ y ∈ U ↔ y ∈ X.basicOpen (∏ i, t i)
    rw [and_iff_right hy, hU, X.mem_basicOpen _ _ hy, map_prod, IsUnit.prod_univ_iff]
    refine ⟨fun h i => (hd i).mp (h _), fun h i => ?_⟩
    by_cases hi : x ∈ (D i).support
    · exact (hd ⟨i, hi⟩).mpr (h _)
    · intro hi'
      have hmem : (⟨y, hy⟩ : (V.1 : Scheme)) ∈ ((D i).comap V.1.ι).support := by
        rw [support_comap]
        exact hi'
      rw [ha i hi, support_top] at hmem
      exact hmem
  · exact iff_of_false (fun h => hy h.1) (fun h => hy (X.basicOpen_le _ h))

end
end BinomialPowerSums.DivisorialLog
