import BinomialPowerSums.MiddleConstituentEvaluation
import BinomialPowerSums.PrincipalAnnihilator
import BinomialPowerSums.SeedTranscendence
import BinomialPowerSums.TensorChainsDescent

/-! # A finite-spectrum obstruction for transcendental power series

For a rational Taylor series the least scalar operator module carries
a canonical scalar solution over ℚ((z)). Its value on the identity
class is the given series. By the degree-zero algebraicity theorem,
transcendence excludes a subquotient on every finite field spectrum.
For both families, a least scalar operator occurs on a finite field
spectrum exactly at exponent two among exponents at least two.
-/

namespace BinomialPowerSums.CentralBinomialGeometry
open PeriodSubquotient RelativePeriodAlgebra DifferentialBound HarmonicPeriods
open scoped PowerSeries LaurentSeries Polynomial RatFunc HahnSeries
noncomputable section
attribute [local instance 2500] algBaseExpansion algBaseCover modRatExpansion
attribute [local instance] rationalParameter
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local instance : Differential Expansion := ⟨expansionDerivative.restrictScalars ℤ⟩
local instance : DifferentialAlgebra Base Expansion := ⟨expansionDerivative_rational⟩

/-- A Laurent series killed by differentiation has only its constant term. -/
theorem expansion_constant {x : Expansion} (h : expansionDerivative x = 0) :
    x = HahnSeries.C (x.coeff 0) := by
  ext i
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hi : i = 0
  · simp [hi]
  have he := coeff_expansionDerivative x (i - 1)
  rw [h, HahnSeries.coeff_zero, sub_add_cancel, Int.cast_sub, Int.cast_one, sub_add_cancel] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hi)
  simp [hi, hz]

local instance : Differential.ContainConstants Base Expansion where
  mem_range_of_deriv_eq_zero {x} h := by
    let p := Polynomial.C (x.coeff 0)
    refine ⟨algebraMap (Polynomial ℚ) Base p, ?_⟩
    change ((p : Base) : Expansion) = x
    rw [← RatFunc.coe_coe, show p = Polynomial.C _ from rfl, Polynomial.coe_C, PowerSeries.coe_C]
    exact (expansion_constant h).symm

/-- The original series is algebraic if its minimal module occurs
on a finite-dimensional connection separated by finite evaluations. -/
theorem algebraic_of_finite_points {V : Type} [AddCommGroup V] [Module Base V]
    [FiniteDimensional Base V] {D : Connection Base V} (hd : D.SeparatedByFinitePoints)
    {μ : ℕ} {f : PowerSeries ℚ}
    (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M f) (hl : M (Fin.last μ) ≠ 0)
    (hD : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D) :
    IsAlgebraic Base (HahnSeries.ofPowerSeries ℤ ℚ f) := by
  let φ := minimalOperatorEquiv hμ hM hl
  have hF : (formalDerivativeConnection f).IsSubquotientOf D :=
    (Connection.IsSubquotientOf.of_surjective φ.toLinearMap
      (minimalOperatorEquiv_horizontal hμ hM hl) φ.surjective).trans hD
  have hg : (formalDerivativeConnection f).IsSolution (formalJetMap f).range.subtype :=
    fun _ => rfl
  have hx : HahnSeries.ofPowerSeries ℤ ℚ f ∈ (formalJetMap f).range := by
    rw [formalJetMap_range_eq_cyclic]
    exact Submodule.subset_span ⟨0,rfl⟩
  exact hd.algebraic hF hg ⟨_,hx⟩

private def extendCoefficients : Expansion →+* LaurentSeries ℂ where
  toFun x := x.map (Rat.castHom ℂ)
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one (Rat.castHom ℂ).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (Rat.castHom ℂ).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Rat.castHom ℂ).toNonUnitalRingHom

private theorem extend_series (f : PowerSeries ℚ) :
    extendCoefficients f = (PowerSeries.map (Rat.castHom ℂ) f : PowerSeries ℂ) := by
  ext i
  change Rat.castHom ℂ ((f : Expansion).coeff i) = _
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_map]
  split <;> simp

private theorem extend_parameter :
    (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)).comp PrincipalAnnihilator.ofRational =
      extendCoefficients.comp (algebraMap Base Expansion) := by
  have hp (p : Polynomial ℚ) :
      (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))
        (PrincipalAnnihilator.ofRational (algebraMap (Polynomial ℚ) Base p)) =
      extendCoefficients (algebraMap Base Expansion (algebraMap (Polynomial ℚ) Base p)) := by
    rw [PrincipalAnnihilator.ofRational_poly]
    change (((p.map (Rat.castHom ℂ)) : RatFunc ℂ) : LaurentSeries ℂ) =
      extendCoefficients ((p : Base) : Expansion)
    rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, extend_series, Polynomial.polynomial_map_coe]
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply, RingHom.comp_apply, ← a.num_div_denom]
  simp only [map_div₀, hp]

/-- A transcendental complex series with rational coefficients cannot
be represented on a connection separated by finite point evaluations. -/
theorem not_finite_points_of_transcendental {V : Type} [AddCommGroup V] [Module Base V]
    [FiniteDimensional Base V] {D : Connection Base V} (hd : D.SeparatedByFinitePoints)
    {μ : ℕ} {u : ℕ → ℚ}
    (ht : Transcendental (RatFunc ℂ) (CompanionJets.series u))
    (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D := by
  intro h
  have ha := algebraic_of_finite_points hd hμ hM hl h
  have he : extendCoefficients (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u)) =
      CompanionJets.series u := by
    rw [extend_series, CompanionJets.series]
    apply congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
    ext n
    simp
  apply ht
  rw [← he]
  exact ha.ringHom_of_comp_eq _ _ PrincipalAnnihilator.ofRational.injective extend_parameter

/-- The degree-zero obstruction on a finite field spectrum. -/
theorem not_finite_spectrum_of_transcendental (L : Type) [Field L] [Algebra Base L]
    [FiniteDimensional Base L] {μ : ℕ} {u : ℕ → ℚ}
    (ht : Transcendental (RatFunc ℂ) (CompanionJets.series u))
    (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf (fieldH0 L) := by
  have := fieldH0_finite L
  exact not_finite_points_of_transcendental (fieldH0_separated L) ht hμ hM hl

open AlgebraicGeometry CategoryTheory UniversalExterior ParameterCotangent in
/-- A reduction of the degree-zero exclusion for a smooth scheme.
The geometric inputs are finite-dimensionality and the local absolute
differential identity on reduced finite-type affine charts. -/
theorem higher_seeds_exclude_degree_zero_of_charts {r : ℕ} (hr : 3 ≤ r)
    {u : ℕ → ℚ} (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    {X : Scheme.{0}} (p : X ⟶ Spec (.of Base)) [Smooth p]
    [FiniteDimensional Base (DivisorialLog.hypercohomology (sheafDeRhamComplex p) 0)]
    (hd : (gaussManinConnection p 0).DetectedOnAffineCharts) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p 0) := by
  refine not_finite_points_of_transcendental hd.separates ?_ hμ hM hl
  rcases Set.mem_insert_iff.mp hu with h | h
  · rw [h]
    exact LucasRelations.ordinary_transcendental hr
  · rw [Set.mem_singleton_iff.mp h]
    exact LucasRelations.alternating_transcendental hr

/-- A least monic scalar equation with a finite-spectrum realization. -/
def FiniteSpectrumSeed (u : ℕ → ℚ) : Prop :=
  ∃ μ : ℕ, IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ ∧
    ∃ M : Fin (μ+1) → Base, M (Fin.last μ) = 1 ∧ RationalOperatorAnnihilates M (PowerSeries.mk u) ∧
      ∃ (L : Type) (_ : Field L) (_ : Algebra Base L) (_ : FiniteDimensional Base L),
        (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf (fieldH0 L)

theorem not_finiteSpectrumSeed {u : ℕ → ℚ}
    (ht : Transcendental (RatFunc ℂ) (CompanionJets.series u)) : ¬ FiniteSpectrumSeed u := by
  rintro ⟨μ,hμ,M,hl,hM,L,_,_,_,hD⟩
  exact not_finite_spectrum_of_transcendental L ht hμ hM (by rw [hl]; exact one_ne_zero) hD

theorem two_finiteSpectrumSeed (u : ℕ → ℚ)
    (hu : PowerSeries.mk u ∈ ({PowerSeries.mk (fun i => (ordinary 2 i : ℚ)),
      PowerSeries.mk (fun i => (alternating 2 i : ℚ))} : Set (PowerSeries ℚ))) :
    FiniteSpectrumSeed u := by
  obtain ⟨M,hl,hM,_,hD⟩ := two_minimal_operator_realization
  obtain ⟨hμ,hm⟩ := hM _ hu
  exact ⟨1,hμ,M,hl,hm,cover,inferInstance,inferInstance,inferInstance,
    (hD.trans kernel_subquotient).trans cover_subquotient⟩

/-- Among ordinary seeds of exponent at least two, the exponent-two
seed is precisely the one admitting a finite-spectrum realization. -/
theorem ordinary_finite_spectrum_iff {r : ℕ} (hr : 2 ≤ r) :
    FiniteSpectrumSeed (fun i => (ordinary r i : ℚ)) ↔ r = 2 := by
  constructor
  · intro h
    by_contra he
    exact not_finiteSpectrumSeed (LucasRelations.ordinary_transcendental (by omega : 3 ≤ r)) h
  · rintro rfl
    exact two_finiteSpectrumSeed _ (by simp)

/-- The finite-spectrum criterion for the normalized alternating seeds. -/
theorem alternating_finite_spectrum_iff {r : ℕ} (hr : 2 ≤ r) :
    FiniteSpectrumSeed (fun i => (alternating r i : ℚ)) ↔ r = 2 := by
  constructor
  · intro h
    by_contra he
    exact not_finiteSpectrumSeed (LucasRelations.alternating_transcendental (by omega : 3 ≤ r)) h
  · rintro rfl
    exact two_finiteSpectrumSeed _ (by simp)

/-- Existence of a least monic scalar equation and the obstruction to
realizing its module in degree zero on any finite field spectrum. -/
def ExcludesFiniteSpectra (u : ℕ → ℚ) (bound : ℕ) : Prop :=
  ∃ μ ≤ bound, IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ ∧
    ∃ M : Fin (μ+1) → Base, M (Fin.last μ) = 1 ∧ RationalOperatorAnnihilates M (PowerSeries.mk u) ∧
      ∀ (L : Type) [Field L] [Algebra Base L] [FiniteDimensional Base L],
        ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf (fieldH0 L)

private theorem excludes_of_bound {u : ℕ → ℚ} {b : ℕ}
    (hb : HasRationalOrderAtMost b (PowerSeries.mk u)) (h : ¬ FiniteSpectrumSeed u) :
    ExcludesFiniteSpectra u b := by
  classical
  have he : ∃ n, HasRationalOrderAtMost n (PowerSeries.mk u) := ⟨b,hb⟩
  have hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} (Nat.find he) :=
    ⟨Nat.find_spec he, fun _ hn => Nat.find_min' he hn⟩
  obtain ⟨M, ⟨hl,hM⟩,_⟩ := existsUnique_monic_of_least hμ
  refine ⟨_, hμ.2 hb, hμ, M, hl, hM, ?_⟩
  intro L _ _ _ hD
  exact h ⟨_,hμ,M,hl,hM,L,inferInstance,inferInstance,inferInstance,hD⟩

/-- Unconditional joint exclusion for all the higher seeds of both signs. -/
theorem higher_seeds_exclude_finite_spectra {r : ℕ} (hr : 3 ≤ r) :
    ExcludesFiniteSpectra (fun n => (ordinary r n : ℚ)) ((r+1)^2/8) ∧
    ExcludesFiniteSpectra (fun n => (alternating r n : ℚ)) (r^2/4) := by
  have h₂ : 2 ≤ r := by omega
  exact ⟨excludes_of_bound (TensorChains.ordinary_order_upper r h₂)
    (not_finiteSpectrumSeed (LucasRelations.ordinary_transcendental hr)),
    excludes_of_bound (TensorChains.alternating_order_upper r h₂)
    (not_finiteSpectrumSeed (LucasRelations.alternating_transcendental hr))⟩

end
end BinomialPowerSums.CentralBinomialGeometry
