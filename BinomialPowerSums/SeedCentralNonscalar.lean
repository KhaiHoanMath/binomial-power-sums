import BinomialPowerSums.MiddleConstituentPeriods
import BinomialPowerSums.TorusResidue
import BinomialPowerSums.SeedSharpOrders

/-! # The exponent-two seed is not a subquotient of the scalar connection

Its rank is one, but the central binomial series cannot be rational
because its square has odd degree at infinity. This distinguishes the
ambient torus alternative from the actual zero-dimensional hypersurface.
-/

namespace BinomialPowerSums.CentralBinomialGeometry

open PeriodSubquotient RelativePeriodAlgebra DifferentialBound HarmonicPeriods Polynomial
open scoped PowerSeries LaurentSeries Polynomial RatFunc HahnSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem central_not_rational (a : Base) :
    algebraMap Base Expansion a ≠ HahnSeries.ofPowerSeries ℤ ℚ seed := by
  intro he
  let p : ℚ[X] := 1 - C 4 * X
  have hp : p.natDegree = 1 := by
    have hd : (C (4 : ℚ) * X).natDegree = 1 := natDegree_C_mul_X _ (by norm_num)
    rw [show p = 1 - C 4 * X from rfl,natDegree_sub_eq_right_of_natDegree_lt
      (by rw [hd]; simp),hd]
  have hq : algebraMap ℚ[X] Base p * a^2 = 1 := by
    apply (algebraMap Base Expansion).injective
    rw [map_mul,map_pow,he,map_one]
    have hcoe : algebraMap Base Expansion (algebraMap ℚ[X] Base p) =
        HahnSeries.ofPowerSeries ℤ ℚ (p : PowerSeries ℚ) := (RatFunc.coe_coe p).symm
    rw [hcoe,← map_pow,← map_mul]
    have hpoly : (p : PowerSeries ℚ) = 1-4*PowerSeries.X := by
      simp [p,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
      exact map_ofNat PowerSeries.C 4
    rw [hpoly,seed_quadratic,map_one]
  have ha : a ≠ 0 := by intro hz; rw [hz] at hq; simp at hq
  have hd := (map_ne_zero_iff (algebraMap ℚ[X] Base)
    (RatFunc.algebraMap_injective ℚ)).mpr a.denom_ne_zero
  have heq : p * a.num^2 = a.denom^2 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul,map_pow,map_pow]
    rw [← RatFunc.num_div_denom a,div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero 2 hd),
      one_mul] at hq
    exact hq
  have hpn : p ≠ 0 := by intro h; simp [h] at hp
  have hdeg := congrArg natDegree heq
  rw [natDegree_mul hpn (pow_ne_zero _ (RatFunc.num_ne_zero ha)),hp,
    natDegree_pow,natDegree_pow] at hdeg
  omega

/-- A series whose actual derivative module is a horizontal subquotient
of the coefficient connection already belongs to the coefficient field. -/
theorem rational_of_scalar {f : PowerSeries ℚ}
    (h : (formalDerivativeConnection f).IsSubquotientOf
      (TorusResidue.scalarConnection («K» := Base))) :
    ∃ a : Base, algebraMap Base Expansion a = HahnSeries.ofPowerSeries ℤ ℚ f := by
  have hx : HahnSeries.ofPowerSeries ℤ ℚ f ∈ (formalJetMap f).range := by
    rw [formalJetMap_range_eq_cyclic]
    exact Submodule.subset_span ⟨0,rfl⟩
  obtain ⟨S,hS,p,hp,hs⟩ := h
  obtain ⟨y,hy⟩ := hs ⟨_,hx⟩
  change ∃ a : Base, algebraMap Base Expansion a =
    (⟨HahnSeries.ofPowerSeries ℤ ℚ f,hx⟩ : (formalJetMap f).range).val
  rw [← hy]
  by_cases hz : y.val = 0
  · have he : y = 0 := Subtype.ext hz
    exact ⟨0,by rw [he,map_zero,map_zero]; rfl⟩
  have h1 : (1 : Base) ∈ S := by
    simpa only [smul_eq_mul,inv_mul_cancel₀ hz] using S.smul_mem y.val⁻¹ y.prop
  let e : S := ⟨1,h1⟩
  have he : ((TorusResidue.scalarConnection («K» := Base)).restrict S hS).deriv e = 0 := by
    apply Subtype.ext
    change Differential.deriv (1 : Base) = 0
    simp
  have hd : expansionDerivative (p e).val = 0 := by
    have hc := hp e
    rw [he,map_zero] at hc
    exact congrArg Subtype.val hc.symm
  obtain ⟨b,hb⟩ : ∃ b : Base, algebraMap Base Expansion b = (p e).val := by
    let q := C ((p e).val.coeff 0)
    refine ⟨algebraMap ℚ[X] Base q,?_⟩
    change ((q : Base) : Expansion) = _
    rw [← RatFunc.coe_coe, show q = C _ from rfl, Polynomial.coe_C, PowerSeries.coe_C]
    exact (expansion_constant hd).symm
  refine ⟨y.val*b,?_⟩
  have hy' : y.val • e = y := Subtype.ext (mul_one _)
  rw [map_mul,hb,← Algebra.smul_def]
  exact congrArg Subtype.val ((map_smul p y.val e).symm.trans (congrArg p hy'))

theorem central_nonscalar :
    ¬ (formalDerivativeConnection seed).IsSubquotientOf
      (TorusResidue.scalarConnection («K» := Base)) := by
  intro h
  obtain ⟨a,ha⟩ := rational_of_scalar h
  exact central_not_rational a ha

/-- Both least scalar modules at exponent two are nonscalar, including
equations differing by a nonzero rational leading coefficient. -/
theorem central_minimal_nonscalar {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary 2 k : ℚ), fun k => (alternating 2 k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (TorusResidue.scalarConnection («K» := Base)) := by
  intro h
  have he : PowerSeries.mk u = seed := by
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · simp [seed,ordinary_two]
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp [seed,alternating_two]
  let φ := minimalOperatorEquiv hμ hM hl
  have hh : (formalDerivativeConnection (PowerSeries.mk u)).IsSubquotientOf
      (TorusResidue.scalarConnection («K» := Base)) :=
    (Connection.IsSubquotientOf.of_surjective φ.toLinearMap
      (minimalOperatorEquiv_horizontal hμ hM hl) φ.surjective).trans h
  rw [he] at hh
  exact central_nonscalar hh

end
end BinomialPowerSums.CentralBinomialGeometry
