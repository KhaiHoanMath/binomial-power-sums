import BinomialPowerSums.PrimeJetFranelQuotient
import BinomialPowerSums.PrimeJetResidue
import BinomialPowerSums.PrimeJetRiccati
import BinomialPowerSums.FranelTraceEquation

/-! # The two initial jets of the Franel seed are algebraically independent

The self-adjoint equation gives a Riccati coordinate. Boundary growth
proves its transcendence. Algebraicity of the seed over this coordinate
would produce a Laurent derivative with a simple pole of nonzero residue.
-/

namespace BinomialPowerSums.PrimeJet

open PowerSeries CompanionJets
open scoped PowerSeries LaurentSeries RatFunc IntermediateField.algebraAdjoinAdjoin
noncomputable section

theorem pair_independent {K L : Type} [Field K] [Field L] [Algebra K L]
    (u : Fin 2 → L) (A : K) (t : L)
    (ht : Transcendental K t) (he : t = algebraMap K L A * u 1 / u 0)
    (hu : Transcendental (IntermediateField.adjoin K {t}) (u 0)) : AlgebraicIndependent K u := by
  let x (_ : Unit) := t
  let y (_ : Unit) := u 0
  have hx : AlgebraicIndependent K x := algebraicIndependent_unique_type_iff.mpr ht
  have hy : AlgebraicIndependent (IntermediateField.adjoin K {t}) y := algebraicIndependent_unique_type_iff.mpr hu
  have hj := hx.sumElim_of_tower (S := (IntermediateField.adjoin K {t})) (by
    rintro _ ⟨_,rfl⟩
    exact ⟨IntermediateField.AdjoinSimple.gen K t,rfl⟩) hy
  have hz : AlgebraicIndependent K y := hj.comp Sum.inl Sum.inl_injective
  have htr : Transcendental (Algebra.adjoin K (Set.range y)) t := by
    have hh := hj.transcendental_adjoin (i := Sum.inr ()) (s := {Sum.inl ()}) (by simp)
    rw [Set.image_singleton] at hh
    rw [show Set.range y = {u 0} by ext z; simp [y]]
    exact hh
  let B := Algebra.adjoin K (Set.range y)
  have hv : Transcendental B (u 1) := by
    intro h
    have hm : IsAlgebraic B (algebraMap K L A) :=
      isAlgebraic_algebraMap (A := L) (⟨_, B.algebraMap_mem A⟩ : B)
    have hn : IsAlgebraic B (u 0) :=
      isAlgebraic_algebraMap (A := L) (⟨_, Algebra.subset_adjoin (Set.mem_range_self ())⟩ : B)
    apply htr
    rw [he, div_eq_mul_inv]
    exact (hm.mul h).mul hn.inv
  have hpair := (hz.option_iff_transcendental (u 1)).mpr hv
  let e (i : Fin 2) : Option Unit := if i = 0 then some () else none
  have hinj : Function.Injective e := by intro i j; fin_cases i <;> fin_cases j <;> simp [e]
  convert! hpair.comp e hinj using 1
  funext i
  fin_cases i <;> rfl

def parameter : ℂ⟦X⟧ := (1 + X) * (1 - 8*X)

private def varX := ((Polynomial.X : Polynomial ℂ) : RatFunc ℂ)
private def A := varX * ((1+varX) * (1-8*varX))
private def B := 2 + 8*varX
private abbrev incl := algebraMap (RatFunc ℂ) (LaurentSeries ℂ)

private theorem varX_map : incl varX = emb X := by
  change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
  rw [← RatFunc.coe_coe, Polynomial.coe_X]
  rfl

private theorem A_map : incl A = emb (X * parameter) := by
  simp only [A, parameter, map_mul, map_add, map_sub, map_one, map_ofNat, varX_map]

private theorem B_map : incl B = emb (2 + 8*X) := by
  simp only [B, map_add, map_mul, map_ofNat, varX_map]

theorem cubic_nonzero : emb cubic ≠ 0 := by
  apply (map_ne_zero_iff _ emb_injective).mpr
  intro h
  have hh := congrArg (coeff 0) h
  simp [cubic] at hh

private theorem A_nonzero : incl A ≠ 0 := by
  rw [A_map]
  apply (map_ne_zero_iff _ emb_injective).mpr
  apply mul_ne_zero X_ne_zero
  intro h
  have hh := congrArg constantCoeff h
  simp [parameter] at hh

private theorem lift_deriv (f : ℚ⟦X⟧) :
    liftQ (derivative ℚ f) = derivative ℂ (liftQ f) := by
  ext n
  simp [coeff_derivative]

theorem cubic_self_adjoint :
    laurentD (incl A * laurentD (emb cubic)) = incl B * emb cubic := by
  have he : liftQ Franel.primarySeries = cubic := by
    ext n
    simp [Franel.primarySeries,cubic]
  have hx : liftQ X = X := by simp [liftQ]
  have h := congrArg liftQ Franel.primary_self_adjoint
  simp only [Franel.parameterPolynomial, lift_deriv, map_mul, map_add, map_sub,
    map_one, map_ofNat, hx, he] at h
  rw [A_map, B_map, deriv_emb, ← map_mul, deriv_emb, ← map_mul]
  exact congrArg emb h

def T := incl A * laurentD (emb cubic) / emb cubic

private theorem T_transcendental : Transcendental (RatFunc ℂ) T := by
  have he : T * (emb cubic / emb regularized) = incl (varX * (1 + varX)) := by
    rw [T, A_map, deriv_emb, map_mul incl, map_add incl, map_one, varX_map]
    have hr : emb regularized ≠ 0 := regularized_ne_zero
    have h₁ := cubic_nonzero
    field_simp
    simp only [regularized, parameter, map_mul, map_add, map_one]
    ring
  have hprod : incl (varX * (1 + varX)) ≠ 0 := by
    rw [map_mul, map_add, map_one, varX_map, ← map_one emb, ← map_add, ← map_mul]
    apply (map_ne_zero_iff _ emb_injective).mpr
    apply mul_ne_zero X_ne_zero
    intro h
    have hh := congrArg constantCoeff h
    simp at hh
  have ht : T ≠ 0 := left_ne_zero_of_mul (he ▸ hprod)
  intro h
  apply cubic_quotient_transcendental
  change IsAlgebraic (RatFunc ℂ) (emb cubic / emb regularized)
  rw [show emb cubic / emb regularized = T⁻¹ * incl (varX * (1+varX)) by
    rw [← he, inv_mul_cancel_left₀ ht]]
  exact h.inv.mul (isAlgebraic_algebraMap _)

attribute [local instance 2000] Ring.toIntAlgebra

theorem cubic_over_riccati : Transcendental (IntermediateField.adjoin (RatFunc ℂ) {T}) (emb cubic) := by
  have ha := A_nonzero
  have hy := cubic_nonzero
  have he : laurentD (emb cubic) = incl A⁻¹ * T * emb cubic := by
    rw [T, map_inv₀]
    field_simp
  have hr : laurentD T = incl B - incl A⁻¹ * T^2 := by
    unfold T
    rw [laurentD.leibniz_div, cubic_self_adjoint, map_inv₀]
    simp only [smul_eq_mul]
    field_simp
  intro halg
  obtain ⟨r,h⟩ := riccati_primitive laurentD stable_ratfunc A⁻¹ B hy T_transcendental he hr halg
  apply no_primitive (parameter * cubic^2) (by simp [parameter,cubic]) r
  change laurentD r = incl A⁻¹ / emb cubic ^ 2 at h
  rw [h, map_inv₀, map_mul, map_pow]
  rw [A_map, map_mul] at ha ⊢
  obtain ⟨hx,hp⟩ := mul_ne_zero_iff.mp ha
  field_simp

/-- The seed contributes both prescribed derivatives in the ordinary
cubic case of §12, independently of every degree hypothesis. -/
theorem cubic_initial_jets :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Fin 2 ↦ jet (fun n ↦ (ordinary 3 n : ℚ)) i.val) := by
  have he : (mk fun n ↦ ((ordinary 3 n : ℚ) : ℂ)) = cubic := by
    ext n
    simp [cubic]
  apply pair_independent _ A T T_transcendental
  · simp only [jet, he, Fin.val_one, Fin.val_zero, Function.iterate_one, Function.iterate_zero_apply]
    rw [T, deriv_emb]
    rfl
  · simp only [jet, he, Fin.val_zero, Function.iterate_zero_apply]
    exact cubic_over_riccati

end
end BinomialPowerSums.PrimeJet
