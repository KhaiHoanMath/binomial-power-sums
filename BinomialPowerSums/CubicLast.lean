import BinomialPowerSums.QuarticJetLogPair
import BinomialPowerSums.PrimeJetWronskian

/-! # The final Franel primitive over a differential field

Let a differential field of Laurent series contain the Franel seed.
If its primitive is transcendental, differentiating with respect to
that primitive separates the normalized second solution. Algebraicity
would give an Euler derivative with a forbidden constant coefficient.
-/

namespace BinomialPowerSums.QuarticJet.CubicLast

open PowerSeries PrimeJet CompanionJets Companions Franel
open LogPair (y)
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The weighted Wronskian is the primitive with zero constant term. -/
abbrev W3 : L := emb (liftQ PrimeJet.W)

private abbrev G : L := emb (liftQ secondarySeries)
private abbrev P : ℂ⟦X⟧ := parameter * cubic^2

private theorem lift_deriv (s : ℚ⟦X⟧) :
    liftQ (derivative ℚ s) = derivative ℂ (liftQ s) := by
  ext n
  simp [coeff_derivative]

private theorem primary_eq : liftQ primarySeries = cubic := by
  ext n
  simp [primarySeries,cubic]

private theorem parameter_eq : liftQ parameterPolynomial = parameter := by
  simp only [parameterPolynomial,parameter,map_mul,map_add,map_sub,map_one,map_ofNat,
    show liftQ X = X from by simp [liftQ]]

theorem δ_W3 : δ W3 = x * y := by
  rw [W3,δ_emb,← lift_deriv,deriv_W,primary_eq,map_mul]
  rfl

theorem δ_W3_mem {A : Set L} (hy : y ∈ field A) : δ W3 ∈ field A := by
  rw [δ_W3,← inc_Xr]
  exact (field A).mul_mem ((field A).algebraMap_mem Xr) hy

private theorem secondary_eq : jet (ordinaryCompanion 3 1) 0 = 12 * G := by
  have hc : mk (ordinaryCompanion 3 1) = 12 * secondarySeries := by
    rw [show (12 : ℚ⟦X⟧) = C 12 from (map_ofNat (C : ℚ →+* ℚ⟦X⟧) 12).symm]
    ext n
    rw [coeff_C_mul,secondarySeries,coeff_mk,coeff_mk,secondary]
    ring
  rw [← lift_derivatives,Function.iterate_zero_apply,hc]
  change emb (liftQ (12 * secondarySeries)) = _
  rw [map_mul,map_ofNat,map_mul,map_ofNat]

private theorem W3_eq : δ (G / y) * emb P = W3 := by
  have hy : y ≠ 0 := cubic_nonzero
  have hx : liftQ X = X := by simp [liftQ]
  have he : W3 = y * (emb parameter * δ G) - G * (emb parameter * δ y) := by
    simp only [W3,PrimeJet.W,map_sub,map_mul,hx,parameter_eq,lift_deriv,primary_eq,
      G,LogPair.y,δ_emb]
    ring
  rw [he,δ.leibniz_div,P,map_mul,map_pow]
  change _ * (emb parameter * y^2) = _
  simp only [smul_eq_mul]
  field_simp

private theorem P_mem {A : Set L} (hy : y ∈ field A) : emb P ∈ field A := by
  have he : emb parameter = inc ((1+Xr)*(1-8*Xr)) := by
    simp only [parameter,map_mul,map_sub,map_add,map_one,map_ofNat,inc_Xr,x]
  rw [P,map_mul,map_pow,he]
  exact (field A).mul_mem ((field A).algebraMap_mem _) ((field A).pow_mem hy 2)

private theorem G_div_alg {E : IntermediateField K L} (hy : y ∈ E)
    (ha : IsAlgebraic E (jet (ordinaryCompanion 3 1) 0)) : IsAlgebraic E (G / y) := by
  have h12 : IsAlgebraic E (12:L) := by
    exact isAlgebraic_algebraMap (A := L) (⟨12, E.natCast_mem 12⟩ : E)
  have he : G = jet (ordinaryCompanion 3 1) 0 / 12 := by
    rw [secondary_eq,mul_comm,mul_div_cancel_right₀ _ (by norm_num : (12:L) ≠ 0)]
  have hy' : IsAlgebraic E y := isAlgebraic_algebraMap (A := L) (⟨y,hy⟩ : E)
  rw [he,div_eq_mul_inv,div_eq_mul_inv]
  exact (ha.mul h12.inv).mul hy'.inv

/-- Over any differential field containing the primary solution,
transcendence of the primitive yields a second transcendental increment. -/
theorem top {A : Set L} (hδ : ∀ z ∈ A, δ z ∈ field A)
    (hy : y ∈ field A) (hW : Transcendental (field A) W3) :
    Transcendental (field (insert W3 A)) (jet (ordinaryCompanion 3 1) 0) := by
  obtain ⟨D,hd,hD,hA⟩ := over_partial hW
  intro halg
  have hi : field A ≤ field (insert W3 A) :=
    IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hcomm : δ (D (G/y)) = D (δ (G/y)) := by
    apply sub_eq_zero.mp
    rw [← Derivation.commutator_apply]
    apply hd.comm.alg (s := insert W3 A) _ (G_div_alg (hi hy) halg)
    intro z hz
    rw [Derivation.commutator_apply]
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · rw [hD,Derivation.map_one_eq_zero,hA _ (δ_W3_mem hy),sub_zero]
    · rw [hA _ (IntermediateField.subset_adjoin _ _ hz),map_zero,hA _ (hδ z hz),sub_zero]
  have h := congrArg D W3_eq
  rw [D.leibniz,hA _ (P_mem hy),smul_zero,zero_add,smul_eq_mul,hD,← hcomm,mul_comm] at h
  exact no_primitive P (by simp [P,parameter,cubic]) (D (G/y)) h

end
end BinomialPowerSums.QuarticJet.CubicLast
