import BinomialPowerSums.QuarticJetField
import BinomialPowerSums.SeedLogResidue
import BinomialPowerSums.SeedLogDerivative
import BinomialPowerSums.PrimeJetFranelJets

/-! # The two independent quartic seed coordinates

The Lucas logarithmic derivative theorem supplies the transcendental
Riccati coordinate. Algebraicity of the seed over it would give a
first-order Euler equation with a nonzero obstruction at the origin.
-/

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

theorem no_plus {y : L} (he : δ y = a*y + 1/f) : False := by
  have hz : constantCoeff (p₀ : ℂ⟦X⟧) = 0 := by
    apply linear_residue (P := p₀*f₀) (A := u₀*f₀) (y := y) (by simp) (by simp)
    change emb _ * δ y = _
    rw [map_mul,map_mul,emb_p,emb_f,emb_u,he,a]
    field_simp [p_ne,f_ne]
  simp at hz

theorem no_minus {y : L} (he : δ y = 1/(p*f) - a*y) : False := by
  have hz : constantCoeff (1 : ℂ⟦X⟧) = 0 := by
    apply linear_residue (P := p₀*f₀) (A := -(u₀*f₀)) (y := y) (by simp) (by simp)
    change emb _ * δ y = _
    rw [map_mul,map_neg,map_mul,emb_p,emb_f,emb_u,map_one,he,a]
    field_simp [p_ne,f_ne]
    ring
  simp at hz

theorem t_transcendental : Transcendental K t := by
  have ht : Transcendental K (laurentD f / f) :=
    LucasRelations.seed_log_transcendental (.ordinary 1)
  intro h
  apply ht
  rw [show laurentD f / f = (inc Xr)⁻¹*t by
    rw [t,inc_Xr,δ,Derivation.smul_apply,smul_eq_mul,← mul_div_assoc,inv_mul_cancel_left₀ x_ne]]
  exact (isAlgebraic_algebraMap Xr).inv.mul h

theorem d_t {D : Derivation ℤ L L} (hd : Over D) (ht : D t = 1) :
    ⁅δ,D⁆ t = a + t := by
  rw [Derivation.commutator_apply,ht,Derivation.map_one_eq_zero,δ_t,map_sub,map_sub,
    hd.b_zero,D.leibniz,hd.a_zero,D.leibniz_div,D.leibniz_pow,ht,deriv_ofNat D 2]
  norm_num [smul_eq_mul]
  ring

theorem f_transcendental : Transcendental (IntermediateField.adjoin K {t}) f := by
  obtain ⟨D,ht,hd⟩ := partial_exists t_transcendental
  change Over D at hd
  let A := ⁅δ,D⁆ - (a+t) • D
  have hA : Over A := by
    intro c
    simp only [A,Derivation.sub_apply,Derivation.smul_apply,hd c,hd.comm c,smul_zero,sub_zero]
  intro h
  have h₀ : A f = 0 := by
    apply hA.alg _ h
    rintro _ (rfl : _ = t)
    simp only [A,Derivation.sub_apply,Derivation.smul_apply,d_t hd ht,ht,smul_eq_mul,mul_one,sub_self]
  simp only [A,Derivation.sub_apply,Derivation.smul_apply,Derivation.commutator_apply,δ_f,
    D.leibniz,ht,smul_eq_mul] at h₀
  apply no_plus (y := D f / f^2)
  rw [δ.leibniz_div,δ.leibniz_pow,δ_f]
  simp only [smul_eq_mul]
  field_simp [f_ne]
  linear_combination f^2 * h₀

/-- Both prescribed initial derivatives are independent. -/
theorem seed_independent :
    AlgebraicIndependent K (fun i : Fin 2 ↦ jet (Companions.ordinaryCompanion 4 0) i.val) := by
  apply pair_independent _ Xr t t_transcendental _ f_transcendental
  rw [t,δ,Derivation.smul_apply,smul_eq_mul,inc_Xr]
  change x * laurentD (jet _ 0) / _ = _
  rw [laurentD_jet]
  rfl

end
end BinomialPowerSums.QuarticJet
