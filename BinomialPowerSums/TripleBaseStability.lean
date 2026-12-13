import BinomialPowerSums.TripleBase
import BinomialPowerSums.QuarticJetField
import BinomialPowerSums.PrimeJetFranelJets
import BinomialPowerSums.PrimeJetDixonJets
import BinomialPowerSums.SharedPrimeIndependence

/-! # Stability of the two cubic seed pairs and their Franel primitive

Both seed equations are in self-adjoint form. Their rational coefficients
express the second derivatives in the fields of the initial pairs.
The primitive has denominator height one, while the quartic companion
has height two at the same prime. This distinguishes the quartic
companion even over the field containing all seed derivatives and the
primitive.
-/

namespace BinomialPowerSums.QuarticJet.SeedTriple
open PowerSeries Filter PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

private theorem mem_x (s : Set L) : x ∈ field s := by
  rw [← inc_Xr]
  exact (field s).algebraMap_mem _

private theorem ordinary_eq : F3 = emb cubic := by
  unfold F3 series
  apply congrArg emb
  ext n
  simp [cubic]

private theorem alternating_eq : T3 = emb Dixon.cubic := by
  unfold T3 series
  apply congrArg emb
  ext n
  simp [Dixon.cubic]

private theorem second (y : L) (hy : y ∈ field A0) (hy' : laurentD y ∈ field A0)
    (c d : K) (hc : inc c ≠ 0)
    (he : laurentD (inc c * laurentD y) = inc d * y) :
    δ (laurentD y) ∈ field A0 := by
  obtain ⟨e,he'⟩ := stable_ratfunc c
  rw [laurentD.leibniz,smul_eq_mul,smul_eq_mul,he'] at he
  have h : inc c * laurentD (laurentD y) ∈ field A0 := by
    rw [eq_sub_of_add_eq he]
    exact sub_mem (mul_mem ((field A0).algebraMap_mem _) hy)
      (mul_mem hy' ((field A0).algebraMap_mem _))
  rw [δ,Derivation.smul_apply,smul_eq_mul]
  apply mul_mem (mem_x _)
  have hi : (inc c)⁻¹ ∈ field A0 := (field A0).inv_mem ((field A0).algebraMap_mem c)
  simpa only [inv_mul_cancel_left₀ hc] using mul_mem hi h

private theorem second_F3 : δ (laurentD F3) ∈ field A0 := by
  refine second F3 (IntermediateField.subset_adjoin _ _ (by simp [A0]))
    (IntermediateField.subset_adjoin _ _ (by simp [A0]))
    (Xr*((1+Xr)*(1-8*Xr))) (2+8*Xr) ?_ ?_
  · have he : inc (Xr*((1+Xr)*(1-8*Xr))) = emb (X*parameter) := by
      simp only [parameter,map_mul,map_add,map_one,map_sub,map_ofNat,inc_Xr,x]
    rw [he,map_ne_zero_iff _ emb_injective]
    apply mul_ne_zero X_ne_zero
    intro h
    have hc := congrArg constantCoeff h
    simp [parameter] at hc
  · rw [ordinary_eq]
    exact cubic_self_adjoint

private theorem second_T3 : δ (laurentD T3) ∈ field A0 := by
  refine second T3 (IntermediateField.subset_adjoin _ _ (by simp [A0]))
    (IntermediateField.subset_adjoin _ _ (by simp [A0]))
    (Xr*(1-27*Xr)) 6 ?_ ?_
  · have he : inc (Xr*(1-27*Xr)) = emb (X*Dixon.parameter) := by
      simp only [Dixon.parameter,map_mul,map_one,map_sub,map_ofNat,inc_Xr,x]
    rw [he,map_ne_zero_iff _ emb_injective]
    apply mul_ne_zero X_ne_zero
    intro h
    have hc := congrArg constantCoeff h
    simp [Dixon.parameter] at hc
  · rw [alternating_eq,map_ofNat]
    exact Dixon.cubic_self_adjoint

theorem δ_A0 : ∀ z ∈ A0, δ z ∈ field A0 := by
  intro z hz
  simp only [A0,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · rw [δ,Derivation.smul_apply,smul_eq_mul]
    exact mul_mem (mem_x _) (IntermediateField.subset_adjoin _ _ (by simp [A0]))
  · exact second_F3
  · rw [δ,Derivation.smul_apply,smul_eq_mul]
    exact mul_mem (mem_x _) (IntermediateField.subset_adjoin _ _ (by simp [A0]))
  · exact second_T3

theorem δ_W3 : δ W3 = x * F3 := by
  have hd : liftQ (derivative ℚ PrimeJet.W) = derivative ℂ (liftQ PrimeJet.W) := by
    ext n
    simp [coeff_derivative]
  have he : liftQ Franel.primarySeries = cubic := by ext n; simp [Franel.primarySeries,cubic]
  change δ (emb (liftQ PrimeJet.W)) = _
  rw [δ,Derivation.smul_apply,smul_eq_mul,deriv_emb,← hd,deriv_W,he,ordinary_eq]

theorem δ_W3_mem : δ W3 ∈ field A0 := by
  rw [δ_W3]
  exact mul_mem (mem_x _) (IntermediateField.subset_adjoin _ _ (by simp [A0]))

theorem δ_A : ∀ z ∈ A, δ z ∈ field A := by
  intro z hz
  have hle : field A0 ≤ field A :=
    IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  rcases Set.mem_insert_iff.mp hz with rfl|h
  · exact hle δ_W3_mem
  · exact hle (δ_A0 z h)

theorem g_over_seeds : Transcendental (field (insert W3 seeds)) g := by
  rw [g,← lift_mk]
  apply (SharedPrime.U_jump 3 (by decide : 0 < 1)).over_field tendsto_id
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|h
  · exact ⟨_,PrimeJet.W_mem,rfl⟩
  · exact SharedPrime.seeds_uniform _ _ z h

private theorem A0_seeds : A0 ⊆ seeds := by
  intro z hz
  simp only [A0,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨.ordinary 0,(Label.ordinary 0).seedIndex,rfl,0,rfl⟩
  · refine ⟨.ordinary 0,(Label.ordinary 0).seedIndex,rfl,1,?_⟩
    rw [← laurentD_jet _ 0]
    rfl
  · exact ⟨.alternating 0,(Label.alternating 0).seedIndex,rfl,0,rfl⟩
  · refine ⟨.alternating 0,(Label.alternating 0).seedIndex,rfl,1,?_⟩
    rw [← laurentD_jet _ 0]
    rfl

theorem g_transcendental : Transcendental (field (A ∪ {f,t})) g := by
  let E := field (insert W3 seeds)
  have hj (d : ℕ) : jet (ordinaryCompanion 4 0) d ∈ E :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _
      ⟨.ordinary 1,(Label.ordinary 1).seedIndex,rfl,d,rfl⟩)
  have hf : f ∈ E := hj 0
  have ht : t ∈ E := by
    rw [t,δ,Derivation.smul_apply,smul_eq_mul]
    have hd := hj 1
    rw [← laurentD_jet _ 0] at hd
    exact E.div_mem (mul_mem (mem_x _) hd) hf
  have hle : field (A ∪ {f,t}) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz|hz)
    · exact IntermediateField.subset_adjoin _ _ (Set.insert_subset_insert A0_seeds hz)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact hf
      · exact ht
  apply PrimeJet.transfer g_over_seeds
  intro b
  exact isAlgebraic_algebraMap (A := L) (⟨b.val,hle b.property⟩ : E)

end
end BinomialPowerSums.QuarticJet.SeedTriple
