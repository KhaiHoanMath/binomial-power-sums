import BinomialPowerSums.TripleBase
import BinomialPowerSums.QuarticJetGeneration

/-! # Eleven prescribed jets for the two cubics and the ordinary quartic

The weighted Franel Wronskian and the five quartic coordinates lie in the
field of all derivatives of these three families. Independence of the eleven
coordinates forces equality at every step of any ordering of the five rows.
This recovers the specified derivative lengths and the basis of §12.
-/

namespace BinomialPowerSums.QuarticJet.Triple

open PowerSeries PrimeJet CompanionJets Companions Franel SeedTriple
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

private abbrev E := jetField triple

private theorem ord_mem (i : Fin 2) (k : ℕ) : jet (ordinaryCompanion 3 i.val) k ∈ E :=
  IntermediateField.subset_adjoin _ _
    ⟨⟨⟨Label.ordinary 0,Or.inl rfl⟩,i⟩,Set.mem_univ _,k,rfl⟩

private theorem alt_mem (k : ℕ) : jet (alternatingCompanion 3 0) k ∈ E :=
  IntermediateField.subset_adjoin _ _
    ⟨⟨⟨Label.alternating 0,Or.inr (Or.inr rfl)⟩,⟨0,by decide⟩⟩,Set.mem_univ _,k,rfl⟩

private theorem field_inclusion : jetField labels ≤ E := by
  apply IntermediateField.adjoin.mono
  rintro _ ⟨⟨r,i⟩,_,k,rfl⟩
  exact ⟨⟨⟨r.val,Or.inr (Or.inl r.property)⟩,i⟩,Set.mem_univ _,k,rfl⟩

local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private theorem primary_mem (d : ℕ) : emb (liftQ ((derivative ℚ)^[d] primarySeries)) ∈ E := by
  have he : primarySeries = mk (ordinaryCompanion 3 0) := by
    ext n
    simp [primarySeries]
  rw [he]
  exact (show emb (liftQ ((derivative ℚ)^[d] (mk (ordinaryCompanion 3 0)))) =
    jet (ordinaryCompanion 3 0) d from lift_derivatives _ d).symm ▸ ord_mem 0 d

private theorem secondary_mem (d : ℕ) :
    emb (liftQ ((derivative ℚ)^[d] secondarySeries)) ∈ E := by
  have he : 12 * (derivative ℚ)^[d] secondarySeries =
      (derivative ℚ)^[d] (mk (ordinaryCompanion 3 1)) := by
    induction d with
    | zero =>
      rw [Function.iterate_zero_apply,Function.iterate_zero_apply,
        show (12 : ℚ⟦X⟧) = C 12 from (map_ofNat (C : ℚ →+* ℚ⟦X⟧) 12).symm]
      ext n
      rw [coeff_C_mul,secondarySeries,coeff_mk,coeff_mk,secondary]
      ring
    | succ d ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,
        Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      have hc : derivative ℚ 12 = 0 := (derivative ℚ).map_natCast 12
      rw [hc,mul_zero,add_zero]
  have hm : emb (liftQ (12 * (derivative ℚ)^[d] secondarySeries)) ∈ E := by
    rw [he]
    exact (show emb (liftQ ((derivative ℚ)^[d] (mk (ordinaryCompanion 3 1)))) =
      jet (ordinaryCompanion 3 1) d from lift_derivatives _ d).symm ▸ ord_mem 1 d
  rw [map_mul,map_ofNat,map_mul,map_ofNat] at hm
  simpa only [inv_mul_cancel_left₀ (by norm_num : (12:L) ≠ 0)]
    using E.mul_mem (E.inv_mem (ofNat_mem E 12)) hm

/-- The primitive in the auxiliary tuple already belongs to the jet field. -/
theorem wronskian_mem : W3 ∈ jetField triple := by
  have hp : emb (liftQ (X * parameterPolynomial)) ∈ E := by
    have hx : liftQ X = X := by simp [liftQ]
    have hm : x ∈ E := by rw [← inc_Xr]; exact E.algebraMap_mem Xr
    simp only [parameterPolynomial,map_mul,map_add,map_sub,map_one,map_ofNat,hx]
    exact E.mul_mem hm (E.mul_mem (E.add_mem E.one_mem hm)
      (E.sub_mem E.one_mem (E.mul_mem (ofNat_mem E 8) hm)))
  change emb (liftQ PrimeJet.W) ∈ E
  unfold PrimeJet.W
  simp only [map_sub,map_mul] at hp ⊢
  exact E.sub_mem (E.mul_mem (primary_mem 0) (E.mul_mem hp (secondary_mem 1)))
    (E.mul_mem (secondary_mem 0) (E.mul_mem hp (primary_mem 1)))

abbrev eleven : Fin 11 → L :=
  ![F3,laurentD F3,T3,laurentD T3,W3,f,t,j,v,h,jet (ordinaryCompanion 3 1) 0]

set_option maxHeartbeats 500000 in
theorem eleven_mem (i : Fin 11) : eleven i ∈ jetField triple := by
  have hm (k : Fin 5) : (![f,t,j,v,h] k) ∈ E := field_inclusion (coordinates_mem k)
  fin_cases i
  · exact ord_mem 0 0
  · change laurentD (jet (ordinaryCompanion 3 0) 0) ∈ E
    rw [laurentD_jet]
    exact ord_mem 0 1
  · exact alt_mem 0
  · change laurentD (jet (alternatingCompanion 3 0) 0) ∈ E
    rw [laurentD_jet]
    exact alt_mem 1
  · exact wronskian_mem
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3
  · exact hm 4
  · exact ord_mem 1 0

theorem trdeg_lower (hi : AlgebraicIndependent K eleven) :
    11 ≤ Algebra.trdeg K (jetField triple) := by
  let z (i : Fin 11) : jetField triple := ⟨eleven i,eleven_mem i⟩
  have hz : AlgebraicIndependent K z := AlgebraicIndependent.of_comp (jetField triple).val hi
  simpa using hz.cardinalMk_le_trdeg

private def index : Fin 3 → triple :=
  ![⟨.ordinary 0,Or.inl rfl⟩,⟨.ordinary 1,Or.inr (Or.inl rfl)⟩,
    ⟨.alternating 0,Or.inr (Or.inr rfl)⟩]

private theorem index_bijective : Function.Bijective index := by
  constructor
  · intro i k h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases k <;> simp [index] at h' ⊢
  · rintro ⟨r,hr⟩
    rcases show r = .ordinary 0 ∨ r = .ordinary 1 ∨ r = .alternating 0 from hr with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem sum_lengths [Fintype triple] : (∑ i : CompanionIndex triple, jetLength i) = 11 := by
  let e : Fin 3 ≃ triple := Equiv.ofBijective index index_bijective
  let d (r : triple) := ∑ k : Fin r.val.width, r.val.depth k
  rw [Fintype.sum_sigma (jetLength (t := triple))]
  change (∑ r, d r) = 11
  rw [← Equiv.sum_comp e d, Fin.sum_univ_three]
  have h₀ : d (e 0) = 4 := by
    change (∑ k : Fin 2, (Label.ordinary 0).depth k) = 4
    exact (Fin.sum_univ_two (fun k : Fin 2 ↦ (Label.ordinary 0).depth k)).trans (by rfl)
  have h₁ : d (e 1) = 5 := by
    change (∑ k : Fin 2, (Label.ordinary 1).depth k) = 5
    exact (Fin.sum_univ_two (fun k : Fin 2 ↦ (Label.ordinary 1).depth k)).trans (by rfl)
  have h₂ : d (e 2) = 2 := by
    change (∑ k : Fin 1, (Label.alternating 0).depth k) = 2
    exact (Fintype.sum_unique (fun k : Fin 1 ↦ (Label.alternating 0).depth k)).trans (by decide)
  rw [h₀,h₁,h₂]

theorem card : Cardinal.mk (JetIndex triple) = 11 := by
  classical
  let : Fintype triple := (show triple.Finite by simp [triple]).fintype
  rw [Cardinal.mk_fintype,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_lengths]
  norm_num

/-- Passing from the auxiliary coordinates to the prescribed initial jets. -/
theorem of_independent (hi : AlgebraicIndependent K
    ![F3,laurentD F3,T3,laurentD T3,W3,f,t,j,v,h,jet (ordinaryCompanion 3 1) 0]) :
    IsTranscendenceBasis K (jetTuple triple) ∧ Algebra.trdeg K (jetField triple) = 11 := by
  classical
  let : Fintype triple := (show triple.Finite by simp [triple]).fintype
  have ha : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (jetTuple triple)))
      (jetField triple) := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [generates_of_subset (Set.Subset.refl triple)]
    constructor
    intro z
    exact isAlgebraic_algebraMap (A := jetField triple)
      (⟨z,IntermediateField.mem_top⟩ : (⊤ : IntermediateField K (jetField triple)))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K (jetTuple triple)
    (card.le.trans (trdeg_lower hi))
  exact ⟨hb,hb.cardinalMk_eq_trdeg.symm.trans card⟩

end
end BinomialPowerSums.QuarticJet.Triple
