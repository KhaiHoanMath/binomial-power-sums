import BinomialPowerSums.OrdinaryJetPeak

/-! # The first two jets at every positive ordinary index -/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open PowerSeries Filter Finset CompanionJets Companions AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000

abbrev baseRows (j : ℕ) := seeds ∪ earlier (.ordinary 0) j
private abbrev ι := (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp liftQ

variable {s j : ℕ} {G : ℚ⟦X⟧}

private lemma base_supported (j k : ℕ) (hk : 2*(j-1) ≤ k) :
    ∀ y ∈ baseRows j, Supported id k y := by
  intro y hy
  have h : Supported id (2*(j-1)) y :=
    hy.elim (seeds_supported (.ordinary 0) j y) (earlier_supported (.ordinary 0) j y)
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨f, ?_, rfl⟩
  intro d
  filter_upwards [hf d] with p hp pp hd n hn
  exact (hp pp hd n hn).trans (by unfold allowance; split <;> omega)

private lemma normal_independent (hg : F s * G = 1) (hi : ∀ n, ∃ a : ℤ, coeff n G = a)
    (hj : 0 < j) : AlgebraicIndependent (field (baseRows j))
      ![ι (normalEuler G s j), ι (U s j)] := by
  have hx : Transcendental (field (baseRows j)) (ι (normalEuler G s j)) :=
    (normal_jump hg hi hj).over_field tendsto_id (base_supported j _ le_rfl)
  have hy : Transcendental (Algebra.adjoin (field (baseRows j)) {ι (normalEuler G s j)})
      (ι (U s j)) := by
    apply over_adjoin
    apply (U_jump s hj).over_field tendsto_id
    rintro z (hz|hz)
    · exact base_supported j _ (by omega) z hz
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨_,normal_supported hg hi hj,rfl⟩
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image 1]
  constructor
  · let : Subsingleton {i : Fin 2 // i ≠ 1} :=
      ⟨by rintro ⟨i,hi⟩ ⟨k,hk⟩; apply Subtype.ext; dsimp; omega⟩
    exact (algebraicIndependent_singleton_iff (⟨0,by decide⟩ : {i : Fin 2 // i ≠ 1})).mpr hx
  · rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext i; fin_cases i <;> simp, Set.image_singleton]
    exact hy

private lemma seed_jet_mem (hs : 2 ≤ s) (d : ℕ) :
    ι ((derivative ℚ)^[d] (F s)) ∈ field (baseRows j) := by
  obtain ⟨k,rfl⟩ : ∃ k, s = k+2 := ⟨s-2,by omega⟩
  apply IntermediateField.subset_adjoin
  left
  refine ⟨.ordinary k, ⟨0,by simp [Label.width]⟩, rfl, d, ?_⟩
  rw [F,show (fun n ↦ (ordinary (k+2+1) n : ℚ)) = ordinaryCompanion (k+3) 0 by
    funext n; exact (ordinaryCompanion_zero (k+3) n).symm]
  exact (lift_derivatives _ _).symm

private lemma seed_inv_mem (hs : 2 ≤ s) (hg : F s * G = 1) :
    ι G ∈ field (baseRows j) ∧ ι (derivative ℚ G) ∈ field (baseRows j) := by
  have hm : ι G ∈ field (baseRows j) := by
    have he := congrArg ι hg
    rw [map_mul,map_one] at he
    rw [← inv_eq_of_mul_eq_one_right he]
    exact inv_mem (seed_jet_mem hs 0)
  have hd : derivative ℚ G = -(G * (G * derivative ℚ (F s))) := by
    have h := congrArg (derivative ℚ) hg
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at h
    have h' := congrArg (G * ·) h
    simp only [mul_add,← mul_assoc, mul_comm G (F s),hg,one_mul,mul_zero] at h'
    rw [mul_assoc] at h'
    exact eq_neg_of_add_eq_zero_left h'
  refine ⟨hm,?_⟩
  rw [hd,map_neg,map_mul,map_mul]
  exact neg_mem (mul_mem hm (mul_mem hm (seed_jet_mem hs 1)))

private lemma X_mem : ι X ∈ field (baseRows j) := by
  let z : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
  have e : algebraMap (RatFunc ℂ) (LaurentSeries ℂ) z = ι X := by
    change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
    rw [← RatFunc.coe_coe, Polynomial.coe_X]
    simp [ι,liftQ]
  rw [← e]
  exact (field (baseRows j)).algebraMap_mem _

/-- In the ordinary family the companion and its first derivative are
independent over all seed derivatives and all earlier ordinary jets.
The exponent and the positive index are arbitrary. -/
theorem ordinary_jet_pair (hs : 2 ≤ s) (hj : 0 < j) :
    AlgebraicIndependent (field (baseRows j))
      (fun k : Fin 2 => jet (ordinaryCompanion (s+1) j) k.val) := by
  obtain ⟨G,hg,hi⟩ := integral_inverse s
  let y (k : Fin 2) := jet (ordinaryCompanion (s+1) j) k.val
  let A := Algebra.adjoin (field (baseRows j)) (Set.range y)
  have hm {x : LaurentSeries ℂ} (hx : x ∈ field (baseRows j)) : x ∈ A :=
    A.algebraMap_mem (⟨x,hx⟩ : field (baseRows j))
  have hu : ι (U s j) ∈ A := Algebra.subset_adjoin (Set.mem_range.mpr
    ⟨(0 : Fin 2),(lift_derivatives _ 0).symm⟩)
  have hd : ι (derivative ℚ (U s j)) ∈ A := Algebra.subset_adjoin (Set.mem_range.mpr
    ⟨(1 : Fin 2),(lift_derivatives _ 1).symm⟩)
  apply independent_of_mem_adjoin (normal_independent hg hi hj)
  intro i
  fin_cases i
  · change ι (normalEuler G s j) ∈ A
    simp only [normalEuler,euler,Derivation.leibniz,smul_eq_mul,map_mul,map_add]
    obtain ⟨h₁,h₂⟩ := seed_inv_mem (j:=j) hs hg
    exact mul_mem (hm X_mem) (add_mem (mul_mem (hm h₁) hd) (mul_mem hu (hm h₂)))
  · exact hu

end
end BinomialPowerSums.PrimeJet.SharedPrime
