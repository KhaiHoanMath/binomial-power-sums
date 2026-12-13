import BinomialPowerSums.CoincidentOddDigitLaw
import BinomialPowerSums.CoincidentDigitIndependence

/-!
# Arbitrarily many independent odd-digit series

Gaussian elimination puts the first nonzero rational coefficients at
distinct indices. Their prime jumps then occur at separated middle
digits. The ground field contains every derivative of every ordinary
and alternating seed.
-/

namespace BinomialPowerSums.Coincident.OddDigitLaw

open PowerSeries Filter PrimeJet SharedPrime CompanionJets HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem eliminate_independent {n : ℕ} (f : Fin (n+1) → ℚ⟦X⟧)
    (hf : LinearIndependent ℚ f) (c : Fin n → ℚ) :
    LinearIndependent ℚ (fun i => f i.succ-c i • f 0) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro q hq i
  let d : Fin (n+1) → ℚ := Fin.cons (-(∑ j, q j*c j)) q
  have hd : ∑ j, d j • f j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d,Fin.cons_zero,Fin.cons_succ,neg_smul]
    have he : ∑ j, q j • (f j.succ-c j • f 0) =
        (∑ j, q j • f j.succ)-(∑ j, q j*c j) • f 0 := by
      simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,Finset.sum_smul]
    rw [he] at hq
    linear_combination hq
  simpa only [d,Fin.cons_succ] using hf d hd i.succ

private theorem lift_smul_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    (q : ℚ) (f : ℚ⟦X⟧) (hf : rationalLift f ∈ A) :
    rationalLift (q • f) ∈ A := by
  rw [PowerSeries.smul_eq_C_mul,map_mul,rationalLift_C]
  have hq := A.algebraMap_mem (q : field seeds)
  rw [map_ratCast] at hq
  exact A.mul_mem hq hf

private theorem finite_independent (n : ℕ) :
    ∀ f : Fin n → ℚ⟦X⟧, (∀ i, EventualLaw (f i)) →
      LinearIndependent ℚ f →
      AlgebraicIndependent (field seeds) (fun i => rationalLift (f i)) := by
  classical
  induction n with
  | zero =>
    intro f _ _
    exact algebraicIndependent_empty_type_iff.mpr
      (algebraMap (field seeds) (LaurentSeries ℂ)).injective
  | succ n ih =>
    intro f hf hlin
    have hex : ∃ a, ∃ i, coeff a (f i) ≠ 0 := by
      by_contra! hz
      apply hlin.ne_zero (0 : Fin (n+1))
      ext a
      simpa using hz a 0
    let a := Nat.find hex
    obtain ⟨i,hi⟩ := Nat.find_spec hex
    have hbefore (k : Fin (n+1)) (j : ℕ) (hj : j < a) : coeff j (f k) = 0 := by
      by_contra h
      exact Nat.find_min hex hj ⟨k,h⟩
    let e := Equiv.swap (0 : Fin (n+1)) i
    let v : Fin (n+1) → ℚ⟦X⟧ := f ∘ e
    have hv (k) : EventualLaw (v k) := hf (e k)
    have hvlin : LinearIndependent ℚ v := hlin.comp e e.injective
    have hvbefore (k) (j : ℕ) (hj : j < a) : coeff j (v k) = 0 := hbefore _ j hj
    have hvlead : coeff a (v 0) ≠ 0 := by
      simpa only [v,e,Function.comp_apply,Equiv.swap_apply_left] using hi
    let c : Fin n → ℚ := fun k => coeff a (v k.succ)/coeff a (v 0)
    let g : Fin n → ℚ⟦X⟧ := fun k => v k.succ-c k • v 0
    have hg (k) : EventualLaw (g k) := (hv k.succ).sub ((hv 0).smul (c k))
    have hglin : LinearIndependent ℚ g := eliminate_independent v hvlin c
    have hgbefore (k) : ∀ j < a+1, coeff j (g k) = 0 := by
      intro j hj
      simp only [g,map_sub,coeff_smul,smul_eq_mul]
      rcases (show j ≤ a by omega).lt_or_eq with hlt | heq
      · rw [hvbefore _ _ hlt,hvbefore _ _ hlt,mul_zero,sub_self]
      · subst j
        dsimp [c]
        rw [div_mul_cancel₀ _ hvlead,sub_self]
    have hgAI := ih g hg hglin
    have htr : Transcendental
        (Algebra.adjoin (field seeds) (Set.range fun k => rationalLift (g k)))
        (rationalLift (v 0)) := by
      apply over_adjoin
      apply ((hv 0).jump a (hvbefore 0) hvlead).over_field
      · exact index_tendsto a
      · rintro y (hy | ⟨k,rfl⟩)
        · exact seeds_uniform _ _ _ hy
        · exact (hg k).supported_before (a+1) a (by omega) (hgbefore k)
    have hopt := (hgAI.option_iff_transcendental (rationalLift (v 0))).mpr htr
    have hcons : AlgebraicIndependent (field seeds)
        (fun k : Fin (n+1) => rationalLift ((Fin.cons (v 0) g : Fin (n+1) → ℚ⟦X⟧) k)) := by
      convert hopt.comp (finSuccEquiv n) (finSuccEquiv n).injective using 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> rfl
    have hvAI : AlgebraicIndependent (field seeds) (fun k => rationalLift (v k)) := by
      apply independent_of_mem_adjoin hcons
      let A := Algebra.adjoin (field seeds) (Set.range fun k => rationalLift (v k))
      have hm (k) : rationalLift (v k) ∈ A := Algebra.subset_adjoin (Set.mem_range_self k)
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hm 0
      · change rationalLift (g j) ∈ A
        change rationalLift (v j.succ-c j • v 0) ∈ A
        rw [map_sub]
        exact A.sub_mem (hm j.succ) (lift_smul_mem A (c j) (v 0) (hm 0))
    exact (algebraicIndependent_equiv e).mp hvAI

/-- Rational linear independence of odd-digit series implies algebraic
independence over the entire differential field of all seeds, for an
arbitrary index type. -/
theorem independent_of_linearIndependent {ι : Type*} (f : ι → ℚ⟦X⟧)
    (hf : ∀ i, EventualLaw (f i)) (hlin : LinearIndependent ℚ f) :
    AlgebraicIndependent (field seeds)
      (fun i => (liftQ (f i) : LaurentSeries ℂ)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  let e := Fintype.equivFin t
  have hl := (hlin.comp (fun i : t => i.val) Subtype.val_injective).comp e.symm e.symm.injective
  have h := finite_independent (Fintype.card t)
    (fun i => f (e.symm i).val) (fun i => hf _) hl
  exact (algebraicIndependent_equiv e.symm).mp h

theorem basis_independent {ι : Type*} (b : Module.Basis ι ℚ space) :
    AlgebraicIndependent (field seeds)
      (fun i => (liftQ (b i).val : LaurentSeries ℂ)) := by
  apply independent_of_linearIndependent
  · exact fun i => (b i).property
  · exact b.linearIndependent.map' space.subtype
      (LinearMap.ker_eq_bot.mpr space.subtype_injective)

end
end BinomialPowerSums.Coincident.OddDigitLaw
