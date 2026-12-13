import BinomialPowerSums.CoincidentOddDigitIndependence

/-!
# Elimination using separated arithmetic coordinates

A separating sequence of rational linear coordinates and its certified
prime jumps suffices for algebraic independence. The realization need
only be linear: its injectivity is a consequence of the jump hypotheses.
The base is the field of all seed derivatives in both families.
-/

namespace BinomialPowerSums.Coincident.CoordinateCriterion

open PowerSeries Filter PrimeJet SharedPrime CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem eliminate_independent {n : ℕ} (f : Fin (n+1) → V)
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
    rw [sub_eq_zero.mp hq]
    exact neg_add_cancel _
  simpa only [d,Fin.cons_succ] using hf d hd i.succ

private theorem value_smul_mem (value : V →ₗ[ℚ] LaurentSeries ℂ)
    (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    (q : ℚ) (v : V) (hv : value v ∈ A) : value (q • v) ∈ A := by
  rw [map_smul]
  exact (A.toSubmodule.restrictScalars ℚ).smul_mem q hv

private theorem finite_independent
    (value : V →ₗ[ℚ] LaurentSeries ℂ) (coord : ℕ → V →ₗ[ℚ] ℚ)
    (hsep : ∀ v, (∀ a, coord a v = 0) → v = 0)
    (M : ℕ → ℕ → ℕ) (hM : ∀ a, Tendsto (M a) atTop atTop)
    (hj : ∀ v a, (∀ b < a, coord b v = 0) → coord a v ≠ 0 →
      ∃ f : ℚ⟦X⟧, Jump (M a) 0 f ∧ (liftQ f : LaurentSeries ℂ) = value v)
    (hs : ∀ v a, (∀ b < a+1, coord b v = 0) → Supported (M a) 0 (value v))
    (n : ℕ) : ∀ f : Fin n → V, LinearIndependent ℚ f →
      AlgebraicIndependent (field seeds) (fun i => value (f i)) := by
  classical
  induction n with
  | zero =>
    intro f _
    exact algebraicIndependent_empty_type_iff.mpr
      (algebraMap (field seeds) (LaurentSeries ℂ)).injective
  | succ n ih =>
    intro f hlin
    have hex : ∃ a, ∃ i, coord a (f i) ≠ 0 := by
      by_contra! hz
      exact hlin.ne_zero (0 : Fin (n+1)) (hsep (f 0) (fun a => hz a 0))
    let a := Nat.find hex
    obtain ⟨i,hi⟩ := Nat.find_spec hex
    have hbefore (k : Fin (n+1)) (j : ℕ) (hj : j < a) : coord j (f k) = 0 := by
      by_contra h
      exact Nat.find_min hex hj ⟨k,h⟩
    let e := Equiv.swap (0 : Fin (n+1)) i
    let v : Fin (n+1) → V := f ∘ e
    have hvlin : LinearIndependent ℚ v := hlin.comp e e.injective
    have hvbefore (k) (j : ℕ) (hj : j < a) : coord j (v k) = 0 := hbefore _ j hj
    have hvlead : coord a (v 0) ≠ 0 := by
      simpa only [v,e,Function.comp_apply,Equiv.swap_apply_left] using hi
    let c : Fin n → ℚ := fun k => coord a (v k.succ)/coord a (v 0)
    let g : Fin n → V := fun k => v k.succ-c k • v 0
    have hglin : LinearIndependent ℚ g := eliminate_independent v hvlin c
    have hgbefore (k) : ∀ j < a+1, coord j (g k) = 0 := by
      intro j hj
      simp only [g,map_sub,map_smul,smul_eq_mul]
      rcases (show j ≤ a by omega).lt_or_eq with hlt | heq
      · rw [hvbefore _ _ hlt,hvbefore _ _ hlt,mul_zero,sub_self]
      · subst j
        dsimp [c]
        rw [div_mul_cancel₀ _ hvlead,sub_self]
    have hgAI := ih g hglin
    have htr : Transcendental
        (Algebra.adjoin (field seeds) (Set.range fun k => value (g k)))
        (value (v 0)) := by
      apply over_adjoin
      obtain ⟨r,hr,he⟩ := hj (v 0) a (hvbefore 0) hvlead
      rw [← he]
      apply hr.over_field (hM a)
      rintro y (hy | ⟨k,rfl⟩)
      · exact seeds_uniform _ _ _ hy
      · exact hs (g k) a (hgbefore k)
    have hopt := (hgAI.option_iff_transcendental (value (v 0))).mpr htr
    have hcons : AlgebraicIndependent (field seeds)
        (fun k : Fin (n+1) => value ((Fin.cons (v 0) g : Fin (n+1) → V) k)) := by
      convert hopt.comp (finSuccEquiv n) (finSuccEquiv n).injective using 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> rfl
    have hvAI : AlgebraicIndependent (field seeds) (fun k => value (v k)) := by
      apply independent_of_mem_adjoin hcons
      let A := Algebra.adjoin (field seeds) (Set.range fun k => value (v k))
      have hm (k) : value (v k) ∈ A := Algebra.subset_adjoin (Set.mem_range_self k)
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hm 0
      · change value (v j.succ-c j • v 0) ∈ A
        rw [map_sub]
        exact A.sub_mem (hm j.succ) (value_smul_mem value A (c j) (v 0) (hm 0))
    exact (algebraicIndependent_equiv e).mp hvAI

/-- A fully explicit arithmetic-coordinate criterion, for arbitrary
families and the complete field of seed derivatives. -/
theorem independent_of_linearIndependent
    (value : V →ₗ[ℚ] LaurentSeries ℂ) (coord : ℕ → V →ₗ[ℚ] ℚ)
    (hsep : ∀ v, (∀ a, coord a v = 0) → v = 0)
    (M : ℕ → ℕ → ℕ) (hM : ∀ a, Tendsto (M a) atTop atTop)
    (hj : ∀ v a, (∀ b < a, coord b v = 0) → coord a v ≠ 0 →
      ∃ f : ℚ⟦X⟧, Jump (M a) 0 f ∧ (liftQ f : LaurentSeries ℂ) = value v)
    (hs : ∀ v a, (∀ b < a+1, coord b v = 0) → Supported (M a) 0 (value v))
    {ι : Type*} (f : ι → V) (hlin : LinearIndependent ℚ f) :
    AlgebraicIndependent (field seeds) (fun i => value (f i)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  let e := Fintype.equivFin t
  have hl := (hlin.comp (fun i : t => i.val) Subtype.val_injective).comp e.symm e.symm.injective
  have h := finite_independent value coord hsep M hM hj hs (Fintype.card t)
    (fun i => f (e.symm i).val) hl
  exact (algebraicIndependent_equiv e.symm).mp h

end
end BinomialPowerSums.Coincident.CoordinateCriterion
