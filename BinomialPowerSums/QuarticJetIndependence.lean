import BinomialPowerSums.QuarticJetSteps

/-! # Five independent quartic coordinates -/

namespace BinomialPowerSums.QuarticJet

open CompanionJets
open scoped LaurentSeries RatFunc
noncomputable section

private theorem prepend {n : ℕ} {y : Fin n → L} {z : L} {s : Set L}
    (hy : AlgebraicIndependent K y) (hz : Transcendental (IntermediateField.adjoin K s) z)
    (hs : ∀ i, y i ∈ s) :
    AlgebraicIndependent K (Matrix.vecCons z y) := by
  let A := IntermediateField.adjoin K s
  have hj := hy.sumElim_of_tower (S := A)
    (by rintro _ ⟨i,rfl⟩; exact ⟨⟨_,IntermediateField.subset_adjoin _ _ (hs i)⟩,rfl⟩)
    (y := fun _ : Unit ↦ z) (algebraicIndependent_unique_type_iff.mpr hz)
  let e : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
  have hinj : Function.Injective e := by
    intro i k
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp [e]
  convert! hj.comp e hinj using 1
  funext i
  cases i using Fin.cases <;> rfl

theorem five_independent : AlgebraicIndependent K ![f,t,j,v,h] := by
  have h₁ : AlgebraicIndependent K ![t] :=
    algebraicIndependent_unique_type_iff.mpr t_transcendental
  have h₂ : AlgebraicIndependent K ![f,t] := prepend h₁ f_transcendental (by
    intro i; fin_cases i; simp)
  have h₃ : AlgebraicIndependent K ![j,f,t] := prepend h₂ j_transcendental (by
    intro i; fin_cases i <;> simp)
  have h₄ : AlgebraicIndependent K ![v,j,f,t] := prepend h₃ v_transcendental (by
    intro i; fin_cases i <;> simp)
  have h₅ : AlgebraicIndependent K ![h,v,j,f,t] := prepend h₄ last_transcendental (by
    intro i; fin_cases i <;> simp)
  let e : Fin 5 → Fin 5 := ![3,4,2,1,0]
  have hinj : Function.Injective e := by decide
  convert! h₅.comp e hinj using 1
  funext i
  fin_cases i <;> rfl

end
end BinomialPowerSums.QuarticJet
