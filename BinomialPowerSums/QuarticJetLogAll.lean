import BinomialPowerSums.QuarticJetLogTriple
import BinomialPowerSums.SeedLogAll

/-! # Three seed derivatives alongside every seed in both families

First attach the ordinary cubic derivative by Cartier extraction.
Partial differentiation in the two Riccati coordinates separates
the ordinary quartic logarithmic derivative. The Dixon singularity
separates a third logarithmic derivative. A second application of
Cartier extraction gives the simultaneous result with all seed values.
-/

namespace BinomialPowerSums.QuarticJet.LogPair

open PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem slope_eq (i : Label) : slope i = laurentD (value i) := by
  rw [slope,← laurentD_jet _ 0]
  rfl

theorem first_three : AlgebraicIndependent K ![y,laurentD y,f] := by
  let e : Fin 3 → Unit ⊕ Label := ![.inr (.ordinary 0),.inl (),.inr (.ordinary 1)]
  have he : Function.Injective e := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [e]
  have ha := LucasRelations.seeds_with_one_derivative (.ordinary 0)
  convert! ha.comp e he using 1
  funext i
  fin_cases i
  · exact eq_y.symm
  · change laurentD y = slope (.ordinary 0)
    rw [slope_eq]
    exact congrArg laurentD eq_y.symm
  · rfl

theorem ordinary_logs : AlgebraicIndependent K ![cubicLog,quarticLog] :=
  from_three first_three

theorem three_logs : AlgebraicIndependent K (fun i ↦ logder (choices i)) :=
  three_logs_of ordinary_logs

def selectedSeeds := Sum.elim (fun i ↦ slope (choices i)) value

/-- All ordinary and alternating seeds with the first derivatives
of the ordinary cubic, ordinary quartic and alternating cubic. -/
theorem seeds_and_three : AlgebraicIndependent K selectedSeeds :=
  (LucasRelations.seeds_with_derivatives_iff choices).mpr three_logs

theorem with_rows {ι : Type} {z : ι → L} (hz : AlgebraicIndependent (field seeds) z) :
    AlgebraicIndependent K (Sum.elim z selectedSeeds) := by
  apply seeds_and_three.sumElim_of_tower (S := field seeds) _ hz
  rintro _ ⟨i,rfl⟩
  rcases i with i|i
  · exact ⟨⟨_,IntermediateField.subset_adjoin _ _
      ⟨choices i,(choices i).seedIndex,rfl,1,rfl⟩⟩,rfl⟩
  · exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨i,i.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

/-- Both prescribed jets of the second cubic row can also be included. -/
theorem with_cubic_companion :
    AlgebraicIndependent K
      (Sum.elim (fun i : Fin 2 ↦ jet (ordinaryCompanion 3 1) i.val) selectedSeeds) :=
  with_rows cubic_companion_jets

end
end BinomialPowerSums.QuarticJet.LogPair
