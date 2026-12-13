import BinomialPowerSums.PrimeJetIndependence

/-! # Reducing changes of basis to independence of the seeds

For an ordinary and an alternating label the only remaining hypothesis
is algebraic independence of their two seeds. For a single label the
hypothesis reduces to transcendence of one seed. The change of basis
can be made in the space of rational sequence germs.
-/

namespace BinomialPowerSums.PrimeJet

open CompanionJets Set
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Independent series from the seed field can be included together with
any distinct positive stages. -/
theorem seeds_and_rows {ι κ : Type*} {x : κ → LaurentSeries ℂ}
    (hx : AlgebraicIndependent (RatFunc ℂ) x) (hm : ∀ i, x i ∈ field seeds)
    (F : ι → Label) (J : ∀ i, Fin (F i).width)
    (U : ι → ℕ → ℚ) (hU : ∀ i, Row (F i) (J i) (U i)) (hpos : ∀ i, 0 < (J i).val)
    (hdist : Function.Injective (fun i ↦ stage (F i) (J i).val)) :
    AlgebraicIndependent (RatFunc ℂ) (Sum.elim (fun i ↦ series (U i)) x) := by
  apply hx.sumElim_of_tower (S := field seeds) _ (rows_independent F J U hU hpos hdist)
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨_,hm i⟩,rfl⟩

/-- All companion series of one label, given only the seed. -/
theorem of_seed (f : Label)
    (h : Transcendental (RatFunc ℂ) (series (f.companion f.seedIndex))) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ series (f.companion i)) := by
  let I := {i : Fin f.width // 0 < i.val}
  let x (_ : Unit) := series (f.companion f.seedIndex)
  have hx : AlgebraicIndependent (RatFunc ℂ) x := algebraicIndependent_unique_type_iff.mpr h
  have hm (i : Unit) : x i ∈ field seeds :=
    IntermediateField.subset_adjoin _ _ ⟨f, f.seedIndex, rfl, 0, rfl⟩
  let F (_ : I) := f
  let J (i : I) : Fin (F i).width := i.val
  let y (i : I) := series (f.companion i.val)
  have hd : Function.Injective (fun i ↦ stage (F i) (J i).val) := by
    intro i k he
    exact Subtype.ext (Fin.ext (congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) he))
  have hxy : AlgebraicIndependent (RatFunc ℂ) (Sum.elim y x) :=
    seeds_and_rows hx hm F J _ (fun i ↦ companion_row f i.val) (fun i ↦ i.property) hd
  let e (i : Fin f.width) : I ⊕ Unit :=
    if hi : 0 < i.val then Sum.inl ⟨i,hi⟩ else Sum.inr ()
  let d : I ⊕ Unit → Fin f.width := Sum.elim Subtype.val (fun _ ↦ f.seedIndex)
  have he (i : Fin f.width) : d (e i) = i := by
    unfold e
    split
    · rfl
    · rename_i h0
      exact Fin.ext (show 0 = i.val by omega)
  have hfun : (fun i ↦ series (f.companion i)) = (Sum.elim y x) ∘ e := by
    funext i
    conv_lhs => rw [← he i]
    change series (f.companion (d (e i))) = Sum.elim y x (e i)
    cases e i <;> rfl
  rw [hfun]
  exact hxy.comp e (Function.LeftInverse.injective (g := d) he)

/-- Arbitrary representatives of every rational solution basis of a label. -/
theorem bases_of_seed (f : Label)
    (h : Transcendental (RatFunc ℂ) (series (f.companion f.seedIndex)))
    (B : Module.Basis (Fin f.width) ℚ f.solutions)
    (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ series (U i)) := by
  apply independent_of_mem_adjoin (of_seed f h)
  intro j
  refine series_mem_of_germ_mem_span (v := U) ?_ _ (fun i ↦ Algebra.subset_adjoin (mem_range_self i))
  let x : f.solutions := ⟨_, f.companion_mem j⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨B.repr x, ?_⟩
  have he := congrArg f.solutions.subtype (B.sum_repr x)
  rw [map_sum] at he
  simpa only [hU, map_smul, Submodule.subtype_apply] using he

end
end BinomialPowerSums.PrimeJet
