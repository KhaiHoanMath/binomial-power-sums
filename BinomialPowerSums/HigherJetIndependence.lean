import BinomialPowerSums.HigherJetFields

/-! # An arbitrary derivative from every seed

Choose one derivative order independently for each label in either
family. The resulting derivatives are algebraically independent,
simultaneously for every exponent at least three. In fact they remain
independent over the complete projective seed-jet field. Positivity of
the coefficients ensures that none of the selected derivatives vanishes.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

private theorem seed_coefficient_ne_zero (f : Label) (k : ℕ) :
    ((f.companion f.seedIndex k : ℚ) : ℂ) ≠ 0 := by
  have hp : (0 : ℚ) < f.companion f.seedIndex k := by
    cases f with
    | ordinary s =>
      change (0 : ℚ) < ordinaryCompanion (s+3) 0 k
      rw [ordinaryCompanion_zero]
      exact_mod_cast ordinary_pos (s+3) k
    | alternating s =>
      change (0 : ℚ) < alternatingCompanion (s+3) 0 k
      rw [alternatingCompanion_zero]
      exact_mod_cast TorusSymbol.alternating_pos (by omega : 2 ≤ s+3) k
  exact_mod_cast hp.ne'

/-- Every derivative of every seed is nonzero. Its constant coefficient
is the factorial times a strictly positive seed coefficient. -/
theorem seed_jet_ne_zero (f : Label) (k : ℕ) : jet (f.companion f.seedIndex) k ≠ 0 := by
  change emb ((PowerSeries.derivative ℂ)^[k]
    (PowerSeries.mk fun n ↦ ((f.companion f.seedIndex n : ℚ) : ℂ))) ≠ 0
  apply (map_ne_zero_iff _ emb_injective).mpr
  intro h
  have hc := congrArg PowerSeries.constantCoeff h
  rw [PowerSeries.constantCoeff_iterate_derivative,PowerSeries.coeff_mk,map_zero] at hc
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (seed_coefficient_ne_zero f k) hc

/-- Any one higher derivative per distinct seed label is independent
over the field of all projective jets. No bound on the derivative
orders or on the number of labels is imposed. -/
theorem selected_seed_jets_over_all_projective {ι : Type} (s : ι → Label)
    (hs : Function.Injective s) (k : ι → ℕ) :
    AlgebraicIndependent allProjectiveSeedJets
      (fun a ↦ jet ((s a).companion (s a).seedIndex) (k a)) := by
  apply algebraicIndependent_of_finite_type
  intro S hS
  let := hS.fintype
  have hv := all_seeds_over_all_projective_jets.comp
    (fun a : S ↦ s a.val) (hs.comp Subtype.val_injective)
  apply independent_of_mem_adjoin hv
  intro a
  let A := Algebra.adjoin allProjectiveSeedJets
    (Set.range fun a : S ↦ jet ((s a.val).companion (s a.val).seedIndex) (k a.val))
  have hq : projectiveSeedJet (s a.val) (k a.val) ∈ allProjectiveSeedJets :=
    IntermediateField.subset_adjoin K _ (Set.mem_range_self (s a.val,k a.val))
  have hc := A.algebraMap_mem
    (⟨(projectiveSeedJet (s a.val) (k a.val))⁻¹,allProjectiveSeedJets.inv_mem hq⟩ : allProjectiveSeedJets)
  have hj : jet ((s a.val).companion (s a.val).seedIndex) (k a.val) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self a)
  have hh := A.mul_mem hc hj
  change (projectiveSeedJet (s a.val) (k a.val))⁻¹ *
    jet ((s a.val).companion (s a.val).seedIndex) (k a.val) ∈ A at hh
  rwa [projectiveSeedJet,inv_div,div_mul_cancel₀ _ (seed_jet_ne_zero _ _)] at hh

/-- Joint algebraic independence of an arbitrary selected derivative
from each distinct ordinary or alternating seed. -/
theorem selected_seed_jets_independent {ι : Type} (s : ι → Label)
    (hs : Function.Injective s) (k : ι → ℕ) :
    AlgebraicIndependent K (fun a ↦ jet ((s a).companion (s a).seedIndex) (k a)) :=
  (selected_seed_jets_over_all_projective s hs k).restrictScalars
    (algebraMap K allProjectiveSeedJets).injective

/-- All labels may be selected at once, with independently chosen
higher derivative orders. -/
theorem all_selected_seed_jets_independent (k : Label → ℕ) :
    AlgebraicIndependent K (fun f ↦ jet (f.companion f.seedIndex) (k f)) :=
  selected_seed_jets_independent id Function.injective_id k

/-- Even after all derivatives of one collection of seeds have been
adjoined, an arbitrary selected derivative from every disjoint seed
label remains algebraically independent. Both sets may be infinite. -/
theorem selected_seed_jets_over_disjoint_derivatives (t u : Set Label)
    (htu : Disjoint t u) (k : Label → ℕ) :
    AlgebraicIndependent (seedDifferentialField t)
      (fun f : u ↦ jet (f.val.companion f.val.seedIndex) (k f.val)) := by
  let v (f : Label) := jet (f.companion f.seedIndex) (k f)
  let E := IntermediateField.adjoin allProjectiveSeedJets (v '' t)
  have hv : AlgebraicIndependent allProjectiveSeedJets v :=
    selected_seed_jets_over_all_projective id Function.injective_id k
  have hi : AlgebraicIndependent E (fun f : u ↦ v f.val) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (hv.adjoin_of_disjoint htu)
  have hq (f : Label) (n : ℕ) : projectiveSeedJet f n ∈ E :=
    E.algebraMap_mem (⟨projectiveSeedJet f n,
      IntermediateField.subset_adjoin K _ (Set.mem_range_self (f,n))⟩ : allProjectiveSeedJets)
  have hseed (f : t) : series (f.val.companion f.val.seedIndex) ∈ E := by
    have hx : v f.val ∈ E :=
      IntermediateField.subset_adjoin _ _ ⟨f.val,f.property,rfl⟩
    have hh := E.mul_mem (E.inv_mem (hq f.val (k f.val))) hx
    change (projectiveSeedJet f.val (k f.val))⁻¹ *
      jet (f.val.companion f.val.seedIndex) (k f.val) ∈ E at hh
    rwa [projectiveSeedJet,inv_div,div_mul_cancel₀ _ (seed_jet_ne_zero _ _)] at hh
  have hle : seedDifferentialField t ≤ E.restrictScalars K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨f,n⟩,rfl⟩
    have hh := E.mul_mem (hq f.val n) (hseed f)
    change projectiveSeedJet f.val n * series (f.val.companion f.val.seedIndex) ∈ E at hh
    change jet (f.val.companion f.val.seedIndex) n ∈ E
    simpa only [projectiveSeedJet,div_mul_cancel₀ _ (seed_series_ne_zero f.val)] using hh
  let φ : seedDifferentialField t →+* E :=
    (algebraMap (seedDifferentialField t) L).codRestrict E (fun x ↦ hle x.property)
  let : Algebra (seedDifferentialField t) E := φ.toAlgebra
  have : IsScalarTower (seedDifferentialField t) E L := ⟨fun x y z ↦ by
    change (x.val * y.val) * z = x.val * (y.val * z)
    exact mul_assoc _ _ _⟩
  exact hi.restrictScalars (algebraMap (seedDifferentialField t) E).injective

/-- Every seed outside a chosen collection stays transcendental, jointly
with all other unchosen seeds, over the whole differential field of the
chosen seeds. -/
theorem unselected_seeds_over_seed_differentialField (t : Set Label) :
    AlgebraicIndependent (seedDifferentialField t) (selectedSeedValues tᶜ) :=
  selected_seed_jets_over_disjoint_derivatives t tᶜ disjoint_compl_right (fun _ ↦ 0)

end
end BinomialPowerSums.LucasRelations
