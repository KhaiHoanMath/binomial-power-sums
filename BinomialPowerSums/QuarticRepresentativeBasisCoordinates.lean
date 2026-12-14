import BinomialPowerSums.QuarticRepresentativeSpanClassification

/-!
# Rational derivative coordinates from any quartic solution basis

Choose a nonseed member of a rational basis of the quartic recurrence
space. Its first three derivatives, together with the first two derivatives
of the other basis member, are rational coordinates for the complete field.
The representatives may have arbitrary independent finite prefixes.
-/

namespace BinomialPowerSums.QuarticRepresentativeDerivativeFields

open CompanionJets Companions Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)

local instance basisFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance basisSolutionFinite : FiniteDimensional ℚ V :=
  FiniteDimensional.of_finrank_pos (by rw [solutions_finrank]; decide)
local instance basisFractionAlgebra :
    Algebra K (FractionRing (MvPolynomial (Fin 3 ⊕ Fin 2) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin 3 ⊕ Fin 2) K)

theorem independent_pair_span (u v : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ V) (hv : (v : SequenceGerm) ∈ V)
    (hi : LinearIndependent ℚ (fun i : Fin 2 => (![u,v] i : SequenceGerm))) :
    germSpan ![u,v] = V := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply family_span_le
    intro i
    fin_cases i
    · exact hu
    · exact hv
  · rw [germSpan,finrank_span_eq_card hi,solutions_finrank]
    rfl

def pairTuple (u v : ℕ → ℚ) : Fin 3 ⊕ Fin 2 → L :=
  Sum.elim (fun i => jet u i.val) (fun i => jet v i.val)

/-- Three jets of a chosen nonseed basis member and two of the other
member rationally generate the complete quartic derivative field. -/
theorem pairTuple_generates (u v : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ V) (hv : (v : SequenceGerm) ∈ V)
    (hi : LinearIndependent ℚ (fun i : Fin 2 => (![u,v] i : SequenceGerm)))
    (hs : (u : SequenceGerm) ∉ seedLine) :
    IntermediateField.adjoin K (range (pairTuple u v)) = jetField QuarticJet.labels := by
  let E := IntermediateField.adjoin K (range (pairTuple u v))
  have hseed (i : Fin 2) : jet seed i.val ∈ E := by
    apply jet_mem_of_germ_mem_span (v := ![u,v]) (by
      change (seed : SequenceGerm) ∈ germSpan ![u,v]
      rw [independent_pair_span u v hu hv hi]
      exact seed_mem_solutions) i.val E.toSubalgebra
    intro j k hk
    fin_cases j
    · exact IntermediateField.subset_adjoin K _
        ⟨Sum.inl ⟨k,by omega⟩,rfl⟩
    · exact IntermediateField.subset_adjoin K _
        ⟨Sum.inr ⟨k,hk.trans_lt i.isLt⟩,rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i|i,rfl⟩
    · exact jet_mem_full u hu i.val
    · exact jet_mem_full v hv i.val
  · rw [← adaptedTuple_generates u hu hs]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i|i,rfl⟩
    · exact hseed i
    · exact IntermediateField.subset_adjoin K _ ⟨Sum.inl i,rfl⟩

theorem pairTuple_independent (u v : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ V) (hv : (v : SequenceGerm) ∈ V)
    (hi : LinearIndependent ℚ (fun i : Fin 2 => (![u,v] i : SequenceGerm)))
    (hs : (u : SequenceGerm) ∉ seedLine) : AlgebraicIndependent K (pairTuple u v) := by
  apply independent_of_field_trdeg
  rw [pairTuple_generates u v hu hv hi hs,QuarticJet.trdeg]
  norm_num

/-- The five specified jets give an algebra isomorphism from a rational
function field onto the complete actual quartic derivative field. -/
def pairRationalEquiv (u v : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ V) (hv : (v : SequenceGerm) ∈ V)
    (hi : LinearIndependent ℚ (fun i : Fin 2 => (![u,v] i : SequenceGerm)))
    (hs : (u : SequenceGerm) ∉ seedLine) :
    FractionRing (MvPolynomial (Fin 3 ⊕ Fin 2) K) ≃ₐ[K] jetField QuarticJet.labels :=
  (pairTuple_independent u v hu hv hi hs).aevalEquivField.trans
    (IntermediateField.equivOfEq (pairTuple_generates u v hu hv hi hs))

end
end BinomialPowerSums.QuarticRepresentativeDerivativeFields
