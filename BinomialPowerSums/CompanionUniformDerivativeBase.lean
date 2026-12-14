import BinomialPowerSums.CompanionUniformFiniteExtension
import BinomialPowerSums.SeedJetBounds

/-! # Uniform companion independence over fixed complete derivative fields

The full fields of all companions of finitely many prescribed recurrence
families have finite field-generating sets, independently of their exact
transcendence degrees. After adjoining any such complete derivative field
to the field of all seed derivatives, uniformly chosen companion tuples
at sufficiently large exponents remain algebraically independent.
-/

namespace BinomialPowerSums.CompanionUniformFiniteExtension
open PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance seedBaseAlgebra : Algebra K (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower K (field seeds) L :=
  .of_algebraMap_eq (R:=K) (S:=field seeds) (A:=L) fun _ ↦ rfl

/-- Explicit finitely many jets for a finite collection of labels. -/
def initialJetSet (t : Set Label) : Set L :=
  Subtype.val '' Set.range (boundedJets t)

theorem initialJetSet_finite (t : Set Label) (ht : t.Finite) :
    (initialJetSet t).Finite := by
  let := ht.fintype
  exact (Set.finite_range (boundedJets t)).image Subtype.val

/-- This generation statement uses the actual differential equations,
with no independence or full Galois-group assumption. -/
theorem initialJetSet_generates (t : Set Label) :
    IntermediateField.adjoin K (initialJetSet t) = jetField t := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨f,j⟩,_,k,rfl⟩
    obtain ⟨m,hm,A,hA,b,he⟩ := jet_equation f.val j
    refine IntermediateField.adjoin.mono _ _ _ ?_ (jet_mem_of_equation _ A hA b he k)
    rintro _ ⟨i,rfl⟩
    let z : Σ g : t, Fin g.val.width × Fin g.val.order :=
      ⟨f,j,⟨i.val,i.isLt.trans_le hm⟩⟩
    exact ⟨boundedJets t z,⟨z,rfl⟩,rfl⟩

/-- The field of all seed derivatives together with the entire derivative
fields of all companions belonging to the selected labels. -/
def derivativeExtension (t : Set Label) : IntermediateField (field seeds) L :=
  IntermediateField.adjoin (field seeds) (jetField t : Set L)

theorem initialJetSet_generates_extension (t : Set Label) :
    IntermediateField.adjoin (field seeds) (initialJetSet t) = derivativeExtension t := by
  unfold derivativeExtension
  rw [← initialJetSet_generates t,IntermediateField.adjoin_adjoin_right]

/-- Every fixed finite collection of complete recurrence derivative
fields can be retained before taking a uniform ordinary companion tuple. -/
theorem ordinary_over_derivative_extension (t : Set Label) (ht : t.Finite) (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) →
        AlgebraicIndependent (derivativeExtension t)
          (fun i ↦ series (ordinaryCompanion (e i) (j i))) := by
  have h := ordinary_over_finite_field (initialJetSet t) (initialJetSet_finite t ht) n
  rw [initialJetSet_generates_extension t] at h
  exact h

/-- The signed tuple remains independent over the same entire derivative
extension, with a cutoff uniform over all admissible index assignments. -/
theorem alternating_over_derivative_extension (t : Set Label) (ht : t.Finite) (n : ℕ) :
    ∃ N : ℕ, ∀ e : Fin n → ℕ,
      Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ, (∀ i,0 < j i) → (∀ i,j i < e i/2) →
        AlgebraicIndependent (derivativeExtension t)
          (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
  have h := alternating_over_finite_field (initialJetSet t) (initialJetSet_finite t ht) n
  rw [initialJetSet_generates_extension t] at h
  exact h

end
end BinomialPowerSums.CompanionUniformFiniteExtension
