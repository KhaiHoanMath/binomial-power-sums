import BinomialPowerSums.QuarticAtFifthConifoldModule

/-!
# Ordinary-point fundamental matrices in the fifth conifold field

Every regular matrix system admits a log-free complete local system.
This construction allows arbitrary rank, in particular affine extensions
formed by adjoining particular companion solutions.
-/

namespace BinomialPowerSums.FifthConifoldOrdinaryPoint

open FifthLocal DifferentialMatrix
open scoped Differential PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev LocalField := ConifoldField.Field
local instance : Differential LocalField := ⟨ConifoldField.originalDerivative⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem derivative_embed (f : ℂ⟦X⟧) :
    (ConifoldField.embed f)′ = 32 * ConifoldField.embed (PowerSeries.derivative ℂ f) := by
  change ConifoldField.originalDerivative (ConifoldField.embed f) = _
  rw [ConifoldField.originalDerivative, Derivation.smul_apply, smul_eq_mul,
    ConifoldField.localDerivative_embed]

def fundamentalMatrix (A : Matrix n n ℂ⟦X⟧) : Matrix n n LocalField :=
  (OrdinaryPoint.fundamental A).map ConifoldField.embed

theorem fundamentalMatrix_isUnit (A : Matrix n n ℂ⟦X⟧) :
    IsUnit (fundamentalMatrix A) :=
  (OrdinaryPoint.fundamental_isUnit A).map ConifoldField.embed.mapMatrix

def fundamentalUnit (A : Matrix n n ℂ⟦X⟧) : (Matrix n n LocalField)ˣ :=
  (fundamentalMatrix_isUnit A).unit

@[simp] theorem fundamentalUnit_val (A : Matrix n n ℂ⟦X⟧) :
    (fundamentalUnit A : Matrix n n LocalField) = fundamentalMatrix A :=
  (fundamentalMatrix_isUnit A).unit_spec

theorem equation (A : Matrix n n ℂ⟦X⟧) :
    derivative (fundamentalMatrix A) =
      (32 : LocalField) • A.map ConifoldField.embed * fundamentalMatrix A := by
  have hd : derivative (fundamentalMatrix A) =
      (32 : LocalField) •
        (fun i j => PowerSeries.derivative ℂ (OrdinaryPoint.fundamental A i j) :
          Matrix n n ℂ⟦X⟧).map
          ConifoldField.embed := by
    ext i j
    exact derivative_embed _
  rw [hd, OrdinaryPoint.fundamental_equation]
  change (32 : LocalField) • ConifoldField.embed.mapMatrix
    (A * OrdinaryPoint.fundamental A) = _
  rw [map_mul, smul_mul_assoc]
  rfl

theorem fixed_by_coefficient_automorphism
    (σ : LocalField ≃+* LocalField)
    (hσ : ∀ a : ConifoldField.Laurent,
      σ (ConifoldField.coefficient a) = ConifoldField.coefficient a)
    (A : Matrix n n ℂ⟦X⟧) (i j : n) :
    σ (fundamentalMatrix A i j) = fundamentalMatrix A i j :=
  hσ (PrimeJet.emb (OrdinaryPoint.fundamental A i j))

end
end BinomialPowerSums.FifthConifoldOrdinaryPoint
