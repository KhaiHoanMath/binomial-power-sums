import BinomialPowerSums.DivisorialLogSheaf

/-! # The divisorial filtration is finite in each exterior degree -/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace LogBoundary GeneratedFormSheaf
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K]

/-- In degree n a wedge has at most n logarithmic slots. -/
theorem ringWeight_le_degree {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (n w : ℕ) : ringWeight f n w ≤ ringWeight f n n := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let M := {a : A // IsUnit (f a)}
  change ∀ ⦃x⦄, x ∈ weight (K:=K) (A:=A) (fun a : M => a.property.unit) n w →
    x ∈ weight (K:=K) (A:=A) (fun a : M => a.property.unit) n n
  apply Submodule.span_mono
  rintro _ ⟨a,J,_,h₁,h₂,rfl⟩
  exact ⟨a,J,by simpa using J.card_le_univ,h₁,h₂,rfl⟩

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)

private theorem generators_le_bound (w b n : ℕ) (hn : n ≤ b) (V) :
    generators p U w n V ⊆ generators p U b n V := by
  rintro x ⟨a,ha,rfl⟩
  exact ⟨a,(ringWeight_mono _ n hn) (ringWeight_le_degree _ n w ha),rfl⟩

/-- Restriction preserves degree and the differential raises it by one.
Taking the generated subcomplex therefore retains the same degree bound. -/
theorem member_le_bound {b w n : ℕ} {V x}
    (hx : Member (onComplement p U) (onComplementD p U) (generators p U w) n V x) (hn : n ≤ b) :
    Member (onComplement p U) (onComplementD p U) (generators p U b) n V x := by
  induction hx with
  | generator n V x hx => exact .generator n V x (generators_le_bound p U w b n hn V hx)
  | zero n V => exact .zero n V
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hn) (ih₂ hn)
  | smul a _ ih => exact .smul a (ih hn)
  | restrict i _ ih => exact .restrict i (ih hn)
  | deriv _ ih => exact .deriv (ih (Nat.le_trans (Nat.le_succ _) hn))

/-- On each open, the logarithmic lattice in degree n stabilizes by weight n. -/
theorem term_stabilizes {w n : ℕ} (hn : n ≤ w) (V) :
    term (onComplement p U) (onComplementD p U) (generators p U w) n V =
      term (onComplement p U) (onComplementD p U) (generators p U n) n V := by
  exact le_antisymm (fun _ hx => member_le_bound p U hx le_rfl)
    (fun _ hx => generated_mono p U hn hx)

end
end BinomialPowerSums.DivisorialLog
