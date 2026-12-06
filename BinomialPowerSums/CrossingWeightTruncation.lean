import BinomialPowerSums.CrossingExteriorGrade
import BinomialPowerSums.LogBoundaryDifferential

/-! # The zero terms below the degree of a shifted residue complex

An exterior form of degree n has at most n logarithmic slots. Thus the
graded part of weight p vanishes in every degree strictly below p,
over any chart, including weights greater than the ambient dimension. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open LogBoundary

variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]

theorem weight_stabilizes (u : J → Sˣ) {n w : ℕ} (h : n ≤ w) :
    weight (K:=K) (A:=A) u n (w+1) = weight u n w := by
  apply le_antisymm _ (weight_mono u n (Nat.le_succ w))
  apply Submodule.span_mono
  rintro _ ⟨a,T,_,hl,hr,rfl⟩
  have hT : T.card ≤ n := by simpa using T.card_le_univ
  exact ⟨a,T,hT.trans h,hl,hr,rfl⟩

/-- The positively graded residue complex starts in cochain degree
equal to its weight. -/
theorem exteriorGrade_zero_below (u : J → Sˣ) {n w : ℕ} (h : n ≤ w)
    (x : ExteriorGrade (K:=K) A u n w) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change y.1 ∈ weight (K:=K) (A:=A) u n w
    exact weight_stabilizes (K:=K) (A:=A) u h ▸ y.2

end
end BinomialPowerSums.CrossingResidue
