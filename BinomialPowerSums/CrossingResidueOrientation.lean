import BinomialPowerSums.CrossingResidueIndex
import BinomialPowerSums.LogBoundaryDifferential
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # Orientation of residue basis wedges

Use the inherited order on both component indices and surviving
cotangent indices, putting the logarithmic factors first. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential
open scoped Classical ExteriorAlgebra
variable {w q : ℕ}

/-- The normal-first permutation sorts the marked positions first and
the unmarked positions last, preserving each internal order. -/
def normalFirst (T : Finset (Fin (w+q))) (hT : T.card=w) : Equiv.Perm (Fin (w+q)) := by
  have h₁ : Fintype.card {i // i∈T}=w := (Fintype.card_coe T).trans hT
  have h₂ : Fintype.card {i // i∉T}=q := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,h₁]
    omega
  exact finSumFinEquiv.symm.trans (((Fintype.orderIsoFinOfCardEq _ h₁).toEquiv.sumCongr
    (Fintype.orderIsoFinOfCardEq _ h₂).toEquiv).trans (Equiv.sumCompl (·∈T)))

theorem normalFirst_left (T : Finset (Fin (w+q))) (hT : T.card=w) (i : Fin w) :
    normalFirst T hT (Fin.castAdd q i) ∈ T := by
  simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
  exact Subtype.property _

theorem normalFirst_right (T : Finset (Fin (w+q))) (hT : T.card=w) (i : Fin q) :
    normalFirst T hT (Fin.natAdd w i) ∉ T := by
  simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
  exact @Subtype.property (Fin (w+q)) (fun i => i∉T) _

/-- The sign acting on each quotient-ring coordinate is exactly the
sign arising from the alternating universal Kähler wedge. -/
theorem wedge_normalFirst {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (T : Finset (Fin (w+q))) (hT : T.card=w) (x : Fin (w+q)→V) :
    exteriorPower.ιMulti R (w+q) (x ∘ normalFirst T hT) =
      Equiv.Perm.sign (normalFirst T hT) • exteriorPower.ιMulti R (w+q) x :=
  (exteriorPower.ιMulti R (w+q)).map_perm x _

/-- On a closed decomposable wedge, moving the coefficient differential
behind the first p logarithmic factors introduces the residue shift
sign (-1)^p. This identity holds in the actual exterior power. -/
theorem derivative_normal_first {K S : Type*} [Field K] [CommRing S] [Algebra K S] {d n : ℕ}
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (a : S) (v : Fin n→Ω[S⁄K])
    (hv : ProductLogResidue.SplitLaurent.frameExteriorD b n (exteriorPower.ιMulti S n v)=0)
    (p : Fin (n+1)) :
    ProductLogResidue.SplitLaurent.frameExteriorD b n (a • exteriorPower.ιMulti S n v) =
      ((-1:ℤˣ)^p.val) • exteriorPower.ιMulti S (n+1) (p.insertNth (KaehlerDifferential.D K S a) v) := by
  rw [ProductLogResidue.SplitLaurent.frameExteriorD_smul_wedge,hv,smul_zero,add_zero,
    ← Fin.cons_comp_cycleRange,AlternatingMap.map_perm,← Fin.sign_cycleRange]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.cycleRange) with h | h <;> simp [h,Units.smul_def]

/-- Multiplication by the orientation character on any ambient module. -/
def signEquiv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (ε : ℤˣ) : M ≃ₗ[R] M where
  toFun x := ε • x
  invFun x := ε⁻¹ • x
  left_inv x := inv_smul_smul _ x
  right_inv x := smul_inv_smul _ x
  map_add' _ _ := smul_add _ _ _
  map_smul' a x := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Units.smul_def]

end
end BinomialPowerSums.CrossingResidue
