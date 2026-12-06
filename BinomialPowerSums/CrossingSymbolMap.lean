import BinomialPowerSums.SplitExteriorPullback
import BinomialPowerSums.LogBoundaryEquations

/-! # Wedging an arbitrary regular form with a fixed list of dlogs

Exterior multiplication in the final slots is a genuine linear map on
the ambient exterior power. Its formula on decomposable forms fixes
the orientation of the Poincaré residue symbol. -/
namespace BinomialPowerSums.LogBoundary.ResidueSymbol
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped Classical ExteriorAlgebra
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {p q : ℕ}

omit [AddCommGroup M] in
private theorem append_update (x : Fin p→M) (y : Fin q→M) (j : Fin q) (z : M) :
    Fin.append x (Function.update y j z)=Function.update (Fin.append x y) (Fin.natAdd p j) z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · have h : Fin.castAdd q i ≠ Fin.natAdd p j := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    simp [Function.update_of_ne h]
  · by_cases h : i=j
    · subst i
      simp
    · have h' : Fin.natAdd p i≠Fin.natAdd p j := by
        intro he
        exact h (Fin.ext <| by have hv := congrArg Fin.val he; simp only [Fin.val_natAdd] at hv; omega)
      simp [Function.update_of_ne h,Function.update_of_ne h']

private def tailAlternating (x : Fin p→M) (q : ℕ) : M [⋀^Fin q]→ₗ[R] (⋀[R]^(p+q) M) where
  toFun y := exteriorPower.ιMulti R (p+q) (Fin.append x y)
  map_update_add' := by
    intro _ y i a b
    change exteriorPower.ιMulti R _ (Fin.append x (Function.update y i (a+b))) = _
    simp only [append_update,AlternatingMap.map_update_add]
  map_update_smul' := by
    intro _ y i c z
    change exteriorPower.ιMulti R _ (Fin.append x (Function.update y i (c • z))) = _
    simp only [append_update,AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' y i j h hij := by
    apply (exteriorPower.ιMulti R (p+q)).map_eq_zero_of_eq _ (i:=Fin.natAdd p i) (j:=Fin.natAdd p j)
    · simpa only [Fin.append_right] using h
    · intro he
      apply hij
      exact Fin.ext <| by have hv := congrArg Fin.val he; simp only [Fin.val_natAdd] at hv; omega

/-- Left multiplication by an ordered list of covectors, in the
universal exterior algebra. -/
def wedgePrefix (x : Fin p→M) (q : ℕ) : (⋀[R]^q M) →ₗ[R] (⋀[R]^(p+q) M) :=
  exteriorPower.alternatingMapLinearEquiv (tailAlternating x q)

theorem wedgePrefix_wedge (x : Fin p→M) (y : Fin q→M) :
    wedgePrefix (R:=R) x q (exteriorPower.ιMulti R q y) = exteriorPower.ιMulti R (p+q) (Fin.append x y) := by
  rw [wedgePrefix,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]

/-- The Poincaré residue symbol for an arbitrary regular exterior form. -/
def formSymbol (u : J→Sˣ) (σ : Fin p→J) (q : ℕ) : (⋀[A]^q Ω[A⁄K]) →ₗ[A] (⋀[S]^(p+q) Ω[S⁄K]) :=
  ((wedgePrefix (R:=S) (fun i => dlog (K:=K) (u (σ i))) q).restrictScalars A).comp (exteriorPullback K A S q)

theorem formSymbol_wedge (u : J→Sˣ) (σ : Fin p→J) (η : Fin q→Ω[A⁄K]) :
    formSymbol u σ q (exteriorPower.ιMulti A q η) = exteriorPower.ιMulti S (p+q)
      (Fin.append (fun i => dlog (K:=K) (u (σ i))) (fun i => KaehlerDifferential.map K K A S (η i))) := by
  rw [formSymbol,LinearMap.comp_apply,LinearMap.restrictScalars_apply,exteriorPullback_wedge,wedgePrefix_wedge]

end
end BinomialPowerSums.LogBoundary.ResidueSymbol
