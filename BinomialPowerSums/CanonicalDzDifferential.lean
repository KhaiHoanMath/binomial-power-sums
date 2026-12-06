import BinomialPowerSums.CanonicalDz
import BinomialPowerSums.DeRhamChangeOfBaseField
import Mathlib.Data.Fin.VecNotation

/-! # Naturality and the shifted differential for the Katz–Oda subcomplex

Canonical insertion of dz commutes with pullback on every algebra and
anticommutes with the de Rham differential. The sign comes from exchanging
the first two one-forms of an alternating product. -/

namespace BinomialPowerSums.ParameterCotangent
open KaehlerDifferential UniversalExterior ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
variable {A B : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  [CommRing B] [Algebra ℚ B] [Algebra K B] [IsScalarTower ℚ K B]

private abbrev z (A : Type) [CommRing A] [Algebra K A] := algebraMap K A RatFunc.X

theorem canonicalWedgeDz_exactWedge {q : ℕ} (v : Fin q → A) :
    canonicalWedgeDz q (exactWedge K v) = exactWedge ℚ (Fin.cons (z A) v) := by
  let w (i : Fin q) := D ℚ A (v i)
  have hw : map ℚ K A A ∘ w = fun i => D K A (v i) := by
    funext i
    exact map_D ℚ K A A (v i)
  have h := canonicalWedgeDz_generator w
  rw [hw] at h
  refine h.trans (congrArg (exteriorPower.ιMulti A (q+1)) ?_)
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The projection kills every absolute form with initial factor dz. -/
theorem projection_canonicalWedgeDz (q : ℕ) :
    (baseProjection ℚ K A (q+1)).comp (canonicalWedgeDz (A := A) q) = 0 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  choose w hw using fun i => map_surjective ℚ K A (v i)
  have e : map ℚ K A A ∘ w = v := funext hw
  change baseProjection ℚ K A (q+1) (canonicalWedgeDz q (exteriorPower.ιMulti A q v)) = 0
  rw [← e, canonicalWedgeDz_generator, baseProjection, exteriorPower.map_apply_ιMulti]
  apply (exteriorPower.ιMulti A (q+1)).map_coord_zero (i := 0)
  change map ℚ K A A (D ℚ A (algebraMap K A RatFunc.X)) = 0
  rw [map_D, Algebra.algebraMap_self_apply, Derivation.map_algebraMap]

/-- Insertion of dz is natural under all K-algebra maps, including all
restriction maps of regular functions. -/
theorem canonicalWedgeDz_natural (f : A →ₐ[K] B) (q : ℕ) :
    (pullForm (f.restrictScalars ℚ) (q+1)).comp ((canonicalWedgeDz (A := A) q).restrictScalars ℚ) =
      ((canonicalWedgeDz (A := B) q).restrictScalars ℚ).comp ((pullForm f q).restrictScalars ℚ) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators («K» := K)
  intro a v
  change pullForm (f.restrictScalars ℚ) (q+1) (canonicalWedgeDz q (a • exactWedge K v)) =
    canonicalWedgeDz q (pullForm f q (a • exactWedge K v))
  rw [map_smul, canonicalWedgeDz_exactWedge, pull_exactWedge, pull_exactWedge,
    map_smul, canonicalWedgeDz_exactWedge]
  have hz : f (z A) = z B := f.commutes RatFunc.X
  change f a • exactWedge ℚ (f ∘ Fin.cons (z A) v) = _
  rw [Fin.comp_cons, hz]

/-- The differential on the kernel is minus the relative differential. -/
theorem canonicalWedgeDz_d (q : ℕ) :
    (deRhamDifferential (A := ℚ) (B := A) (q+1)).comp ((canonicalWedgeDz (A := A) q).restrictScalars ℚ) =
      -(((canonicalWedgeDz (A := A) (q+1)).restrictScalars ℚ).comp
        ((deRhamDifferential (A := K) (B := A) q).restrictScalars ℚ)) := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators («K» := K)
  intro a v
  change deRhamDifferential (q+1) (canonicalWedgeDz q (a • exactWedge K v)) =
    -canonicalWedgeDz (q+1) (deRhamDifferential q (a • exactWedge K v))
  rw [map_smul, canonicalWedgeDz_exactWedge, d_exactWedge, d_exactWedge, canonicalWedgeDz_exactWedge]
  have swap : Fin.cons (z A) (Fin.cons a v) ∘ Equiv.swap 0 1 = Fin.cons a (Fin.cons (z A) v) :=
    Matrix.cons_cons_comp_swap_zero_one _ _ _
  rw [← swap]
  exact (exteriorPower.ιMulti A (q+2)).map_swap ((D ℚ A) ∘ Fin.cons (z A) (Fin.cons a v))
    (by exact Fin.zero_ne_one)

end
end BinomialPowerSums.ParameterCotangent
