import BinomialPowerSums.CrossingResidueInsertion
import BinomialPowerSums.CanonicalDzDifferential
import BinomialPowerSums.AffineExteriorLocalization

/-! # Parameter maps on normal-first wedges

Projection from absolute forms is compatible with normal-first insertion.
Moving the parameter differential dz past p normal factors contributes
the same sign (-1)^p as in the shifted residue complex. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open ParameterCotangent UniversalExterior KaehlerDifferential
open ProductLogResidue.SplitLaurent LogBoundary
open scoped Classical ExteriorAlgebra
variable {p q : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem append_cons {M : Type*} (x : M) (a : Fin p → M) (v : Fin q → M) :
    Fin.append a (Fin.cons x v) = (Fin.natAdd p (0 : Fin (q+1))).insertNth x (Fin.append a v) := by
  refine Fin.eq_insertNth_iff.mpr ⟨?_,?_⟩
  · rw [Fin.append_right,Fin.cons_zero]
  · funext i
    let j := Fin.natAdd p (0 : Fin (q+1))
    induction i using Fin.addCases with
    | left i =>
      have h : j.succAbove (Fin.castAdd q i) = Fin.castAdd (q+1) i := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact i.isLt
      change Fin.append a (Fin.cons x v) (j.succAbove (Fin.castAdd q i)) = _
      rw [h,Fin.append_left,Fin.append_left]
    | right i =>
      have h : j.succAbove (Fin.natAdd p i) = Fin.natAdd p i.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · exact Nat.le_add_right p i.val
      change Fin.append a (Fin.cons x v) (j.succAbove (Fin.natAdd p i)) = _
      rw [h,Fin.append_right,Fin.cons_succ,Fin.append_right]

private theorem orient_cancel {M : Type*} [AddCommGroup M] (u : ℤˣ) (m : M) :
    m = (u : ℤ) • u • m := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

private theorem wedge_cons_append {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : M) (a : Fin p → M) (v : Fin q → M) :
    exteriorPower.ιMulti R (p+q+1) (Fin.cons x (Fin.append a v)) =
      (-1:ℤ)^p • exteriorPower.ιMulti R (p+(q+1)) (Fin.append a (Fin.cons x v)) := by
  let j := Fin.natAdd p (0 : Fin (q+1))
  have hs : (Equiv.Perm.sign j.cycleRange : ℤ) = (-1:ℤ)^p := by
    rw [Fin.sign_cycleRange,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
    rfl
  rw [append_cons,← Fin.cons_comp_cycleRange,← hs]
  have he := (exteriorPower.ιMulti R (p+q+1)).map_perm (Fin.cons x (Fin.append a v)) j.cycleRange
  refine Eq.trans ?_ (congrArg ((Equiv.Perm.sign j.cycleRange : ℤ) • ·) he.symm)
  exact orient_cancel (Equiv.Perm.sign j.cycleRange) _

local notation "K" => RatFunc ℚ
variable {A S : Type} [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra ℚ A] [Algebra ℚ S] [IsScalarTower ℚ K A] [IsScalarTower ℚ K S]
  [Algebra A S] [IsScalarTower ℚ A S] [IsScalarTower K A S]

omit [IsScalarTower ℚ K S] in
private theorem projection_prepend (a : Fin p → Ω[S⁄ℚ]) (x : ⋀[S]^q Ω[S⁄ℚ]) :
    projection (p+q) (prepend S a q x) = prepend S (map ℚ K S S ∘ a) q (projection q x) := by
  have h : (projection (p+q)).comp (prepend S a q) =
      (prepend S (map ℚ K S S ∘ a) q).comp (projection q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change projection (p+q) (prepend S a q (exteriorPower.ιMulti S q v)) =
      prepend S (map ℚ K S S ∘ a) q (projection q (exteriorPower.ιMulti S q v))
    rw [prepend_wedge,projection,exteriorPower.map_apply_ιMulti,projection,
      exteriorPower.map_apply_ιMulti,prepend_wedge]
    apply congrArg (exteriorPower.ιMulti S (p+q))
    funext i
    induction i using Fin.addCases <;> simp
  exact LinearMap.congr_fun h x

private theorem wedgeDz_prepend (a : Fin p → Ω[S⁄ℚ]) (x : ⋀[S]^q Ω[S⁄K]) :
    canonicalWedgeDz (p+q) (prepend S (map ℚ K S S ∘ a) q x) =
      (-1:ℤ)^p • prepend S a (q+1) (canonicalWedgeDz q x) := by
  have h : (canonicalWedgeDz (p+q)).comp (prepend S (map ℚ K S S ∘ a) q) =
      (-1:ℤ)^p • (prepend S a (q+1)).comp (canonicalWedgeDz q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    choose u hu using fun i => map_surjective ℚ K S (v i)
    have he : map ℚ K S S ∘ u = v := funext hu
    change canonicalWedgeDz (p+q) (prepend S (map ℚ K S S ∘ a) q (exteriorPower.ιMulti S q v)) =
      (-1:ℤ)^p • prepend S a (q+1) (canonicalWedgeDz q (exteriorPower.ιMulti S q v))
    have hc : Fin.append (map ℚ K S S ∘ a) (map ℚ K S S ∘ u) =
        map ℚ K S S ∘ Fin.append a u := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [← he,prepend_wedge,hc,canonicalWedgeDz_generator,canonicalWedgeDz_generator,prepend_wedge]
    exact wedge_cons_append _ _ _
  exact LinearMap.congr_fun h x

omit [IsScalarTower ℚ K A] [IsScalarTower ℚ K S] in
/-- Projection sends each normal factor to its relative differential. -/
theorem projection_normalWedge (a : Fin p → Ω[S⁄ℚ]) (η : ⋀[A]^q Ω[A⁄ℚ]) :
    projection (p+q) (normalWedge a q η) =
      normalWedge (map ℚ K S S ∘ a) q (projection q η) := by
  change projection (p+q) (prepend S a q (exteriorPullback ℚ A S q η)) =
    prepend S (map ℚ K S S ∘ a) q (exteriorPullback K A S q (projection q η))
  rw [projection_prepend]
  apply congrArg (prepend S (map ℚ K S S ∘ a) q)
  have h := LinearMap.congr_fun (baseProjection_natural (k:=ℚ) (IsScalarTower.toAlgHom K A S) q) η
  rw [show (IsScalarTower.toAlgHom K A S).restrictScalars ℚ = IsScalarTower.toAlgHom ℚ A S from rfl,
    pullForm_algebraMap, pullForm_algebraMap] at h
  exact h

/-- Insertion on the left of a symbol differs from insertion in its
regular part by the sign of moving dz behind the normal factors. -/
theorem canonicalWedgeDz_normalWedge (a : Fin p → Ω[S⁄ℚ]) (η : ⋀[A]^q Ω[A⁄K]) :
    canonicalWedgeDz (p+q) (normalWedge (map ℚ K S S ∘ a) q η) =
      (-1:ℤ)^p • normalWedge a (q+1) (canonicalWedgeDz q η) := by
  change canonicalWedgeDz (p+q) (prepend S (map ℚ K S S ∘ a) q (exteriorPullback K A S q η)) =
    (-1:ℤ)^p • prepend S a (q+1) (exteriorPullback ℚ A S (q+1) (canonicalWedgeDz q η))
  rw [wedgeDz_prepend]
  apply congrArg ((-1:ℤ)^p • ·)
  apply congrArg (prepend S a (q+1))
  have h := LinearMap.congr_fun (canonicalWedgeDz_natural (IsScalarTower.toAlgHom K A S) q) η
  rw [show (IsScalarTower.toAlgHom K A S).restrictScalars ℚ = IsScalarTower.toAlgHom ℚ A S from rfl,
    pullForm_algebraMap, pullForm_algebraMap] at h
  exact h.symm

end
end BinomialPowerSums.CrossingResidue
