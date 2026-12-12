import BinomialPowerSums.CanonicalDz
import BinomialPowerSums.LogBoundaryCartan

/-! # Retraction of the parameter inclusion by interior multiplication

For any lift of the parameter derivation, contraction of an absolute
form followed by projection retracts the map given by wedging with dz.
When the lift is tangent to the boundary, this retraction can therefore
detect membership in each pole weight on the kernel of the projection.
-/

namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open LogBoundary RelativePeriodAlgebra
open scoped ExteriorAlgebra
local notation "K" => RatFunc ℚ
variable {S : Type} [CommRing S] [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S]
  (P : Derivation ℤ S S)
  (hP : ∀ r : K, P (algebraMap K S r) = algebraMap K S (rationalParameter.deriv r))

include hP in
theorem projection_contraction_wedgeDz (n : ℕ) (x : ⋀[S]^n Ω[S⁄K]) :
    projection n (contraction (parameterQ S P) n (canonicalWedgeDz n x)) = x := by
  suffices (projection (S:=S) n).comp
      ((contraction (parameterQ S P) n).comp (canonicalWedgeDz (A:=S) n)) = LinearMap.id from
    LinearMap.congr_fun this x
  rw [canonicalWedgeDz_eq_lift P hP]
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hz : (parameterQ S P).liftKaehlerDifferential (dz S) = 1 :=
    congrArg Prod.snd (coordinates_dz S P hP)
  have hv (w : Ω[S⁄K]) :
      (parameterQ S P).liftKaehlerDifferential (liftOne P hP w) = 0 :=
    congrArg Prod.snd ((split S P hP).apply_symm_apply (w,0))
  change projection n (contraction (parameterQ S P) n
    (wedgeDz P hP n (exteriorPower.ιMulti S n v))) = exteriorPower.ιMulti S n v
  rw [wedgeDz_generator, contraction_wedge, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
    Fin.tail_cons, Fin.cons_succ, Function.comp_apply, hz, hv, zero_smul, smul_zero,
    Finset.sum_const_zero, add_zero, projection, exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti S n) (funext fun _ => projection_liftOne P hP _)

end
end BinomialPowerSums.ParameterCotangent
