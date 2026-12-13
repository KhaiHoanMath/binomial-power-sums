import BinomialPowerSums.TorusHypersurface
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # The ambient torus and its genuine polar equations

Scalar extension of the rational split torus to `ℚ(z)` is integral.  Every
level equation `1-z S`, for a rational Laurent polynomial `S`, is nonzero.
Consequently each of the two polar hypersurfaces is an effective principal
divisor in the actual ambient torus.
-/

namespace BinomialPowerSums.TorusHypersurface
open scoped TensorProduct
noncomputable section
local notation "K" => RatFunc ℚ

/-- The ambient split torus after adjoining the parameter. -/
abbrev Ambient (d : ℕ) := GenericHypersurface.Ambient (Torus d)

instance ambient_nontrivial (d : ℕ) : Nontrivial (Ambient d) :=
  Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    ℚ K (Torus d) (algebraMap ℚ K).injective (algebraMap ℚ (Torus d)).injective

/-- The scalar extension of the split torus is an integral domain. -/
instance ambient_domain (d : ℕ) : IsDomain (Ambient d) := by
  let P := K ⊗[ℚ] MvPolynomial (Fin d) ℚ
  let e : P ≃ₐ[K] MvPolynomial (Fin d) K := MvPolynomial.algebraTensorAlgEquiv ℚ K
  have : IsDomain P := e.injective.isDomain e.toRingHom
  let g : P := (1 : K) ⊗ₜ[ℚ] monomial d
  have : NoZeroDivisors (Localization.Away g) :=
    IsLocalization.noZeroDivisors (Submonoid.powers g)
  let h : Ambient d ≃ₐ[K] Localization.Away g :=
    IsLocalization.Away.tensorProductEquivTMulRight ℚ K (monomial d) (Torus d)
  have : NoZeroDivisors (Ambient d) :=
    h.injective.noZeroDivisors h (map_zero h) (map_mul h)
  exact NoZeroDivisors.to_isDomain _

private def identityPoint (d : ℕ) : Torus d →ₐ[ℚ] ℚ :=
  point (fun _ => 1) (fun _ => one_ne_zero)

private def ambientPoint (d : ℕ) : Ambient d →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K)
    ((Algebra.ofId ℚ K).comp (identityPoint d)) (fun _ _ => Commute.all _ _)

private theorem ambientPoint_coordinates (d : ℕ) (s : Torus d) :
    ambientPoint d (Algebra.TensorProduct.includeRight s) =
      algebraMap ℚ K (identityPoint d s) := by
  change 1 * algebraMap ℚ K (identityPoint d s) = _
  exact one_mul _

/-- No rational Laurent polynomial makes `1-z S` vanish identically. -/
theorem equation_ne_zero (d : ℕ) (s : Torus d) :
    GenericHypersurface.equationPolynomial (Torus d) s ≠ 0 := by
  intro hz
  have he := congrArg (ambientPoint d) hz
  rw [GenericHypersurface.equationPolynomial, map_sub, map_one, map_mul,
    (ambientPoint d).commutes, ambientPoint_coordinates, map_zero] at he
  have hC (q : ℚ) : RatFunc.C q = algebraMap ℚ K q :=
    RingHom.congr_fun (Subsingleton.elim RatFunc.C (algebraMap ℚ K)) q
  have hp : algebraMap (Polynomial ℚ) K
      (1-Polynomial.X*Polynomial.C (identityPoint d s)) = 0 := by
    simpa only [map_sub, map_one, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      hC, Algebra.algebraMap_self, RingHom.id_apply] using he
  have hq : (1-Polynomial.X*Polynomial.C (identityPoint d s) : Polynomial ℚ)=0 :=
    (RatFunc.algebraMap_injective ℚ) (hp.trans (map_zero _).symm)
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) hq
  simp at hc

/-- The defining equation is a nonzerodivisor, for either family and every exponent. -/
theorem equation_regular (d : ℕ) (s : Torus d) :
    GenericHypersurface.equationPolynomial (Torus d) s ∈ nonZeroDivisors (Ambient d) :=
  mem_nonZeroDivisors_iff_ne_zero.mpr (equation_ne_zero d s)

end
end BinomialPowerSums.TorusHypersurface
