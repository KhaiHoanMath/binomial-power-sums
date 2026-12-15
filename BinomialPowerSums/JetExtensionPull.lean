import BinomialPowerSums.JetExtensionQuartic

/-!
# Embedding the ordinary logarithm field in the quadratic cover

The substitution `z = -x²` extends to the logarithm by `L ↦ 2L`.
It intertwines the original derivation and the normalized derivative
on the cover. Consequently one can transport supported actions into the
ambient field containing the signed cubic solution frame.
-/

namespace BinomialPowerSums.JetExtension

open Polynomial FifthComplex QuarticJet.Frobenius SeedJordan SeedScalarTaylorContinuation
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 15000

local instance pullCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance pullDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local notation "x₀" => QuarticJet.x
local notation "toField" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

private def substitute : L[X] →+* L[X] :=
  (aeval (C (2 : L) * X)).toRingHom.comp (mapRingHom signedPull)

private theorem substitute_injective : Function.Injective substitute := by
  have h : Function.Injective (aeval (C (2 : L) * X) : L[X] →ₐ[L] L[X]) := by
    let f : L[X] →ₐ[L] L[X] := aeval (C ((2:L)⁻¹) * X)
    have he : f.comp (aeval (C (2 : L) * X)) = AlgHom.id L L[X] := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply,aeval_X,AlgHom.id_apply,f,map_mul,aeval_C]
      change C (2:L) * (C ((2:L)⁻¹) * X) = X
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num : (2:L) ≠ 0),map_one,one_mul]
    exact Function.LeftInverse.injective (g := f) (fun x => DFunLike.congr_fun he x)
  exact h.comp (Polynomial.map_injective signedPull signedPull.injective)

private def pullPoly : L[X] →+* E := (toField).comp substitute

private theorem pullPoly_injective : Function.Injective pullPoly :=
  (IsFractionRing.injective L[X] E).comp substitute_injective

/-- The differential substitution on rational functions of the logarithm. -/
def pull : E →+* E := IsFractionRing.lift (A := Polynomial L) (K := E) (L := E) (g := pullPoly) pullPoly_injective

theorem pull_poly (p : L[X]) : pull (toField p) = toField (substitute p) := by
  change pull (algebraMap L[X] E p) = pullPoly p
  unfold pull
  exact IsFractionRing.lift_algebraMap (A := Polynomial L) (K := E) (L := E) (g := pullPoly) pullPoly_injective p

theorem pull_coefficient (a : L) : pull (coefficient a) = signedLaurent a := by
  change pull (RatFunc.C a) = RatFunc.C (signedPull a)
  rw [← RatFunc.algebraMap_C,pull_poly,substitute,RingHom.comp_apply]
  change toField (aeval (C (2:L)*X) ((C a).map signedPull)) = _
  rw [map_C,aeval_C]
  exact RatFunc.algebraMap_C _

theorem pull_log : pull logarithm = 2 * logarithm := by
  rw [logarithm,← RatFunc.algebraMap_X,pull_poly,substitute,RingHom.comp_apply]
  change toField (aeval (C (2:L)*X) (X.map signedPull)) = _
  rw [Polynomial.map_X,aeval_X,map_mul,map_ofNat,map_ofNat]

private theorem pull_deriv_log : signedDerivative (pull logarithm) =
    pull (logDerivative logarithm) := by
  rw [pull_log,signedDerivative,Derivation.smul_apply,smul_eq_mul,
    show 2 * logarithm = logarithm + logarithm from two_mul _,map_add,
    logarithm,logDerivative,FormalLog.derivative_log,pull_coefficient,signedLaurent_apply,
    map_inv₀ signedPull,signedPull_x,map_inv₀,map_inv₀,map_neg,map_pow]
  have h : coefficient x₀ ≠ 0 :=
    (map_ne_zero_iff _ coefficient.injective).mpr QuarticJet.x_ne
  field_simp
  ring

private theorem pull_deriv_poly (p : L[X]) :
    signedDerivative (pull (toField p)) = pull (logDerivative (toField p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C]
    change signedDerivative (pull (coefficient a)) = pull (logDerivative (coefficient a))
    rw [pull_coefficient,signedLaurent_derivative,logDerivative,
      FormalLog.derivative_coefficient,pull_coefficient]
    rfl
  | add a b ha hb =>
    simp only [map_add,ha,hb]
  | monomial n a ih =>
    have hm (x y : E) (hx : signedDerivative (pull x) = pull (logDerivative x))
        (hy : signedDerivative (pull y) = pull (logDerivative y)) :
        signedDerivative (pull (x*y)) = pull (logDerivative (x*y)) := by
      rw [map_mul,Derivation.leibniz,Derivation.leibniz,hx,hy,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    rw [pow_succ,← mul_assoc,map_mul _ (C a * X ^ n),RatFunc.algebraMap_X]
    exact hm _ _ ih pull_deriv_log

theorem pull_deriv (x : E) : signedDerivative (pull x) = pull (logDerivative x) := by
  induction x using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,pull_deriv_poly,
      map_sub,map_mul,map_pow,map_inv₀]



section
attribute [local instance] FifthCompanionField.baseAlgebra
variable {A B : Type} [Field A] [Field B] [Algebra K A] [Algebra K B]
  [Differential A] [Differential B]

theorem Covered.map {f : FifthCompanionField.Extension →ₐ[K] A} {s : Set A}
    (h : Covered f s) (g : A →ₐ[K] B) (hg : ∀ x, g x′ = (g x)′) :
    Covered (g.comp f) (g '' s) := by
  obtain ⟨S,hF,hA,hd,hD,b,u,p,N,hS,hb,hu,hp,hn,hs,he⟩ := h
  refine ⟨S,hF,hA,hd,hD,g.comp b,u,p,N,hS,?_,?_,hp,hn,hs,?_⟩
  · intro x
    rw [AlgHom.comp_apply,hb,hg,AlgHom.comp_apply]
  · intro x
    rw [AlgHom.comp_apply,hu,AlgHom.comp_apply]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl,hy⟩ := he _ hx
    exact ⟨y,rfl,hy⟩

end

end
end BinomialPowerSums.JetExtension
