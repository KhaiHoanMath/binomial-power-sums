import BinomialPowerSums.SeedMixtureLeading
import BinomialPowerSums.SeedGaloisOrbit
import BinomialPowerSums.SeedGaloisAction

/-!
# Polynomial orbits and algebraic relations

A polynomial quotient with only finitely many values is constant. A
polynomial pair which specializes at the integers to the conjugates of
a given pair inherits every algebraic relation of the original pair.
-/

namespace BinomialPowerSums.SeedGalois

open Module UnipotentOrbit Polynomial
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F : Type} [Field F] [Algebra K F] [CharZero F]

theorem constant_quotient (p q : F[X]) (x y : F) (hx : x ≠ 0)
    (h : ∀ n : ℕ, ∃ σ : F ≃ₐ[K] F, p.eval (n:F) = σ x ∧ q.eval (n:F) = σ y)
    (ha : IsAlgebraic K (y/x)) :
    ∃ c : F, q = C c * p := by
  obtain ⟨P,hP,h0⟩ := ha
  by_contra! hn
  have ht := (P.aroots F).finite_toSet.biUnion
    (t := fun c => {t | (q - C c * p).IsRoot t})
    (fun c _ => finite_setOfPred_isRoot (sub_ne_zero.mpr (hn c)))
  apply Set.infinite_range_of_injective (Nat.cast_injective (R := F))
  apply ht.subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨σ,hp,hq⟩ := h n
  refine Set.mem_iUnion₂.mpr ⟨σ (y/x),mem_aroots.mpr ⟨hP,?_⟩,?_⟩
  · rw [aeval_algHom_apply,h0,map_zero]
  · change (q - C _ * p).eval (n:F) = 0
    rw [eval_sub,eval_mul,eval_C,hp,hq,← map_mul,div_mul_cancel₀ _ hx,sub_self]

theorem independent_of_polynomial (p q : F[X]) (x y : F)
    (h : ∀ n : ℕ, ∃ σ : F ≃ₐ[K] F, p.eval (n:F) = σ x ∧ q.eval (n:F) = σ y)
    (hi : AlgebraicIndependent K ![p,q]) :
    AlgebraicIndependent K ![x,y] := by
  apply algebraicIndependent_iff.mpr
  intro R hR
  apply algebraicIndependent_iff.mp hi
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := F))).mono
  rintro _ ⟨n,rfl⟩
  obtain ⟨σ,hp,hq⟩ := h n
  let e := (aeval (R := F) (n:F)).restrictScalars K
  have he (a : F[X]) : e a = a.eval (n:F) := by
    change aeval (n:F) a = _
    rw [aeval_def,Algebra.algebraMap_self,eval₂_id]
  have hh : (fun i => e (![p,q] i)) = fun i => σ.toAlgHom (![x,y] i) := by
    funext i
    fin_cases i
    · exact (he p).trans hp
    · exact (he q).trans hq
  change (MvPolynomial.aeval ![p,q] R).eval (n:F) = (0 : F[X]).eval (n:F)
  rw [← he,MvPolynomial.comp_aeval_apply,hh,← MvPolynomial.comp_aeval_apply,hR,
    map_zero,eval_zero]

end
end BinomialPowerSums.SeedGalois
