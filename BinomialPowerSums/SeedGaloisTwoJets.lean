import BinomialPowerSums.SeedGaloisHighest
import BinomialPowerSums.SeedGaloisPolynomialPairs

/-!
# Two independent consecutive jets of a homogeneous solution

A nonzero solution in the irreducible representation can be moved to
the top of a unipotent chain. Its logarithmic derivative is transcendental:
otherwise that action would preserve its line, and hence fix it. For
a relation on a solution and its derivative, the leading homogeneous
part would force an algebraic logarithmic derivative at the bottom
of the chain. This works without identifying the full Galois group.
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

variable {F V : Type} [Field F] [Algebra K F] [Algebra ℂ F] [Differential F]
  [AddCommGroup V] [Module ℂ V] {G : Subgroup (V ≃ₗ[ℂ] V)} {d : ℕ}

/-- A faithful realization of a vector space by scalar solutions. -/
structure Evaluation (G : Subgroup (V ≃ₗ[ℂ] V)) (f : V →ₗ[ℂ] F) : Prop where
  inj : Function.Injective f
  const : ∀ x : F, x′ = 0 → ∃ c : ℂ, x = algebraMap ℂ F c
  equiv : ∀ u ∈ G, ∃ σ : automorphisms F, ∀ x, f (u x) = σ.val (f x)

namespace Evaluation

variable {f : V →ₗ[ℂ] F} (hf : Evaluation G f) (hd : Height G d)
  [CharZero F]

include hf hd in
theorem orbits {x : V} (hx : x ≠ 0) :
    ∃ (p q : F[X]) (w : V), w ≠ 0 ∧
      (∀ n : ℕ, ∃ σ : F ≃ₐ[K] F, p.eval (n:F) = σ (f x) ∧ q.eval (n:F) = σ (f x)′) ∧
      p.eval 0 = f x ∧ q.eval 0 = (f x)′ ∧ p.natDegree = d ∧ q.natDegree ≤ d ∧
      q.coeff d / p.coeff d = (f w)′ / f w ∧
      (0 < d → ∀ c : ℂ, w ≠ c • x) := by
  obtain ⟨u,hu,hz,hw⟩ := hd x hx
  let N : End ℂ V := u.toLinearMap - 1
  let w := (N^d) x
  obtain ⟨p,hp,hpd,hpc⟩ := polynomial_bound (u := u) hz x f.toAddMonoidHom
  obtain ⟨q,hq,hqd,hqc⟩ := polynomial_bound (u := u) hz x
    (Differential.deriv.toAddMonoidHom.comp f.toAddMonoidHom)
  have hne : f w ≠ 0 := (map_ne_zero_iff f hf.inj).mpr hw
  have hn : (d.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  change p.coeff d = f w / _ at hpc
  change q.coeff d = (f w)′ / _ at hqc
  refine ⟨p,q,w,hw,?_,?_,?_,natDegree_eq_of_le_of_coeff_ne_zero hpd ?_,hqd,?_,?_⟩
  · intro n
    obtain ⟨σ,hσ⟩ := hf.equiv (u^n) (G.pow_mem hu n)
    exact ⟨σ.val,(hp n).trans (hσ x),(hq n).trans ((congrArg Differential.deriv
      (hσ x)).trans (σ.prop _))⟩
  · have h := hp 0
    rw [Nat.cast_zero,pow_zero] at h
    exact h
  · have h := hq 0
    rw [Nat.cast_zero,pow_zero] at h
    exact h
  · rw [hpc]; exact div_ne_zero hne hn
  · rw [hqc,hpc,div_div_div_cancel_right₀ hn]
  · intro hpos c hc
    have hk : c ≠ 0 := fun h => hw (hc.trans (by rw [h,zero_smul]))
    have h0 : N w = 0 := by
      change N ((N^d) x) = _
      rw [← End.mul_apply,← pow_succ',show N^(d+1) = 0 from hz]; rfl
    rw [hc,map_smul] at h0
    have hnx := (smul_eq_zero.mp h0).resolve_left hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    apply hw
    change (N^(l+1)) x = _
    rw [pow_succ,End.mul_apply,hnx,map_zero]

include hf hd in
theorem log_transcendental (hpos : 0 < d) {x : V} (hx : x ≠ 0) :
    Transcendental K ((f x)′ / f x) := by
  intro ha
  obtain ⟨p,q,w,hw,ho,hp,hq,hpd,_,hr,hline⟩ := hf.orbits hd hx
  have hfx : f x ≠ 0 := (map_ne_zero_iff f hf.inj).mpr hx
  have hfw : f w ≠ 0 := (map_ne_zero_iff f hf.inj).mpr hw
  obtain ⟨c,hc⟩ := constant_quotient p q (f x) ((f x)′) hfx ho ha
  have hx' : (f x)′ = c * f x := by rw [← hq,hc,eval_mul,eval_C,hp]
  have hpc : p.coeff d ≠ 0 := by
    rw [← hpd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hpd.symm ▸ hpos))
  rw [hc,coeff_C_mul,mul_div_cancel_right₀ _ hpc] at hr
  have hw' := (div_eq_iff hfw).mp hr.symm
  have hder : (f w / f x)′ = 0 := by
    rw [Derivation.leibniz_div,hw',hx']
    simp only [smul_eq_mul]
    ring
  obtain ⟨a,ha⟩ := hf.const _ hder
  exact hline hpos a (hf.inj (by rw [map_smul,Algebra.smul_def,← ha,div_mul_cancel₀ _ hfx]))

include hf hd in
theorem independent (hpos : 0 < d) {x : V} (hx : x ≠ 0) :
    AlgebraicIndependent K ![f x,(f x)′] := by
  obtain ⟨p,q,w,hw,ho,_,_,hpd,hqd,hr,_⟩ := hf.orbits hd hx
  apply independent_of_polynomial p q _ _ ho
  by_contra hn
  have ha := SeedMixture.leading_ratio p q (by omega) (by omega) hn
  rw [hpd,hr] at ha
  exact hf.log_transcendental hd hpos hw ha

end Evaluation

end
end BinomialPowerSums.SeedGalois
