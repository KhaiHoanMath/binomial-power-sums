import BinomialPowerSums.ParameterContraction
import BinomialPowerSums.KatzOdaGradedSplitting
import BinomialPowerSums.KatzOdaScalar
import BinomialPowerSums.PeriodLinearCombinations

/-! # The parameter lift in arbitrary exterior degree

A lift of differentiation on ℚ(z) gives a graded splitting of the
absolute de Rham complex. No basis of relative one-forms is needed. The
complementary projection is contraction followed by relative projection.
-/

namespace BinomialPowerSums.AffineComparison

open KaehlerDifferential UniversalExterior ParameterCotangent LogBoundary
open RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

abbrev Rel (A : Type) [CommRing A] [Algebra K A] (q : ℕ) := ⋀[A]^q Ω[A⁄K]
abbrev Abs (A : Type) [CommRing A] [Algebra ℚ A] (q : ℕ) := ⋀[A]^q Ω[A⁄ℚ]

/-- The coefficient of dz in the splitting defined by the lift. -/
def normal (n : ℕ) : Abs A (n+1) →ₗ[A] Rel A n :=
  (projection n).comp (contraction (parameterQ A P) n)

include hP

theorem normal_dz {n : ℕ} (x : Rel A n) :
    normal P n (canonicalWedgeDz n x) = x :=
  projection_contraction_wedgeDz P hP n x

theorem normal_spatial {n : ℕ} (x : Rel A (n+1)) :
    normal P n (spatialSection P hP (n+1) x) = 0 := by
  suffices (normal P n).comp (spatialSection P hP (n+1)) = 0 from LinearMap.congr_fun this x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have h (w : Ω[A⁄K]) :
      (parameterQ A P).liftKaehlerDifferential (liftOne P hP w) = 0 :=
    congrArg Prod.snd ((split A P hP).apply_symm_apply (w,0))
  change projection n (contraction (parameterQ A P) n
    (spatialSection P hP (n+1) (exteriorPower.ιMulti A (n+1) v))) = 0
  rw [spatialSection, exteriorPower.map_apply_ιMulti, contraction_wedge]
  simp only [Function.comp_apply,h,zero_smul,smul_zero,Finset.sum_const_zero,map_zero]

/-- Absolute forms split into a tangential and a dz component, even on
an affine with nonfree cotangent module. -/
theorem decomposition {n : ℕ} (y : Abs A (n+1)) :
    y = spatialSection P hP (n+1) (projection (n+1) y) + canonicalWedgeDz n (normal P n y) := by
  let L : Abs A (n+1) →ₗ[A] Abs A (n+1) :=
    LinearMap.id - (spatialSection P hP (n+1)).comp (projection (n+1)) -
      (canonicalWedgeDz n).comp (normal P n)
  have hdz (z : Rel A n) : L (canonicalWedgeDz n z) = 0 := by
    have hπ : projection (n+1) (canonicalWedgeDz n z) = 0 :=
      LinearMap.congr_fun (projection_canonicalWedgeDz n) z
    simp only [L,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hπ,map_zero,
      normal_dz P hP,sub_zero,sub_self]
  let F := exteriorPower.ιMulti A (n+1) (M := Ω[A⁄ℚ])
  have hfront (x : Fin (n+1) → Ω[A⁄ℚ]) (hx : x 0 = dz A) : L (F x) = 0 := by
    have he : x = Fin.cons (dz A) (Fin.tail x) := by rw [← hx, Fin.cons_self_tail]
    rw [he]
    exact (congrArg L (canonicalWedgeDz_generator (Fin.tail x))).symm.trans (hdz _)
  have hslot (x : Fin (n+1) → Ω[A⁄ℚ]) (i : Fin (n+1)) (hx : x i = dz A) :
      L (F x) = 0 := by
    by_cases hi : 0 = i
    · exact hfront x (hi ▸ hx)
    have h := hfront (x ∘ Equiv.swap 0 i) (by simp [hx])
    rw [F.map_swap x hi, map_neg, neg_eq_zero] at h
    exact h
  have hz : L = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    let v := KaehlerDifferential.map ℚ K A A ∘ x
    let a := liftOne P hP ∘ v
    have ha (i) : ∃ c : A, x i - a i = c • dz A := by
      apply cotangent_kernel_dz
      rw [map_sub, show KaehlerDifferential.map ℚ K A A (a i) = v i from projection_liftOne P hP _]
      exact sub_self _
    let w (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i ∈ s then x i else a i
    have h (s : Finset (Fin (n+1))) : L (F (w s)) = 0 := by
      induction s using Finset.induction_on with
      | empty =>
        have he : F (w ∅) = spatialSection P hP (n+1) (exteriorPower.ιMulti A (n+1) v) := by
          simp only [spatialSection,exteriorPower.map_apply_ιMulti,w,Finset.notMem_empty,if_false]
          rfl
        rw [he]
        simp only [L,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
          projection_spatialSection,normal_spatial,map_zero,sub_self]
      | @insert i s hi ih =>
        obtain ⟨c,hc⟩ := ha i
        have he : w (insert i s) = Function.update (w s) i (w s i + c • dz A) := by
          funext j
          by_cases hj : j = i
          · subst j
            simpa [w, hi] using (sub_eq_iff_eq_add'.mp hc)
          · simp [w,hj]
        rw [he,F.map_update_add,Function.update_eq_self,F.map_update_smul,map_add,map_smul,
          ih,hslot _ i (Function.update_self ..),smul_zero,add_zero]
    change L (F x) = 0
    simpa only [w,Finset.mem_univ,if_true] using h Finset.univ
  have h : y - spatialSection P hP (n+1) (projection (n+1) y) -
      canonicalWedgeDz n (normal P n y) = 0 := LinearMap.congr_fun hz y
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

end
end BinomialPowerSums.AffineComparison
