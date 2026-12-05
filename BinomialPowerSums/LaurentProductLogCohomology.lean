import BinomialPowerSums.LaurentProductLogComparison
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Horizontal logarithmic comparison on a split chart

For a tangential cochain complex over a characteristic-zero field, adjoining
a polynomial normal coordinate with logarithmic differential, or allowing
that coordinate to be invertible, yields isomorphic cohomology. On cycles the
map is the inclusion of forms. Truncation of negative powers gives its inverse,
and the difference from the identity is the boundary of an explicit primitive.
The parameter connection differentiates only tangential coefficients.
-/

namespace BinomialPowerSums.ProductLogResidue.Laurent

noncomputable section
open PeriodSubquotient

variable {K U V W U' V' W' : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

private abbrev Cohom (i : U →ₗ[K] V) (d : V →ₗ[K] W) :=
  LinearMap.ker d ⧸ boundariesInCycles i d

private def cycleMap {d : V →ₗ[K] W} {d' : V' →ₗ[K] W'} (f : V →ₗ[K] V')
    (hf : ∀ x, d x = 0 → d' (f x) = 0) : LinearMap.ker d →ₗ[K] LinearMap.ker d' :=
  (f.comp (LinearMap.ker d).subtype).codRestrict _ fun x ↦ hf x x.property

private def induced {i : U →ₗ[K] V} {d : V →ₗ[K] W} {i' : U' →ₗ[K] V'} {d' : V' →ₗ[K] W'}
    (f : V →ₗ[K] V') (hf : ∀ x, d x = 0 → d' (f x) = 0)
    (hi : ∀ y, ∃ z, i' z = f (i y)) : Cohom i d →ₗ[K] Cohom i' d' :=
  (boundariesInCycles i d).mapQ (boundariesInCycles i' d') (cycleMap f hf) (by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,hz⟩ := hi y
    exact ⟨z, hz.trans (congrArg f hy)⟩)

section Chart

open CategoryTheory

variable (C : CochainComplex (ModuleCat K) ℤ)

private abbrev Ω (q : ℤ) := (C.X q : Type _)
private abbrev δ (q : ℤ) : Ω C q →ₗ[K] Ω C (q+1) := (C.d q (q+1)).hom

/-- The logarithmic cohomology of the chart in total degree n. The two
adjacent differentials come from the coefficient cochain complex. -/
abbrev logCohomology (n : ℤ) :=
  Cohom (logLinearD (Ω C) (δ C) (n-2)) (logLinearD (Ω C) (δ C) ((n-2)+1))

/-- The analogous cohomology after inverting the normal coordinate. -/
abbrev openCohomology (n : ℤ) :=
  Cohom (openD (Ω C) (δ C) (n-2)) (openD (Ω C) (δ C) ((n-2)+1))

/-- The incoming maps really land in cycles for both charts. -/
theorem chart_differentials_comp_zero (q : ℤ) :
    (logLinearD (Ω C) (δ C) (q+1)).comp (logLinearD (Ω C) (δ C) q) = 0 ∧
      (openD (Ω C) (δ C) (q+1)).comp (openD (Ω C) (δ C) q) = 0 := by
  have dd (j : ℤ) (a : Ω C j) : δ C (j+1) (δ C j a) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d j (j+1) ((j+1)+1))) a
  exact ⟨LinearMap.ext (logD_sq (Ω C) (δ C) dd q), LinearMap.ext (openD_sq (Ω C) (δ C) dd q)⟩

private theorem boundaries_eq_bot [Subsingleton U] (i : U →ₗ[K] V) (d : V →ₗ[K] W) :
    boundariesInCycles i d = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨a,ha⟩
  change x = 0
  exact Subtype.ext (ha.symm.trans ((congrArg i (Subsingleton.elim a 0)).trans i.map_zero))

/-- In total degree zero the incoming boundaries vanish whenever the
tangential complex is zero in degrees minus one and minus two. -/
theorem degreeZero_boundaries [Subsingleton (C.X (-1))] [Subsingleton (C.X (-2))] :
    boundariesInCycles (logLinearD (Ω C) (δ C) (-2)) (logLinearD (Ω C) (δ C) (-1)) = ⊥ ∧
      boundariesInCycles (openD (Ω C) (δ C) (-2)) (openD (Ω C) (δ C) (-1)) = ⊥ :=
  by
    have : Subsingleton (Ω C ((-2)+1)) := by
      rw [show ((-2 : ℤ)+1) = -1 by decide]
      exact inferInstanceAs (Subsingleton (C.X (-1)))
    have : Subsingleton (Ω C (-2)) := inferInstanceAs (Subsingleton (C.X (-2)))
    exact ⟨boundaries_eq_bot _ _, boundaries_eq_bot _ _⟩

private def inducedInclude (n : ℤ) : logCohomology C n →ₗ[K] openCohomology C n :=
  induced (includeLog (Ω C) ((n-2)+1)) (fun x hx ↦ by
    rw [← includeLog_differential]
    exact (congrArg (includeLog (K := K) (Ω C) (((n-2)+1)+1)) hx).trans (map_zero _))
    (fun y ↦ ⟨includeLog (Ω C) (n-2) y, (includeLog_differential (Ω C) (δ C) (n-2) y).symm⟩)

private def inducedProject (n : ℤ) : openCohomology C n →ₗ[K] logCohomology C n :=
  induced (projectLog (Ω C) ((n-2)+1)) (fun x hx ↦ by
    change logD _ _ _ _ = _
    rw [← projectLog_differential]
    exact (congrArg (projectLog (K := K) (Ω C) (((n-2)+1)+1)) hx).trans (map_zero _))
    (fun y ↦ ⟨projectLog (Ω C) (n-2) y, (projectLog_differential (Ω C) (δ C) (n-2) y).symm⟩)

/-- Restriction to the punctured chart induces an isomorphism in every total
degree. For a cochain concentrated in nonnegative degrees this includes H⁰,
whose incoming boundaries vanish. -/
def logOpenCohomologyEquiv [CharZero K] (n : ℤ) :
    logCohomology C n ≃ₗ[K] openCohomology C n :=
  { inducedInclude C n with
    invFun := inducedProject C n
    left_inv := by
      rintro ⟨x⟩
      apply congrArg (boundariesInCycles _ _).mkQ
      exact Subtype.ext (projectLog_includeLog (K := K) (Ω C) ((n-2)+1) x.val)
    right_inv := by
      rintro ⟨x⟩
      symm
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨homotopy (K := K) (Ω C) (n-2) x.val, ?_⟩
      have h := homotopy_identity (Ω C) (δ C) (n-2) x.val
      rw [show openD (Ω C) (δ C) ((n-2)+1) x.val = 0 from x.property, map_zero,add_zero] at h
      exact h }

/-- The comparison takes the class of a logarithmic cocycle to the class
of the same form in the punctured chart. -/
theorem logOpenCohomologyEquiv_mk [CharZero K] (n : ℤ)
    (x : LinearMap.ker (logLinearD (Ω C) (δ C) ((n-2)+1))) :
    logOpenCohomologyEquiv C n ((boundariesInCycles _ _).mkQ x) =
      (boundariesInCycles _ _).mkQ
        ⟨includeLog (K := K) (Ω C) ((n-2)+1) x.val, by
          apply LinearMap.mem_ker.mpr
          rw [← includeLog_differential]
          exact (congrArg (includeLog (K := K) (Ω C) (((n-2)+1)+1)) x.property).trans (map_zero _)⟩ := rfl

variable [Differential K] (D : ∀ q, Connection K (Ω C q))
    (hd : ∀ q, (D q).Horizontal (D (q+1)) (δ C q))

include hd in
private theorem logHorizontal (q : ℤ) :
    (parameterConnection (Ω C) D q).Horizontal (parameterConnection (Ω C) D (q+1))
      (logLinearD (Ω C) (δ C) q) :=
  logD_horizontal (Ω C) (δ C) D hd q

/-- The connection on logarithmic cohomology obtained by passing from
coefficients to cycles and then to their classes. -/
def logCohomologyConnection (n : ℤ) : Connection K (logCohomology C n) :=
  cohomologyConnection _ _ _ _ _ (logHorizontal C D hd (n-2))
    (logHorizontal C D hd ((n-2)+1))

/-- The connection on the cohomology of the punctured chart. -/
def openCohomologyConnection (n : ℤ) : Connection K (openCohomology C n) :=
  cohomologyConnection _ _ _ _ _ (openD_horizontal (Ω C) (δ C) D hd (n-2))
    (openD_horizontal (Ω C) (δ C) D hd ((n-2)+1))

/-- The logarithmic comparison is horizontal for every horizontal parameter
connection on the coefficient complex. -/
theorem logOpenCohomologyEquiv_horizontal [CharZero K] (n : ℤ) :
    (logCohomologyConnection C D hd n).Horizontal (openCohomologyConnection C D hd n)
      (logOpenCohomologyEquiv C n).toLinearMap :=
  by
    rintro ⟨x⟩
    apply congrArg (boundariesInCycles _ _).mkQ
    exact Subtype.ext (includeLog_horizontal (Ω C) D ((n-2)+1) x.val)

end Chart
end
end BinomialPowerSums.ProductLogResidue.Laurent
