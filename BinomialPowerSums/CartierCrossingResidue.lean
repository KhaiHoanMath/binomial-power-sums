import BinomialPowerSums.CartierCrossingFrame
import BinomialPowerSums.CrossingExteriorGrade

/-! # Pole-weight residues on an actual adapted ambient chart

The ordinary ambient coframe determines the individual factors of the
regular lattice in the localized logarithmic basis. The graded
coefficient rings are consequently the coordinate-stratum rings. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A) (u : J → Sˣ)
variable (hr : ∀ i, algebraMap A S (r i) = (u i:S)) (hdt : ∀ i, b (normal i) = D K A (r i))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r
include hr

private theorem coefficient_regular (i : Fin d) (x : Ω[S⁄K]) (hx : x∈regularOne (A:=A)) :
    ∃ a:A, algebraMap A S (t i*a)=(B).coord i x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    exact ⟨_,(frameDerivative_chart p normal b r u hr i a).symm⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨a+c,by rw [mul_add,map_add,map_add,ha,hc]⟩
  | smul a x _ hx =>
    obtain ⟨c,hc⟩ := hx
    refine ⟨a*c,?_⟩
    rw [← IsScalarTower.algebraMap_smul S a x,map_smul,smul_eq_mul,← hc,← map_mul]
    congr 1
    ring

include hdt
private theorem coefficient_log (i : Fin d) (x : Ω[S⁄K]) (hx : x∈logOne (A:=A) u) :
    ∃ a:A, algebraMap A S a=(B).coord i x := by
  apply logOne_coefficients B u _ _ i x hx
  · exact fun j a => ⟨_,(frameDerivative_chart p normal b r u hr j a).symm⟩
  · intro i j
    rw [← logBasis_normal p normal b r u hr hdt,Module.Basis.coord_apply,Module.Basis.repr_self]
    by_cases h : normal j=i
    · subst i
      exact ⟨1,by simp⟩
    · exact ⟨0,by simp [h]⟩

private theorem basis_log (i : Fin d) : B i∈logOne (A:=A) u := by
  by_cases h : ∃ j, normal j=i
  · obtain ⟨j,rfl⟩ := h
    rw [logBasis_normal p normal b r u hr hdt]
    exact (le_sup_right : _ ≤ logOne (K:=K) (A:=A) u) (Submodule.subset_span ⟨j,rfl⟩)
  · rw [logBasis_other p normal b u i h]
    exact (le_sup_left : regularOne (K:=K) (A:=A) (S:=S) ≤ logOne (A:=A) u)
      (CartierLogLocalization.map_form_regular _)

private theorem basis_regular (i : Fin d) : algebraMap A S (t i) • B i∈regularOne (A:=A) := by
  by_cases h : ∃ j, normal j=i
  · obtain ⟨j,rfl⟩ := h
    rw [chartFactor_normal,hr,logBasis_normal p normal b r u hr hdt,dlog,← mul_smul,(u j).mul_inv,one_smul]
    exact Submodule.subset_span ⟨r j,congrArg (D K S) (hr j)⟩
  · rw [chartFactor_other normal r i h,map_one,one_smul,logBasis_other p normal b u i h]
    exact CartierLogLocalization.map_form_regular _

/-- All actual intrinsic weights in the ambient chart are determined by
the squarefree coefficient ideals of its specified normal equations. -/
theorem weight_eq_coefficient_ideals (n w : ℕ) : weight (A:=A) u n w = exteriorLattice B t n w :=
  weight_eq_exteriorLattice B u t (coefficient_log p normal b r u hr hdt) (coefficient_regular p normal b r u hr)
    (basis_log p normal b r u hr hdt) (basis_regular p normal b r u hr hdt) n w

/-- The first, algebraic step of Poincaré residue on an adapted crossing:
the true successive quotient in every weight is a product of the
coordinate rings of the corresponding intersections, indexed by the
differential basis wedges and their surviving logarithmic positions. -/
def residueCoordinates (hinj : Function.Injective (algebraMap A S)) (n w : ℕ)
    (ht : ∀ s : Fin n ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1)) :
    ExteriorGrade (K:=K) A u n w ≃ₗ[A]
      ((s : Fin n ↪o Fin d) → (T : Stratum (Finset.univ : Finset (Fin n)) (w+1)) → A ⧸ faceIdeal (fun j => t (s j)) T.1) :=
  exteriorResidueEquiv B u t (coefficient_log p normal b r u hr hdt) (coefficient_regular p normal b r u hr)
    (basis_log p normal b r u hr hdt) (basis_regular p normal b r u hr hdt) hinj n w ht
/-- Compute the chart residue on the class of an actual form with a
specified coefficient lift. -/
theorem residueCoordinates_class (hinj : Function.Injective (algebraMap A S)) (n w : ℕ)
    (ht : ∀ s : Fin n ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (x : weight (K:=K) (A:=A) u n (w+1))
    (c : (s : Fin n ↪o Fin d) → Stratum (Finset.univ : Finset (Fin n)) (w+1) → A)
    (hc : ∀s,formCoordinates B n x.1 s=algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (c s))) :
    residueCoordinates p normal b r u hr hdt hinj n w ht (Submodule.Quotient.mk x) =
      fun s T => Ideal.Quotient.mk (faceIdeal (fun j => t (s j)) T.1) (c s T) :=
  exteriorResidueEquiv_class B u t (coefficient_log p normal b r u hr hdt) (coefficient_regular p normal b r u hr)
    (basis_log p normal b r u hr hdt) (basis_regular p normal b r u hr hdt) hinj n w ht x c hc

/-- Every class on the actual crossing has squarefree coefficient lifts. -/
theorem residue_representative (hinj : Function.Injective (algebraMap A S)) (n w : ℕ)
    (ht : ∀ s : Fin n ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (α : ExteriorGrade (K:=K) A u n w) :
    ∃ (x : weight (K:=K) (A:=A) u n (w+1))
      (c : (s : Fin n ↪o Fin d) → Stratum (Finset.univ : Finset (Fin n)) (w+1) → A),
      α=Submodule.Quotient.mk x ∧ ∀ s,formCoordinates B n x.1 s =
        algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (c s)) :=
  exteriorGrade_representative B u t (coefficient_log p normal b r u hr hdt) (coefficient_regular p normal b r u hr)
    (basis_log p normal b r u hr hdt) (basis_regular p normal b r u hr hdt) hinj n w ht α

end
end BinomialPowerSums.CartierCrossing
