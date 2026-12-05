import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Connections on spectral sequences of vector spaces

Mathlib's homology of a module complex is canonically the quotient of the
kernel of the outgoing differential by the range of the incoming one.
Consequently a module-valued spectral sequence supplies all the linear
isomorphisms needed for differential dévissage. The remaining requirements
are horizontality of its differentials and of these canonical page maps.
-/

namespace BinomialPowerSums.PeriodSubquotient
open CategoryTheory

universe u v w
variable {K : Type u} [Field K]

noncomputable section

/-- The concrete cycles modulo boundaries used by the induced connection
are canonically the homology object of the short complex in ModuleCat. -/
def shortComplexCohomologyEquiv (S : ShortComplex (ModuleCat.{v} K)) :
    ((LinearMap.ker S.g.hom) ⧸ boundariesInCycles S.f.hom S.g.hom) ≃ₗ[K] S.homology := by
  have h : boundariesInCycles S.f.hom S.g.hom = LinearMap.range S.moduleCatToCycles := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  exact (Submodule.quotEquivOfEq _ _ h).trans S.moduleCatHomologyIso.symm.toLinearEquiv

variable {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}
variable (E : SpectralSequence (ModuleCat.{v} K) c r₀)

/-- Reindex from the initial page of a Mathlib spectral sequence. -/
abbrev spectralPage (r : ℕ) := E.page (r₀ + r) (by omega)

/-- The page comparison is obtained from Mathlib's own homology and specified
canonical transition isomorphism. -/
def spectralPageComparison (r : ℕ) (i : I) :
    (LinearMap.ker ((spectralPage E r).sc i).g.hom ⧸
      boundariesInCycles ((spectralPage E r).sc i).f.hom ((spectralPage E r).sc i).g.hom) ≃ₗ[K]
      ((spectralPage E (r+1)).X i) :=
  (shortComplexCohomologyEquiv ((spectralPage E r).sc i)).trans
    (E.iso (r₀+r) (r₀+(r+1 : ℕ)) i (by omega) (by omega)).toLinearEquiv

variable [Differential K]
variable (D : ∀ r i, Connection K ((spectralPage E r).X i))
variable (hd : ∀ r i j, (D r i).Horizontal (D r j) ((spectralPage E r).d i j).hom)

/-- A spectral sequence of vector spaces equipped with horizontal differentials
and horizontal canonical page maps satisfies the differential page axioms.
No additional comparison isomorphisms are chosen. -/
def horizontalPagesOfSpectralSequence
    (hc : ∀ r i, (cohomologyConnection _ _ _ _ _
      (hd r ((c (r₀+r)).prev i) i) (hd r i ((c (r₀+r)).next i))).Horizontal
      (D (r+1) i) (spectralPageComparison E r i).toLinearMap) : HorizontalPages K I where
  term r i := (spectralPage E r).X i
  connection := D
  prev r := (c (r₀+r)).prev
  next r := (c (r₀+r)).next
  arrow r i j := ((spectralPage E r).d i j).hom
  horizontal := hd
  complex r i := congrArg ModuleCat.Hom.hom ((spectralPage E r).d_comp_d _ i _)
  comparison := spectralPageComparison E
  comparison_horizontal := hc

/-- For a Mathlib spectral sequence with the indicated horizontal structures,
a finite abutment filtration whose layers are horizontally isomorphic to
stabilized page terms inherits every Serre property of the initial page. -/
theorem spectralSequence_filtered_abutment
    (hc : ∀ r i, (cohomologyConnection _ _ _ _ _
      (hd r ((c (r₀+r)).prev i) i) (hd r i ((c (r₀+r)).next i))).Horizontal
      (D (r+1) i) (spectralPageComparison E r i).toLinearMap)
    {P : DifferentialProperty.{u,v} K} (hP : SerreClosed P) (hfirst : ∀ i, P (D 0 i))
    {M : Type v} [AddCommGroup M] [Module K M] (DM : Connection K M)
    (F : ℕ → Submodule K M) (hinc : Monotone F) (hF : ∀ k, DM.Stable (F k)) (n : ℕ)
    (hstart : F 0 = ⊥) (hstop : F n = ⊤)
    (hgraded : ∀ k < n, ∃ (r : ℕ) (i : I)
      (e : ((spectralPage E r).X i) ≃ₗ[K] filtrationLayer (F k) (F (k+1))),
      (D r i).Horizontal (layerConnection DM _ _ (hF k) (hF (k+1))) e.toLinearMap) :
    P DM :=
  (horizontalPagesOfSpectralSequence E D hd hc).property_on_abutment hP hfirst
    DM F hinc hF n hstart hstop hgraded

end
end BinomialPowerSums.PeriodSubquotient
