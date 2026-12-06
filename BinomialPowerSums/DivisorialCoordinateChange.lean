import BinomialPowerSums.DivisorialWeightPullback
import BinomialPowerSums.DivisorialRingWeight
import BinomialPowerSums.CartierCrossingQuasiIso

/-! # Changing the two coordinate rings of a logarithmic chart -/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory KaehlerDifferential UniversalExterior LogBoundary ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {K A B S T : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra K A] [Algebra K B] [Algebra K S] [Algebra K T]

/-- A change of both rings which respects restriction to the puncture. -/
structure ChartSquare (f : A →ₐ[K] S) (g : B →ₐ[K] T) where
  onChart : A ≃ₐ[K] B
  onOpen : S ≃ₐ[K] T
  commutes : g.comp onChart.toAlgHom = onOpen.toAlgHom.comp f

variable {f : A →ₐ[K] S} {g : B →ₐ[K] T} (E : ChartSquare f g)

def ChartSquare.symm : ChartSquare g f where
  onChart := E.onChart.symm
  onOpen := E.onOpen.symm
  commutes := by
    ext b
    apply E.onOpen.injective
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply] using
      (AlgHom.congr_fun E.commutes (E.onChart.symm b)).symm

/-- Pullback along the algebra isomorphism of punctures, on actual exterior forms. -/
def ChartSquare.forms (n : ℕ) : (⋀[S]^n Ω[S⁄K]) ≃ₗ[K] (⋀[T]^n Ω[T⁄K]) :=
  ((formFunctor K n).mapIso (CommAlgCat.isoMk E.onOpen)).toLinearEquiv

theorem ChartSquare.map_weight (n w : ℕ) :
    (ringWeight f n w).map (E.forms n).toLinearMap = ringWeight g n w := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ringWeight_pullback f g E.onChart.toAlgHom E.onOpen.toAlgHom E.commutes n w hx
  · intro hy
    refine ⟨(E.forms n).symm y,?_,(E.forms n).apply_symm_apply y⟩
    exact ringWeight_pullback g f E.symm.onChart.toAlgHom E.symm.onOpen.toAlgHom E.symm.commutes n w hy

variable {J : Type u} [Algebra A S] [IsScalarTower K A S] {d : ℕ}

/-- In exterior degree n, allowing n logarithmic factors gives the same
full lattice as allowing the rank of any cotangent coframe. -/
theorem weight_degree_eq_rank (b : Module.Basis (Fin d) S Ω[S⁄K]) (v : J → Sˣ) (n : ℕ) :
    weight (K:=K) (A:=A) v n n = weight v n d := by
  by_cases hn : n≤d
  · apply le_antisymm (weight_mono v n hn)
    apply Submodule.span_mono
    rintro _ ⟨x,F,_,hF,hF',rfl⟩
    exact ⟨x,F,by simpa using F.card_le_univ,hF,hF',rfl⟩
  · have hz (x : ⋀[S]^n Ω[S⁄K]) : x=0 := by
      apply (formCoordinates b n).injective
      funext s
      exact (hn (by simpa using Fintype.card_le_of_injective s s.injective)).elim
    ext x
    simp only [hz x,Submodule.zero_mem]

end
end BinomialPowerSums.DivisorialLog
