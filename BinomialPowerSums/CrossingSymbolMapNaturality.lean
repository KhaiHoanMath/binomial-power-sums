import BinomialPowerSums.CrossingSymbolMap
import BinomialPowerSums.CrossingResidueSymbol
import BinomialPowerSums.CrossingExteriorGrade

/-! # Naturality of the residue symbol for arbitrary regular forms -/
namespace BinomialPowerSums.LogBoundary.ResidueSymbol
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent CrossingResidue
open scoped Classical ExteriorAlgebra
universe v
variable {K A S I : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {p q : ℕ}

theorem formSymbol_mem (u : I→Sˣ) (σ : Fin p→I) (η : ⋀[A]^q Ω[A⁄K]) :
    formSymbol u σ q η ∈ weight (K:=K) (A:=A) u (p+q) p := by
  have h := (exteriorPower.ιMulti_span A q Ω[A⁄K]).ge (show η∈⊤ from trivial)
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z,rfl⟩ := hv
    rw [formSymbol_wedge]
    exact symbol_mem u σ z
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- The actual map from regular exterior forms to the positive
graded piece, with all normal factors placed first. -/
def gradedSymbol (u : I→Sˣ) (σ : Fin (p+1)→I) (q : ℕ) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[A] ExteriorGrade (K:=K) A u (p+1+q) p :=
  ((weight (K:=K) (A:=A) u (p+1+q) p).comap (weight (K:=K) (A:=A) u (p+1+q) (p+1)).subtype).mkQ.comp
    ((formSymbol u σ q).codRestrict _ (formSymbol_mem u σ))

variable {B T J : Type v} [CommRing B] [CommRing T] [Algebra K B] [Algebra K T]
  [Algebra S T] [Algebra A B] [Algebra A T] [Algebra B T] [IsScalarTower K B T]
  [IsScalarTower K S T] [IsScalarTower K A B] [IsScalarTower A B T] [IsScalarTower A S T]

/-- Naturality modulo lower weight holds for every genuine regular
q-form along the chart map. -/
theorem formSymbol_pullback (u : I→Sˣ) (u' : J→Tˣ) (σ : Fin p→I) (τ : Fin p→J)
    (a : Fin p→Bˣ) (ha : ∀ i,Units.map (algebraMap S T).toMonoidHom (u (σ i))=
      Units.map (algebraMap B T).toMonoidHom (a i)*u' (τ i)) (η : ⋀[A]^q Ω[A⁄K]) :
    exteriorPullback K S T (p+q) (formSymbol u σ q η) -
      formSymbol u' τ q (exteriorPullback K A B q η) ∈ weight (K:=K) (A:=B) u' (p+q) (p-1) := by
  have h := (exteriorPower.ιMulti_span A q Ω[A⁄K]).ge (show η∈⊤ from trivial)
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z,rfl⟩ := hv
    rw [formSymbol_wedge,exteriorPullback_wedge,formSymbol_wedge]
    exact pullback u u' σ τ a ha z
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    simp only [map_smul,LinearMap.map_smul_of_tower]
    rw [← smul_sub,← IsScalarTower.algebraMap_smul B c]
    exact Submodule.smul_mem _ _ hx

end
end BinomialPowerSums.LogBoundary.ResidueSymbol
