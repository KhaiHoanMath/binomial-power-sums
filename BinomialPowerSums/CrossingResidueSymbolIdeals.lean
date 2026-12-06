import BinomialPowerSums.CrossingResidueSymbol
import BinomialPowerSums.UniversalDeRhamSheaf

/-! # Residue symbols depend on the Cartier ideals
Equality of the restricted principal ideals on an overlap suffices to
compare logarithmic symbols, even when the chart rings have zero divisors. -/
namespace BinomialPowerSums.LogBoundary.ResidueSymbol
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
noncomputable section
universe u

/-- Two equations generating the same Cartier ideal differ by a unit. -/
theorem unit_of_equal_cartier_ideals {B : Type*} [CommRing B] (x y : B)
    (hy : IsLeftRegular y) (e : Ideal.span {x} = Ideal.span {y}) : ∃ a : Bˣ, x=(a:B)*y := by
  obtain ⟨c,hc⟩ : y ∣ x := Ideal.mem_span_singleton.mp (e ▸ Ideal.mem_span_singleton_self x)
  obtain ⟨d,hd⟩ : x ∣ y := Ideal.mem_span_singleton.mp (e.symm ▸ Ideal.mem_span_singleton_self y)
  have h : c*d=1 := hy (calc
    y*(c*d)=(y*c)*d := (mul_assoc _ _ _).symm
    _ = x*d := by rw [← hc]
    _ = y := hd.symm
    _ = y*1 := (mul_one y).symm)
  exact ⟨⟨c,d,h,(mul_comm d c).trans h⟩,hc.trans (mul_comm _ _)⟩

section Towers
variable {K A B S T I J : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra K A] [Algebra K B] [Algebra K S] [Algebra K T] [Algebra A S] [Algebra B T]
  [Algebra A B] [Algebra S T] [Algebra A T] [IsScalarTower K A S] [IsScalarTower K B T]
  [IsScalarTower K A B] [IsScalarTower K S T] [IsScalarTower A B T] [IsScalarTower A S T]
  {p q : ℕ}

/-- The overlap formula needs only equality of the restricted Cartier
ideals. Unit rescalings and the induced identity in graded weight follow. -/
theorem pullback_of_ideal_eq (r : I → A) (t : J → B) (v : I → Sˣ) (v' : J → Tˣ)
    (σ : Fin p → I) (τ : Fin p → J) (η : Fin q → Ω[A⁄K])
    (hr : ∀ i, algebraMap A S (r i)=(v i:S)) (ht : ∀ j, algebraMap B T (t j)=(v' j:T))
    (reg : ∀ l, IsLeftRegular (t (τ l)))
    (same : ∀ l, Ideal.span {algebraMap A B (r (σ l))} = Ideal.span {t (τ l)}) :
    exteriorPullback K S T (p+q) (symbol v σ η) -
      symbol v' τ (fun j => KaehlerDifferential.map K K A B (η j)) ∈ weight (A:=B) v' (p+q) (p-1) := by
  choose a ha using fun l => unit_of_equal_cartier_ideals _ _ (reg l) (same l)
  apply pullback v v' σ τ a _ η
  intro l
  apply Units.ext
  change algebraMap S T (v (σ l):S) = algebraMap B T (a l:B) * (v' (τ l):T)
  rw [← hr,← ht,← map_mul,← ha,← IsScalarTower.algebraMap_apply A S T,← IsScalarTower.algebraMap_apply A B T]

end Towers

section ChartMaps
variable {K A B S T I J : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra K A] [Algebra K B] [Algebra K S] [Algebra K T] [Algebra A S] [Algebra B T]
  [IsScalarTower K A S] [IsScalarTower K B T] {p q : ℕ}

/-- Pullback of ordinary one-forms determined by a chart homomorphism. -/
def pullOne (f : A →ₐ[K] B) : Ω[A⁄K] →ₗ[K] Ω[B⁄K] := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k => (f.commutes k).symm)
  exact (KaehlerDifferential.map K K A B).restrictScalars K

/-- The coordinate-independent symbol on the actual homomorphisms of an
affine chart square, expressed using the functor of exterior forms. -/
theorem pullForm_of_ideal_eq (f : A →ₐ[K] B) (g : S →ₐ[K] T)
    (comm : ∀ a, g (algebraMap A S a) = algebraMap B T (f a))
    (r : I → A) (t : J → B) (v : I → Sˣ) (v' : J → Tˣ)
    (σ : Fin p → I) (τ : Fin p → J) (η : Fin q → Ω[A⁄K])
    (hr : ∀ i, algebraMap A S (r i)=(v i:S)) (ht : ∀ j, algebraMap B T (t j)=(v' j:T))
    (reg : ∀ l, IsLeftRegular (t (τ l)))
    (same : ∀ l, Ideal.span {f (r (σ l))} = Ideal.span {t (τ l)}) :
    UniversalExterior.pullForm g (p+q) (symbol v σ η) -
      symbol v' τ (fun j => pullOne f (η j)) ∈ weight (A:=B) v' (p+q) (p-1) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := ((algebraMap B T).comp f.toRingHom).toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k => (f.commutes k).symm)
  let : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq (fun k => (g.commutes k).symm)
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (comm a).symm)
  exact pullback_of_ideal_eq r t v v' σ τ η hr ht reg same

end ChartMaps

end
end BinomialPowerSums.LogBoundary.ResidueSymbol
