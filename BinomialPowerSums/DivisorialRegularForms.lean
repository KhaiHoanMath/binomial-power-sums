import BinomialPowerSums.DivisorialChartLattice
import BinomialPowerSums.AffineExteriorLocalization
import BinomialPowerSums.DivisorialAdapted

/-! # Regular forms in the logarithmic filtration

In every exterior degree, weight zero is the image of the ambient
exterior power. On an adapted chart this map is injective, since its
source is free and the defining equation is a non-zero-divisor.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary UniversalExterior
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

section Ring
variable {A S I : Type u} [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable [Algebra A S] [IsScalarTower K A S]

/-- Weight zero is the image of all regular forms. This description is
valid for any ring homomorphism, with no injectivity assumption. -/
theorem weight_zero_eq_range (u : I → Sˣ) (n : ℕ) :
    weight (K:=K) (A:=A) u n 0 = LinearMap.range (exteriorPullback K A S n) := by
  apply le_antisymm
  · have hg : regularOne (K:=K) (A:=A) (S:=S) ≤ LinearMap.range (KaehlerDifferential.map K K A S) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact ⟨D K A a, map_D K K A S a⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨v, J, hJ, _, hr, rfl⟩
    have h : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
    subst J
    choose b hb using fun i => hg (hr i (Finset.notMem_empty i))
    exact ⟨exteriorPower.ιMulti A n b, by rw [exteriorPullback_wedge]; simp only [hb]⟩
  · apply LinearMap.range_le_iff_comap.mpr
    rw [eq_top_iff, ← exteriorPower.ιMulti_span A n Ω[A⁄K]]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change exteriorPullback K A S n (exteriorPower.ιMulti A n v) ∈ weight u n 0
    rw [exteriorPullback_wedge]
    exact Submodule.subset_span ⟨_, ∅, le_rfl, by simp, fun i _ => CartierLogLocalization.map_form_regular _, rfl⟩

omit [Algebra A S] [IsScalarTower K A S] in
theorem ringWeight_zero (f : A →ₐ[K] S) (n : ℕ) :
    ringWeight f n 0 = LinearMap.range (pullForm f n) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let v : DivisorialFunction A S → Sˣ := divisorialUnit
  exact congrArg (Submodule.restrictScalars K) (weight_zero_eq_range (A:=A) (K:=K) v n)

theorem exteriorPullback_injective {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄K])
    (t : A) (ht : IsLeftRegular t) [IsLocalization.Away t S] (n : ℕ) :
    Function.Injective (exteriorPullback K A S n) := by
  have := isLocalizedModule_exteriorPullback (K:=K) (B:=S) (Submonoid.powers t) n
  intro x y h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalizedModule.exists_of_eq (S:=Submonoid.powers t)
    (f:=exteriorPullback K A S n) h
  change (t^k) • x = (t^k) • y at hk
  apply (formCoordinates b n).injective
  funext s
  have hs := congrArg (fun z => formCoordinates b n z s) hk
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply] at hs
  exact (ht.pow k) hs

omit [Algebra A S] [IsScalarTower K A S] in
private theorem regular_prod (t : I → A) (ht : ∀ i, IsLeftRegular (t i)) (l : List I) :
    IsLeftRegular (l.map t).prod := by
  induction l with
  | nil => exact isRegular_one.left
  | cons i l ih => exact (ht i).mul ih

end Ring

variable {X : Scheme.{u}} {p : X ⟶ Spec (.of K)} {U V : Opens X}

/-- An adapted principal open detects all exterior forms of the ambient chart. -/
theorem Adapted.pullForm_injective (C : Adapted p U V) (n : ℕ) :
    Function.Injective (pullForm (toPuncturedRing p U (op V)) n) := by
  let f := toPuncturedRing p U (op V)
  let A := (SchemeForms.regularAlgebras p).obj (op V)
  let S := (SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let l := (Finset.univ : Finset C.I).toList
  have hall (i : C.I) : i ∈ l := by simp [l]
  have := chartLocalization p U V C.equation C.affine C.cut l (Finset.nodup_toList _) hall
  exact exteriorPullback_injective (S:=S) C.exactCoframe.choose _ (regular_prod C.equation C.regular l) n

end
end BinomialPowerSums.DivisorialLog
