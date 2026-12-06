import BinomialPowerSums.SplitExteriorPullback
import BinomialPowerSums.LogBoundaryEquations

/-! # Pole-weight modules under restriction to a chart

Consider a commutative square from a chart A and its open complement S
to another chart B and its complement T. Restriction of Kähler exterior
forms preserves the number of logarithmic factors. The conclusion also
holds if the restricted boundary equations are changed by units of B.
-/

namespace BinomialPowerSums.LogBoundary

noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {K A B S T I : Type*} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T]
  [Algebra A B] [Algebra A S] [Algebra A T] [Algebra B T] [IsScalarTower A B T] [IsScalarTower A S T]
  [Algebra K A] [Algebra K B] [IsScalarTower K A S] [IsScalarTower K B T]

/-- The image on the complement of a logarithmic derivative is the
logarithmic derivative of the restricted unit. -/
theorem map_dlog (u : Sˣ) :
    map K K S T (dlog (K:=K) u) = dlog (Units.map (algebraMap S T).toMonoidHom u) := by
  rw [dlog, map_smul, map_D, dlog]
  exact (IsScalarTower.algebraMap_smul T (↑u⁻¹ : S) _).symm

/-- Chart-regular differentials remain regular on the restricted chart. -/
theorem pullback_regularOne {x : Ω[S⁄K]} (hx : x ∈ regularOne (A:=A) (K:=K)) :
    map K K S T x ∈ regularOne (A:=B) := by
  let F := (map K K S T).restrictScalars A
  have h : regularOne (K:=K) (A:=A) (S:=S) ≤
      ((regularOne (K:=K) (A:=B) (S:=T)).restrictScalars A).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change map K K S T (D K S (algebraMap A S a)) ∈ regularOne (A:=B)
    rw [map_D, ← IsScalarTower.algebraMap_apply A S T, IsScalarTower.algebraMap_apply A B T]
    exact Submodule.subset_span ⟨algebraMap A B a,rfl⟩
  exact h hx

/-- Pullback takes regular and logarithmic generators into their corresponding
modules on the restricted chart. -/
theorem pullback_logOne (v : I → Sˣ) {x : Ω[S⁄K]} (hx : x ∈ logOne (A:=A) v) :
    map K K S T x ∈ logOne (A:=B) (fun i => Units.map (algebraMap S T).toMonoidHom (v i)) := by
  let F := (map K K S T).restrictScalars A
  let N := logOne (A:=B) (K:=K) (fun i => Units.map (algebraMap S T).toMonoidHom (v i))
  have h : logOne (A:=A) (K:=K) v ≤ (N.restrictScalars A).comap F := by
    apply sup_le
    · intro a ha
      change map K K S T a ∈ N
      exact (le_sup_left : regularOne (A:=B) (K:=K) (S:=T) ≤ N)
        (pullback_regularOne (K:=K) (A:=A) (B:=B) (S:=S) (T:=T) ha)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change map K K S T (dlog (v i)) ∈ N
      rw [map_dlog]
      exact (le_sup_right : _ ≤ N) (Submodule.subset_span ⟨i,rfl⟩)
  exact h hx

/-- The canonical exterior pullback preserves every level of the logarithmic
pole-weight filtration, over an arbitrary chart restriction square. -/
theorem exteriorPullback_weight (v : I → Sˣ) (n w : ℕ) {x : ⋀[S]^n Ω[S⁄K]}
    (hx : x ∈ weight (A:=A) v n w) :
    exteriorPullback K S T n x ∈ weight (A:=B) (fun i => Units.map (algebraMap S T).toMonoidHom (v i)) n w := by
  let F := (exteriorPullback K S T n).restrictScalars A
  let N := weight (A:=B) (K:=K) (fun i => Units.map (algebraMap S T).toMonoidHom (v i)) n w
  have h : weight (A:=A) (K:=K) v n w ≤ (N.restrictScalars A).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
    change exteriorPullback K S T n (exteriorPower.ιMulti S n a) ∈ N
    rw [exteriorPullback_wedge]
    exact Submodule.subset_span ⟨_,J,hJ,fun i hi => pullback_logOne (K:=K) (A:=A) (B:=B) (S:=S) (T:=T) v (hl i hi),
      fun i hi => pullback_regularOne (K:=K) (A:=A) (B:=B) (S:=S) (T:=T) (hr i hi),rfl⟩
  exact h hx

/-- Restricting the chart and then choosing any unit multiples of the
restricted boundary equations gives the same filtered pullback. -/
theorem exteriorPullback_weight_unit_change (v : I → Sˣ) (u : I → Bˣ) (n w : ℕ)
    {x : ⋀[S]^n Ω[S⁄K]} (hx : x ∈ weight (A:=A) v n w) :
    exteriorPullback K S T n x ∈ weight (A:=B)
      (fun i => Units.map (algebraMap B T).toMonoidHom (u i) *
        Units.map (algebraMap S T).toMonoidHom (v i)) n w := by
  rw [weight_change]
  exact exteriorPullback_weight v n w hx

end
end BinomialPowerSums.LogBoundary
