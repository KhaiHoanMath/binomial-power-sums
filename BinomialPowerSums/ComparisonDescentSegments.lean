import BinomialPowerSums.ComparisonDescentEmpty
import BinomialPowerSums.DerivedMayerVietoris
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# A horizontal Mayer–Vietoris criterion for standard smooth descent

Only the maps adjacent to degree d+1 of a union are needed. One open
is always a standard smooth chart. The comparison below is an explicit
hypothesis about the connections on the four actual hypercohomology groups.
It is stronger than the existence of the underlying derived triangle.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V}
  {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}

/-- One horizontal exact segment, for a chart added to an open subscheme. -/
def HorizontalSegment (p : X ⟶ Spec (.of K)) [Smooth p] (d : ℕ) : Prop :=
  ∀ (C : Chart p) (U : X.Opens) (Y : Scheme.{0}) (w : Y ⟶ X) [IsOpenImmersion w],
    w.opensRange = C.j.opensRange ⊔ U →
      ∃ (δ : Coh ((C.j.opensRange ⊓ U).ι ≫ p) d →ₗ[K] Coh (w ≫ p) (d+1 : ℕ))
        (a : Coh (w ≫ p) (d+1 : ℕ) →ₗ[K] (Coh (C.j ≫ p) (d+1 : ℕ) ×
          Coh (U.ι ≫ p) (d+1 : ℕ))),
      (gaussManinConnection ((C.j.opensRange ⊓ U).ι ≫ p) d).Horizontal
        (gaussManinConnection (w ≫ p) (d+1 : ℕ)) δ ∧
      (gaussManinConnection (w ≫ p) (d+1 : ℕ)).Horizontal
        ((gaussManinConnection (C.j ≫ p) (d+1 : ℕ)).prod
          (gaussManinConnection (U.ι ≫ p) (d+1 : ℕ))) a ∧
      LinearMap.range δ = LinearMap.ker a

def HorizontalBelow (q : ℕ) :=
  ∀ d : ℕ, d+1 < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of K))
    [Smooth p] [IsSeparated p] [QuasiCompact p], HorizontalSegment p d

variable [Smooth p] [IsSeparated p] [QuasiCompact p]

private theorem chart_or_lower {d : ℕ} (hm : HorizontalSegment p d)
    (hG : G.Simple) (h : G.IsSubquotientOf (gaussManinConnection p (d+1 : ℕ))) :
    ChartOccurrence G (d+1 : ℕ) ∨ SmoothDegree d G := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨I,_,C,hC⟩ := finite_charts p
  let W (s : Finset I) := s.sup fun i => (C i).j.opensRange
  have step (s : Finset I) : ∀ {Y : Scheme.{0}} (w : Y ⟶ X) [IsOpenImmersion w],
      w.opensRange = W s → G.IsSubquotientOf (gaussManinConnection (w ≫ p) (d+1 : ℕ)) →
      ChartOccurrence G (d+1 : ℕ) ∨ SmoothDegree d G := by
    induction s using Finset.induction_on with
    | empty =>
      intro Y w _ hw hg
      have he : w.opensRange = ⊥ := by simpa [W] using hw
      have : IsEmpty Y := ⟨fun y => by
        have hy : w y ∈ w.opensRange := ⟨y,rfl⟩
        rw [he] at hy
        exact hy⟩
      exact (hG.not_subquotient_subsingleton _
        (ModuleCat.subsingleton_of_isZero (empty_cohomology (w ≫ p) _)) hg).elim
    | @insert i s _ ih =>
      intro Y w _ hw hg
      have he : w.opensRange = (C i).j.opensRange ⊔ W s := by
        simpa only [W,Finset.sup_insert] using hw
      obtain ⟨δ,a,hδ,ha,hx⟩ := hm (C i) (W s) Y w he
      rcases hG.of_exact hg δ a hδ ha hx with h|h
      · let T := (C i).j.opensRange ⊓ W s
        have : NoetherianSpace T := inferInstanceAs (NoetherianSpace (↥(T : Set X)))
        exact .inr ⟨_,T.ι ≫ p,inferInstance,inferInstance,inferInstance,h⟩
      by_cases hc : G.IsSubquotientOf (gaussManinConnection ((C i).j ≫ p) (d+1 : ℕ))
      · exact .inl ((C i).occurrence hc)
      apply ih (W s).ι (Scheme.Opens.opensRange_ι _)
      by_contra hn
      exact hG.exclusion_serreClosed.prod _ _ hc hn h
  have he : Scheme.Hom.opensRange (𝟙 X) = W Finset.univ := by
    trans (⊤ : X.Opens)
    · exact top_unique fun x _ => ⟨x,rfl⟩
    · symm
      apply top_unique
      rw [← hC]
      exact iSup_le fun i => Finset.le_sup (f := fun i => (C i).j.opensRange)
        (Finset.mem_univ i)
  apply step Finset.univ (𝟙 X) he
  have transfer (g : X ⟶ Spec (.of K)) [Smooth g] (he : g = p) :
      G.IsSubquotientOf (gaussManinConnection g (d+1 : ℕ)) := by
    subst g
    exact h
  exact transfer _ (Category.id_comp _)

/-- Conditional reduction of a simple constituent, without a bound on
the rank of the geometric connection or on the number of charts. -/
theorem chart_of_horizontal {q d : ℕ} (hm : HorizontalBelow q) (hd : d < q)
    (hG : G.Simple) (h : SmoothDegree d G) : ∃ k ≤ d, ChartOccurrence G k := by
  induction d with
  | zero =>
    obtain ⟨X,p,_,_,_,h⟩ := h
    exact ⟨0,le_rfl,chart_zero hG h⟩
  | succ d ih =>
    obtain ⟨X,p,_,_,_,h⟩ := h
    rcases chart_or_lower (hm d hd X p) hG h with h|h
    · exact ⟨_,le_rfl,h⟩
    obtain ⟨k,hk,hc⟩ := ih (by omega) h
    exact ⟨k,by omega,hc⟩

end
end BinomialPowerSums.AffineComparison
