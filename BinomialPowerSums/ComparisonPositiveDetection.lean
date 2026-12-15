import BinomialPowerSums.ComparisonPositiveDual
import BinomialPowerSums.ComparisonPositiveRepresentatives

/-! # The scalar obstruction in an arbitrary ambient connection

Only the simple constituent must have finite rank. A single functional
and a finite list of vectors of the ambient connection witness the full
range of denominators. They can be fixed before choosing the prime.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b j r n : ℕ} {P : ℕ → ℕ}

open AffineComparison DifferentialBound DifferentialEquation HarmonicPeriods
  SeedSharp SeedPropagation

/-- For each b < q the same family has Taylor coefficients at order
(b+1)p with a p-denominator exceeding p^b. -/
def Detects (D : Connection QK V) (g : Module.Dual QK V) (q : ℕ) : Prop :=
  ∃ s : Finset V, ∀ᶠ p in atTop, Nat.Prime p → ∀ b < q, ∃ x ∈ s,
    ¬ Good p (baseMap (g (p^b • taylor D x ((b+1)*p))))

theorem detects_of_cost (B : Module.Basis ι QK V) (hs : D.Simple)
    {g : Module.Dual QK V} (hg : g ≠ 0)
    (hc : ∀ᶠ p in atTop, ∀ hp : Nat.Prime p, letI : Fact p.Prime := ⟨hp⟩;
      ∀ b : ℕ, 0 < b → b < r-1 → TaylorCost D B p b) :
    Detects D g (r-2) := by
  obtain ⟨s,ht⟩ := single_observation B hs hg
  refine ⟨s,?_⟩
  filter_upwards [ht,hc] with p ht hc hp b hb
  let : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have hm : b+1 ≤ b := (hc hp (b+1) (by omega) (by omega)).2 (ht hp _ _ h)
  omega

theorem Detects.ambient {W : Type} [AddCommGroup W] [Module QK W]
    {G : Connection QK W} {g : Module.Dual QK W} {q : ℕ} (h : Detects G g q)
    (hsub : G.IsSubquotientOf D) : ∃ f : Module.Dual QK V, Detects D f q := by
  classical
  obtain ⟨S,hS,π,hπ,hsur⟩ := hsub
  obtain ⟨u,hu⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have he (v : S) : u (S.subtype v) = v := DFunLike.congr_fun hu v
  have hs : (D.restrict S hS).Horizontal D S.subtype := fun _ => rfl
  choose w hw using hsur
  obtain ⟨s,ht⟩ := h
  refine ⟨(g.comp π).comp u,s.image (S.subtype ∘ w),?_⟩
  filter_upwards [ht] with p ht hp b hb
  obtain ⟨x,hx,hbad⟩ := ht hp b hb
  refine ⟨_,Finset.mem_image_of_mem _ hx,?_⟩
  simpa only [Function.comp_apply,LinearMap.comp_apply,map_nsmul,
    ← taylor_horizontal hs,he,taylor_horizontal hπ,hw] using hbad

variable {u : ℕ → ℚ} {M : Fin (n+1) → QK}
    (hr : 2 ≤ r)
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} n)
    (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last n) ≠ 0)

include hr hu hμ hM hl

theorem seed_detects
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D) :
    ∃ f : Module.Dual QK V, Detects D f (r-2) := by
  let W := (ℕ →₀ QK) ⧸ (differentialRightProduct (differentialCoefficients M)).range
  let G := scalarOperatorConnection (differentialCoefficients M)
  have hs : G.Simple := by
    apply minimal_operator_simple hμ _ hM hl
    rcases Set.mem_insert_iff.mp hu with rfl|h
    · exact ordinary_simple r hr
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact alternating_simple r hr
  have hn : 0 < n := by
    rcases Set.mem_insert_iff.mp hu with rfl|h
    · have he := hμ.unique (ordinary_least r hr)
      have : 8 ≤ (r+1)^2 := by nlinarith
      omega
    · obtain rfl := Set.mem_singleton_iff.mp h
      have he := hμ.unique (alternating_least r hr)
      have : 4 ≤ r^2 := by nlinarith
      omega
  have hm : 0 < Module.finrank QK W := hn.trans_eq (finrank_minimalOperatorQuotient hμ hM hl).symm
  let := Module.finite_of_finrank_pos hm
  let := hs.1
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero QK hv
  have hg' : g ≠ 0 := fun h => hg (by rw [h]; rfl)
  have he : G.IsSubquotientOf G := Connection.IsSubquotientOf.refl _
  exact (detects_of_cost (Module.finBasis QK W) hs hg'
    (seed_taylor_cost_all hr hu hμ hM hl he _)).ambient hsub


end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
