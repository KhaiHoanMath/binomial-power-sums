import BinomialPowerSums.CompanionJetsBasis
import BinomialPowerSums.CompanionJetsRepresentatives
import BinomialPowerSums.EtaleDerivations

/-! # The remaining relative degree criterion for the two families

Once the relative transcendence degrees in §12 have been calculated, the
jet basis and the independence of every choice of rational representatives
follow in the field of formal complex Laurent expansions. The hypothesis
`DegreeSteps` records those degrees only. It has no assertion about which
derivatives to use as a basis.
-/

namespace BinomialPowerSums.CompanionJets

open Set RelativePeriodAlgebra
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

local instance : IsScalarTower ℤ (PowerSeries ℂ) (LaurentSeries ℂ) where
  smul_assoc z x y := by
    rw [Algebra.smul_def, Algebra.smul_def x, map_zsmul, smul_mul_assoc]

local instance : CharZero (LaurentSeries ℂ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective

local instance : Algebra.FormallyEtale (PowerSeries ℂ) (LaurentSeries ℂ) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (PowerSeries ℂ))

/-- Extension of power series differentiation by the quotient rule. -/
def laurentD : Derivation ℤ (LaurentSeries ℂ) (LaurentSeries ℂ) :=
  liftEtale (LaurentSeries ℂ) ((PowerSeries.derivative ℂ).restrictScalars ℤ)

theorem laurentD_jet (u : ℕ → ℚ) (i : ℕ) : laurentD (jet u i) = jet u (i+1) := by
  unfold jet
  rw [Function.iterate_succ_apply']
  exact liftEtale_algebraMap (LaurentSeries ℂ) ((PowerSeries.derivative ℂ).restrictScalars ℤ) _

private theorem laurentD_poly (p : Polynomial ℂ) :
    laurentD (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap _ _ p)) =
      algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap _ _ p.derivative) := by
  change laurentD ((p : RatFunc ℂ) : LaurentSeries ℂ) =
    ((p.derivative : RatFunc ℂ) : LaurentSeries ℂ)
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, ← PowerSeries.derivative_coe]
  exact liftEtale_algebraMap (LaurentSeries ℂ) ((PowerSeries.derivative ℂ).restrictScalars ℤ) _

theorem stable_ratfunc : StableBase (RatFunc ℂ) laurentD := by
  intro a
  induction a using RatFunc.induction_on with
  | f p q _ =>
    let c := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    refine ⟨(c q)⁻¹ ^ 2 * (c q * c p.derivative - c p * c q.derivative), ?_⟩
    rw [map_div₀, Derivation.leibniz_div, laurentD_poly, laurentD_poly]
    simp only [smul_eq_mul, map_mul, map_inv₀, map_pow, map_sub, c]

abbrev CompanionIndex (t : Set Label) := Σ f : t, Fin f.val.width

def derivatives {t : Set Label} (i : CompanionIndex t) : ℕ → LaurentSeries ℂ :=
  jet (i.1.val.companion i.2)

def jetLength {t : Set Label} (i : CompanionIndex t) : ℕ := i.1.val.depth i.2

/-- Each finite selection admits an ordering of the companions in which
adjoining the successive differential fields raises transcendence degree
by the prescribed amounts. -/
def DegreeSteps : Prop :=
  ∀ t : Set Label, t.Finite → ∃ ord : CompanionIndex t → ℕ, Function.Injective ord ∧
    Increments (RatFunc ℂ) derivatives ord jetLength

theorem DegreeSteps.transcendence_basis (h : DegreeSteps) (t : Set Label) (ht : t.Finite) :
    IsTranscendenceBasis (RatFunc ℂ)
      (initialTuple (RatFunc ℂ) (derivatives (t := t)) jetLength) := by
  let := ht.fintype
  obtain ⟨ord, hinj, hs⟩ := h t ht
  exact hs.basis laurentD hinj stable_ratfunc (fun i k ↦ laurentD_jet _ k)

theorem DegreeSteps.finite_jets (h : DegreeSteps) : FiniteJetIndependence := by
  intro t ht
  obtain ⟨ord, hinj, hs⟩ := h t ht
  have hi := hs.independent laurentD hinj stable_ratfunc (fun i k ↦ laurentD_jet _ k)
  let e (z : Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j)) :
      Σ i : CompanionIndex t, Fin (jetLength i) := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  refine hi.comp e ?_
  intro i j he
  exact congrArg (fun z : Σ i : CompanionIndex t, Fin (jetLength i) ↦
    (⟨z.1.1, z.1.2, z.2⟩ : Σ f : t, Σ k : Fin f.val.width, Fin (f.val.depth k))) he

theorem DegreeSteps.all_bases (h : DegreeSteps)
    (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ f.solutions)
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ f : Label, Fin f.width ↦ series (U i.1 i.2)) :=
  all_bases_of_finite_jets h.finite_jets B U hU

end
end BinomialPowerSums.CompanionJets
