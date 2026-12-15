import BinomialPowerSums.JetProductSupport

/-! # The inhomogeneous part of the product theorem -/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

variable {E : Type} [Field E] [Algebra K E] [Differential E]

variable {I : Type} (F : I → IntermediateField K E)
local notation "M" => join F univ

variable {F} {f : I → Label} {φ : L →ₐ[K] E}

theorem stable_join [DifferentialAlgebra K E] (p : ∀ i, LocalData (f i) φ (F i)) :
    ∀ x ∈ M, x′ ∈ M := by
  intro x hx
  apply deriv_adjoin_mem (Differential.deriv : Derivation ℤ E E)
    (fun a => ⟨a′,deriv_algebraMap a⟩) (le_refl (M)) _ hx
  rintro x ⟨i,_,hi⟩
  exact (le_join (A:=F) (mem_univ i)) ((p i).stable x hi)

variable [Algebra ℂ E] [IsScalarTower ℂ K E]

omit [Differential E] in
theorem linear_test {J : Type} [Fintype J] (A : IntermediateField K E) (x : J → E)
    (hx : AlgebraicIndependent A x) (c : J → ℂ) (w : A)
    (he : ∑ j, c j • x j = (w : E)) : c = 0 := by
  let a (j : J) : A := algebraMap K A (algebraMap ℂ K (c j))
  have hv (j : J) : c j • x j = a j • x j := by
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℂ K E]
    rfl
  simp_rw [hv] at he
  have hp : (∑ j, MvPolynomial.C (a j) * MvPolynomial.X j) = MvPolynomial.C w := by
    apply algebraicIndependent_iff_injective_aeval.mp hx
    change (∑ j, a j • x j) = algebraMap A E w at he
    simpa only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Algebra.smul_def] using he
  have hz : w = 0 := by simpa using congrArg MvPolynomial.constantCoeff hp.symm
  rw [hz] at he
  funext j
  have ha := Fintype.linearIndependent_iff.mp hx.linearIndependent a he j
  exact (map_eq_zero_iff _ (algebraMap ℂ K).injective).mp
    ((map_eq_zero_iff _ (algebraMap K A).injective).mp ha)

variable [DifferentialAlgebra K E] [Fintype I]

theorem IndependentActions.high_jets
    (hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c)
    (h : IndependentActions F) (p : ∀ i, LocalData (f i) φ (F i)) :
    AlgebraicIndependent (M)
      (fun z : Σ i, High (f i) => φ (high (f z.1) z.2)) := by
  let : Differential (M) := PeriodSubquotient.Connection.restrictedDifferential (M) (stable_join p)
  let : DifferentialAlgebra (M) E := ⟨fun _ => rfl⟩
  let : CharZero (M) := charZero_of_injective_algebraMap (algebraMap K (M)).injective
  have d : DifferentialFactors (inside F) (supportedAt F) := by
    refine ⟨h.separated p,complete F,?_,?_⟩
    · intro i g hg z
      exact Subtype.ext (hg.1 z z′ rfl)
    · intro x hx
      obtain ⟨c,hc'⟩ := (hc (x : E)).mp (congrArg Subtype.val hx)
      exact ⟨algebraMap ℂ K c,Subtype.ext (hc'.trans (IsScalarTower.algebraMap_apply ℂ K E c))⟩
  choose y a g hi hm hd hg hn using fun i => (p i).primitives
  have hh : AlgebraicIndependent (M) (fun z : Σ i, High (f i) => y z.1 z.2) := by
    apply d.independent_primitives hc y (fun i j => inc F i (a i j)) hd
    · intro i j
      exact (inside_range F _ _).mpr ⟨_,rfl⟩
    · intro i
      obtain ⟨τ,hτ,ht⟩ := h i (g i) (hg i)
      exact ⟨τ,⟨hτ,g i,ht⟩,fun j => by rw [ht.1,hn,map_neg]⟩
    · rintro i c ⟨w,hw,he⟩
      obtain ⟨z,rfl⟩ := (inside_range F _ _).mp hw
      exact linear_test (F i) _ (hi i) c z he
  apply independent_of_mem_adjoin hh
  let x := fun z : Σ i, High (f i) => φ (high (f z.1) z.2)
  let U := Algebra.adjoin (M) (range x)
  rintro ⟨i,j⟩
  change y i j ∈ U
  have hm' := hm i j
  generalize y i j = w at hm' ⊢
  induction hm' using Algebra.adjoin_induction with
  | mem v hv =>
    obtain ⟨k,rfl⟩ := hv
    exact Algebra.subset_adjoin (mem_range_self (f:=x) ⟨i,k⟩)
  | algebraMap a => exact U.algebraMap_mem (inc F i a)
  | add _ _ _ _ hx hy => exact U.add_mem hx hy
  | mul _ _ _ _ hx hy => exact U.mul_mem hx hy

end
end BinomialPowerSums.JetProduct
