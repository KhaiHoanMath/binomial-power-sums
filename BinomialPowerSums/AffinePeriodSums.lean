import BinomialPowerSums.BlockDeRhamComparison
import BinomialPowerSums.PeriodLinearCombinations
import BinomialPowerSums.PeriodRepresentativeJets
import BinomialPowerSums.TorusResidue

/-! # The finite sum of affine relative volume classes for a full representative

The extra rank-one summand contains the rational polynomial accounting for a
finite change of coefficients. Each remaining component is the relative volume
class of a block in the finite harmonic expansion. A single differential
operator acts diagonally on all the components.
-/

namespace BinomialPowerSums.HarmonicPeriods

open Filter PeriodSubquotient SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

local notation "K" => RatFunc ℚ

/-- Componentwise connection on a family of differential modules. -/
def componentConnection {F : Type*} [Field F] [Differential F] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (D : ∀ i, Connection F (V i)) :
    Connection F (∀ i, V i) where
  deriv := { toFun := fun x i => (D i).deriv (x i)
             map_zero' := funext fun _ => map_zero _
             map_add' := fun x y => funext fun i => (D i).deriv.map_add (x i) (y i) }
  leibniz k x := funext fun i => (D i).leibniz k (x i)

/-- A horizontal map sends the value of every differential operator to the
value of the same operator on the image. -/
private theorem classJetMap_horizontal {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (D : Connection K V) (E : Connection K W)
    (L : V →ₗ[K] W) (hL : D.Horizontal E L) (v : V) (a : ℕ →₀ K) :
    L (classJetMap D v a) = classJetMap E (L v) a := by
  have h (n : ℕ) : L (D.deriv^[n] v) = E.deriv^[n] (L v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hL, ih]
  simp only [classJetMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

variable {q : ℕ} (s : ℕ) (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
variable (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e)

/-- The finite direct sum of the rational coefficient module and the actual
affine relative top-form modules in the harmonic expansion. -/
abbrev AffinePeriodSum := K × ((j : Fin q) → (e : (P j).support) → OpenTop (clearedPole s e.val (B j e.val)))

/-- Parameter differentiation on the finite sum of relative classes. -/
def affineSumConnection : Connection K (AffinePeriodSum s P B) :=
  TorusResidue.scalarConnection.prod (componentConnection fun j =>
    componentConnection fun e : (P j).support => rationalConnection (clearedPole s e.val (B j e.val)))

/-- The class consisting of the finite polynomial correction and all unweighted
block classes. Their rational weights enter in the period pairing. -/
def affineSumClass (p : Polynomial ℚ) : AffinePeriodSum s P B :=
  (algebraMap _ K p, fun j e => signedTopClass s e.val (A j e.val) (B j e.val))

private theorem affineSum_relations (p : Polynomial ℚ) (a : ℕ →₀ K)
    (ha : classJetMap (affineSumConnection s P B) (affineSumClass s P A B p) a = 0) :
    classJetMap TorusResidue.scalarConnection (algebraMap _ K p) a = 0 ∧
    ∀ j (e : (P j).support), classJetMap (rationalConnection (clearedPole s e.val (B j e.val)))
      (signedTopClass s e.val (A j e.val) (B j e.val)) a = 0 := by
  constructor
  · let L := LinearMap.fst K K ((j : Fin q) → (e : (P j).support) → OpenTop (clearedPole s e.val (B j e.val)))
    have hh := classJetMap_horizontal (affineSumConnection s P B) TorusResidue.scalarConnection L
      (fun _ => rfl) (affineSumClass s P A B p) a
    rw [ha, map_zero] at hh
    exact hh.symm
  · intro j e
    let L := (LinearMap.proj (R := K) e).comp ((LinearMap.proj j).comp (LinearMap.snd K K
      ((j : Fin q) → (e : (P j).support) → OpenTop (clearedPole s e.val (B j e.val)))))
    have hh := classJetMap_horizontal (affineSumConnection s P B) (rationalConnection (clearedPole s e.val (B j e.val))) L
      (fun _ => rfl) (affineSumClass s P A B p) a
    rw [ha, map_zero] at hh
    exact hh.symm

/-- A relation on the tuple of actual affine classes annihilates the polynomial
part and every block period. Hence it annihilates their weighted sum. -/
theorem affineSum_kernel_le (b : Fin q → ℚ) (p : Polynomial ℚ) (z₀ : ℂ)
    (J : (ℕ →₀ K) →ₗ[K] Germ (𝓝[≠] z₀) ℂ)
    (hreg : ∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x → evaluateOnChain s e (B j e) z₀ x ≠ 0)
    (hJ : ∀ a, J a = rationalCoefficientGerm z₀
      (classJetMap TorusResidue.scalarConnection (algebraMap _ K p) a) +
      ∑ j, ((b j : ℚ) : K) • ∑ e ∈ (P j).support,
        (((P j).coeff e : ℚ) : K) • periodJetMap s (A j e) (B j e) z₀ a) :
    LinearMap.ker (classJetMap (affineSumConnection s P B) (affineSumClass s P A B p)) ≤ LinearMap.ker J := by
  intro a ha
  obtain ⟨hp,hb⟩ := affineSum_relations s P A B p a ha
  have hz (j : Fin q) (e : (Bool × ℕ) →₀ ℕ) (he : e ∈ (P j).support) :
      periodJetMap s (A j e) (B j e) z₀ a = 0 :=
    (block_deRham_kernel_le_period_kernel s e (A j e) (B j e) (hreg j e he)) (hb j ⟨e,he⟩)
  rw [LinearMap.mem_ker, hJ, hp, map_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [show (∑ e ∈ (P j).support, (((P j).coeff e : ℚ) : K) • periodJetMap s (A j e) (B j e) z₀ a) = 0 from
    Finset.sum_eq_zero fun e he => by rw [hz j e he, smul_zero], smul_zero]

/-- The actual generating-series germ is a horizontal quotient of the cyclic
submodule generated by the tuple of affine block classes and the finite polynomial
correction. The same witnesses supply every derivative on the stated disk. -/
def HasAffinePeriodQuotientOn {q : ℕ} (s : ℕ) (b : Fin q → ℚ) (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
    (∀ j, ∀ e ∈ (P j).support, (∑ i : Block e, (i.1.val.2+1)) = 2*j.val) ∧
    ∀ z : ℂ, growth * ‖z‖ < 1 →
      (∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x → evaluateOnChain s e (B j e) z x ≠ 0) ∧
      (∀ n, iteratedDeriv n (representativeSeries u) z = representativeBlockJet s b P A B p n z) ∧
      HasCyclicJetQuotient (affineSumConnection s P B) (affineSumClass s P A B p)
        (representativeJetMap u z)

/-- Pass from the compact-chain representatives to their actual affine relative
classes, throughout the stated disk and after the finite correction. -/
theorem HasOriginalVariablePeriodsOn.affine_cyclic_quotient {q s : ℕ} {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (h : HasOriginalVariablePeriodsOn s b u growth) :
    HasAffinePeriodQuotientOn s b u growth := by
  obtain ⟨P,A,B,p,hd,H⟩ := h.representative_jets
  refine ⟨P,A,B,p,hd,fun z hz => ⟨(H z hz).1,(H z hz).2,?_⟩⟩
  apply cyclic_quotient_of_class_relations
  · exact ker_representativeJetMap_stable b u P A B p growth H hz
  · exact affineSum_kernel_le s P A B b p z _ (H z hz).1
      (representativeJetMap_apply_pairing b u P A B p growth H hz)

open Companions FactorCriterion MinimalSolutionTransfer CompanionBasis

/-- Every rational representative of a minimal ordinary solution germ generates a
horizontal quotient of the cyclic module of its tuple of affine relative classes. -/
theorem ordinary_minimal_affine_quotient {s d : ℕ}
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ b : Fin (((s+1)+1)/2) → ℚ,
      (∀ᶠ n in atTop, u n = ∑ j, b j * ordinaryCompanion (s+1) j.val n) ∧
      HasAffinePeriodQuotientOn s b u ((2:ℝ)^(s+1)) := by
  obtain ⟨b,hb,h⟩ := ordinary_minimal_original_variable_periods Q hl hm hf u hu
  exact ⟨b,hb,h.affine_cyclic_quotient⟩

/-- The analogous affine quotient for each rational representative of a
minimal alternating solution germ in the normalized variable. -/
theorem alternating_minimal_affine_quotient {s d : ℕ} (hs : 0 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ b : Fin ((s+1)/2) → ℚ,
      (∀ᶠ n in atTop, u n = ∑ j, b j * alternatingCompanion (s+1) j.val n) ∧
      HasAffinePeriodQuotientOn s b u (((2:ℝ)^(s+1))^2) := by
  obtain ⟨b,hb,h⟩ := alternating_minimal_original_variable_periods hs Q hl hm hf u hu
  exact ⟨b,hb,HasOriginalVariablePeriodsOn.affine_cyclic_quotient h⟩

end
end BinomialPowerSums.HarmonicPeriods
