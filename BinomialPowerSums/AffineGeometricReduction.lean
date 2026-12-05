import BinomialPowerSums.AffinePeriodSums

/-! # Reduction of geometric origin to the affine relative modules

Closure under extensions puts a finite direct sum of differential modules in
the same Serre class as its components. For the period representation the
components are the rank-one coefficient module and the relative top modules
of the individual torus–cube blocks. The cyclic submodule and the period
quotient then inherit membership in the class.
-/

namespace BinomialPowerSums.PeriodSubquotient

open HarmonicPeriods
universe u v
variable {F : Type u} [Field F] [Differential F]
variable {ι : Type v} {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

private def supportedComponents (s : Finset ι) : Submodule F (∀ i, V i) where
  carrier := {f | ∀ i, i ∉ s → f i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun a x hx i hi => by simp [hx i hi]

private theorem supportedComponents_stable (D : ∀ i, Connection F (V i)) (s : Finset ι) :
    (componentConnection D).Stable (supportedComponents s) := by
  intro f hf i hi
  change (D i).deriv (f i) = 0
  rw [hf i hi, map_zero]

/-- A finite dependent product of differential modules belongs to any Serre
class containing its factors. Filtering by the allowed support gives successive
quotients equal to the individual components. -/
theorem SerreClosed.finite_components {P : DifferentialProperty.{u,v} F} (hP : SerreClosed P)
    [Fintype ι] (D : ∀ i, Connection F (V i)) (hD : ∀ i, P (D i)) : P (componentConnection D) := by
  classical
  let S := supportedComponents (F := F) (V := V)
  let E (s : Finset ι) := (componentConnection D).restrict (S s) (supportedComponents_stable D s)
  have hstep (s : Finset ι) : P (E s) := by
    induction s using Finset.induction_on with
    | empty =>
      apply hP.zero
      constructor
      intro x y
      apply Subtype.ext
      funext i
      exact (x.property i (Finset.notMem_empty i)).trans (y.property i (Finset.notMem_empty i)).symm
    | @insert i s hi ih =>
      let inc : S s →ₗ[F] S (insert i s) := Submodule.inclusion (fun f hf j hj => hf j (fun h => hj (Finset.mem_insert_of_mem h)))
      let proj : S (insert i s) →ₗ[F] V i := (LinearMap.proj i).comp (S (insert i s)).subtype
      apply hP.ext (E s) (E (insert i s)) (D i) inc proj
      · exact fun _ => rfl
      · exact fun _ => rfl
      · exact Submodule.inclusion_injective _
      · intro y
        refine ⟨⟨Pi.single (M := V) i y, ?_⟩, ?_⟩
        · intro j hj
          exact Pi.single_eq_of_ne (M := V) (fun h => hj (Finset.mem_insert.mpr (Or.inl h))) y
        · change Pi.single (M := V) i y i = y
          exact Pi.single_eq_same i y
      · ext x
        constructor
        · rintro ⟨y,rfl⟩
          exact y.property i hi
        · intro hx
          have hx' : x.val i = 0 := hx
          refine ⟨⟨x.val, ?_⟩, rfl⟩
          intro j hj
          by_cases hji : j = i
          · subst j
            exact hx'
          · exact x.property j (by simp [hji,hj])
      · exact ih
      · exact hD i
  apply hP.of_horizontal_surjective (E Finset.univ) (componentConnection D) (S Finset.univ).subtype
    (fun _ => rfl) _ (hstep Finset.univ)
  intro x
  exact ⟨⟨x,fun j hj => (hj (Finset.mem_univ j)).elim⟩,rfl⟩

end BinomialPowerSums.PeriodSubquotient

namespace BinomialPowerSums.HarmonicPeriods

open PeriodSubquotient SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ

/-- For a full solution representative, a Serre-class proof need only treat the
coefficient connection and the finitely many displayed affine relative modules.
The connection on its genuine generating-series germs is independent of which
Serre class is used, and acts by differentiating every operator representative. -/
theorem HasAffinePeriodQuotientOn.serre_reduction {q s : ℕ} {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (h : HasAffinePeriodQuotientOn s b u growth) :
    ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
      (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
    (∀ j, ∀ e ∈ (P j).support, (∑ i : Block e, (i.1.val.2+1)) = 2*j.val) ∧
    ∀ z : ℂ, growth * ‖z‖ < 1 →
      (∀ j, ∀ e ∈ (P j).support, ∀ x, OnBlockChain x → evaluateOnChain s e (B j e) z x ≠ 0) ∧
      (∀ n, iteratedDeriv n (representativeSeries u) z = representativeBlockJet s b P A B p n z) ∧
      ∃ E : Connection K (representativeJetMap u z).range,
        (∀ a, E.deriv ((representativeJetMap u z).rangeRestrict a) =
          (representativeJetMap u z).rangeRestrict (operatorConnection.deriv a)) ∧
        ∀ C : DifferentialProperty.{0,0} K, SerreClosed C → C TorusResidue.scalarConnection →
          (∀ j, ∀ e ∈ (P j).support, C (rationalConnection (clearedPole s e (B j e)))) → C E := by
  obtain ⟨P,A,B,p,hd,H⟩ := h
  refine ⟨P,A,B,p,hd,fun z hz => ?_⟩
  obtain ⟨hreg,hjet,E,L,hsur,hrep,hhor,_⟩ := H z hz
  let D := affineSumConnection s P B
  let v := affineSumClass s P A B p
  let J := representativeJetMap u z
  let node (a : ℕ →₀ K) : D.cyclic v := ⟨classJetMap D v a, classJetMap_range D v ▸ ⟨a,rfl⟩⟩
  refine ⟨hreg,hjet,E,?_,?_⟩
  · intro a
    have hd : (D.restrictCyclic v).deriv (node a) = node (operatorConnection.deriv a) :=
      Subtype.ext (classJetMap_deriv D v a)
    change E.deriv (J.rangeRestrict a) = J.rangeRestrict (operatorConnection.deriv a)
    exact (congrArg E.deriv (hrep a).symm).trans <| (hhor (node a)).symm.trans <|
      (congrArg L hd).trans (hrep (operatorConnection.deriv a))
  · intro C hC hscalar hblocks
    have hD : C D := hC.prod _ _ hscalar (hC.finite_components _ fun j =>
      hC.finite_components _ fun e : (P j).support => hblocks j e.val e.property)
    exact hC.of_horizontal_surjective (D.restrictCyclic v) E L hhor hsur
      (hC.sub D (D.cyclic v) (fun _ hx => D.cyclic_stable v hx) hD)

end
end BinomialPowerSums.HarmonicPeriods
