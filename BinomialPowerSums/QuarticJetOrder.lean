import BinomialPowerSums.SeedLogQuarticBasis

/-! # Sharp ordinary quartic differential order

The independent three-jet companion prohibits a rational output for
any nonzero operator of order below three. Rational-output transfer
gives the sharp order of the seed and the sharp inhomogeneous order
of every nonzero representative of the quartic recurrence space.
-/

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets Companions Filter
open DifferentialBound DifferentialEquation FactorCriterion OreProduct AperySpace
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

/-- An independent tuple admits no nontrivial affine relation over the base. -/
theorem no_affine_relation {ι : Type} [Fintype ι] {z : ι → L}
    (hi : AlgebraicIndependent K z) (A : ι → K) (c : K)
    (he : ∑ i, inc (A i) * z i = inc c) (j : ι) : A j = 0 := by
  classical
  have ht : Transcendental (IntermediateField.adjoin K (z '' {j}ᶜ)) (z j) :=
    IntermediateField.transcendental_adjoin_iff.mpr (hi.transcendental_adjoin (by simp))
  obtain ⟨D,hd,hj,hD⟩ := over_partial ht
  have h := congrArg D he
  rw [map_sum,hd c,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · rw [D.leibniz,hj,hd,smul_eq_mul,mul_one,smul_zero,add_zero] at h
    exact inc.injective (h.trans (map_zero _).symm)
  · intro i _ hij
    have hh : D (z i) = 0 :=
      hD _ (IntermediateField.subset_adjoin _ _ ⟨i,hij,rfl⟩)
    rw [D.leibniz,hd,hh,smul_zero,smul_zero,add_zero]

theorem three_secondary :
    AlgebraicIndependent K (fun i : Fin 3 ↦ jet (ordinaryCompanion 4 1) i.val) := by
  let r : CompanionIndex labels := ⟨⟨Label.ordinary 1,rfl⟩,⟨1,by decide⟩⟩
  have hr : jetLength r = 3 := by decide
  let e (i : Fin 3) : JetIndex labels := ⟨r,⟨i.val,by rw [hr]; exact i.isLt⟩⟩
  have he : Function.Injective e := by
    intro i k h
    exact Fin.ext (congrArg (fun a : JetIndex labels ↦ a.2.val) h)
  exact (transcendence_basis.1.map' (f := (jetField labels).val)
    (jetField labels).val.injective).comp e he

abbrev primary := fun n ↦ (ordinary 4 n : ℚ)
abbrev four := Label.ordinary 1

private theorem transfer (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ four.solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) : RationalOutputTransfer (mk primary) (mk u) := by
  have hm : HasLeastRecurrenceOrder four.source four.width :=
    ordinary_least_order 4 (by decide)
  obtain ⟨P,_,hd,N,h⟩ := hm.1
  let Q := ofPolynomial four.width P
  have hl : Q (Fin.last four.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q four.source := (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N,h⟩)
  have ha := (mem_rationalSolutions Q u).mp (by rw [four.solution_space Q hl hf]; exact hu)
  exact ordinary_rationalOutput_transfer (r := 4) (by decide) Q hl hm hf u ha hn

theorem least_complex :
    IsLeast {k | HasComplexOrderAtMost k (mk primary)} 3 := by
  refine ⟨(hasComplexOrderAtMost_iff _ _).mpr (TensorChains.ordinary_order_upper 4 (by decide)),?_⟩
  rintro k ⟨A,⟨j,hj⟩,he⟩
  by_contra! hk
  let i : Fin four.width := ⟨1,by decide⟩
  let u := ordinaryCompanion 4 1
  have ht := transfer u (four.companion_mem i) (companion_not_eventually_zero four i)
  obtain ⟨c,hc⟩ := (ht.complex A).mpr he
  rw [show PowerSeries.map (Rat.castHom ℂ) (mk u) = mk (fun n ↦ (u n : ℂ)) by
    ext n; simp] at hc
  let e (i : Fin (k+1)) : Fin 3 := ⟨i.val,by omega⟩
  have hi : Function.Injective e := fun _ _ h ↦ Fin.ext (congrArg (fun z : Fin 3 ↦ z.val) h)
  exact hj (no_affine_relation (three_secondary.comp e hi) A c hc j)

theorem least_rational :
    IsLeast {k | HasRationalOrderAtMost k (mk primary)} 3 :=
  (least_complex_order_iff _ _).mp least_complex

theorem least_rational_output (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ four.solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    IsLeast {k | ∃ A : Fin (k+1) → K, (∃ i, A i ≠ 0) ∧
      ∃ z : K, differentialValue A (PowerSeries.map (Rat.castHom ℂ) (mk u)) = inc z} 3 := by
  have ht := transfer u hu hn
  simpa only [HasComplexOrderAtMost, ← ht.complex] using least_complex

abbrev secondary := ordinaryCompanion 4 1

private theorem nonzero_output : op g ≠ 0 := by
  intro hz
  have hj : δ j = 0 := by rw [j,δ_M,hz,seed_ode]; ring
  obtain ⟨c,hc⟩ := laurent_constant hj
  apply j_transcendental
  rw [hc]
  exact isAlgebraic_algebraMap (A := L) (⟨_,S.algebraMap_mem c⟩ : S)

set_option maxHeartbeats 600000 in
private theorem op_expansion :
    ∃ C : Fin 4 → K, op g = ∑ i, inc (C i) * jet secondary i.val := by
  let P : K := 1-12*Xr-64*Xr^2
  let U : K := -6*Xr-64*Xr^2
  let B : K := 2*Xr+30*Xr^2
  use ![-(2*Xr+60*Xr^2),
    Xr*(P+3*U+(-6*Xr-128*Xr^2)-2*B),3*Xr^2*(P+U),Xr^3*P]
  have h₁ (k : ℕ) : δ (jet secondary k) = x*jet secondary (k+1) := by
    rw [δ,Derivation.smul_apply,smul_eq_mul,laurentD_jet]
  have h₂ : g = jet secondary 0 := rfl
  rw [op,δ_u,δ_w,h₂,Fin.sum_univ_four]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,h₁,δ_x]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,P,U,B,map_mul,map_pow,map_ofNat,map_neg,map_add,map_sub,map_one,inc_Xr,p,u,w]
  ring

private theorem no_monic (A : Fin 4 → K) (ha : A 3 = 1)
    (he : ∑ i, inc (A i) * jet secondary i.val = 0) : False := by
  obtain ⟨C,hC⟩ := op_expansion
  obtain ⟨q,hq⟩ := companion_ode
  let B (i : Fin 3) := C i.castSucc - C 3 * A i.castSucc
  have hb : ∑ i : Fin 3, inc (B i) * jet secondary i.val = inc q := by
    rw [Fin.sum_univ_castSucc] at hC
    rw [← hq,hC]
    rw [Fin.sum_univ_castSucc,show Fin.last 3 = 3 from rfl,ha,map_one,one_mul] at he
    simp only [B,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,
      ← Finset.mul_sum,Fin.val_castSucc,show Fin.last 3 = 3 from rfl]
    simp only [Fin.val_castSucc] at he
    linear_combination -(inc (C 3)) * he
  have hz : ∀ i, B i = 0 := no_affine_relation three_secondary B q hb
  apply nonzero_output
  rw [hq,← hb]
  simp [hz]

theorem secondary_least_rational :
    IsLeast {k | HasRationalOrderAtMost k (mk secondary)} 4 := by
  let i : Fin four.width := ⟨1,by decide⟩
  have ht := transfer secondary (four.companion_mem i) (companion_not_eventually_zero four i)
  have hd : DFinite (mk primary) := by
    obtain ⟨T,_,h⟩ := HasRationalOrderAtMost.to_polynomial least_rational.1
    exact ⟨T,h⟩
  obtain ⟨m,A,q,h⟩ := ht.formula hd
  obtain rfl : m = 3 := h.seedOrder.unique least_rational
  suffices hq : q ≠ 0 from (h.inhomogeneous hq).1
  intro hz
  have he := h.complex_orders.2.2.1
  rw [hz,map_zero,map_zero,show PowerSeries.map (Rat.castHom ℂ) (mk secondary) =
    mk (fun n ↦ (secondary n : ℂ)) by ext n; simp] at he
  exact no_monic (complexifyOperator A)
    (show complexifyOperator A (Fin.last 3) = 1 by simp only [complexifyOperator,h.seedMonic,map_one]) he

theorem secondary_least_complex :
    IsLeast {k | HasComplexOrderAtMost k (mk secondary)} 4 :=
  (least_complex_order_iff _ _).mpr secondary_least_rational

end
end BinomialPowerSums.QuarticJet
