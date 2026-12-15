import BinomialPowerSums.SeedMixtureLift
import BinomialPowerSums.SeedMixtureAffineRank

/-!
# When the homogeneous order of a mixture increases by one

The order stays minimal precisely when the observation is a sum of
homogeneous outputs from its seed modules. This criterion tests the
complete series, so rational corrections in different summands can
cancel. It is independent of a choice of differential operator.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets DifferentialBound
open scoped RatFunc LaurentSeries Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- If the projection is injective on the cyclic module, every
horizontal map into its image lifts horizontally. -/
theorem horizontal_lift (u : ℕ → ℚ) (h : (1 : L) ∉ fullSpan u) (f : Label)
    (φ : block f →ₗ[K] (L ⧸ ground))
    (hφ : (connection f).Horizontal reducedConnection φ)
    (hr : ∀ x, φ x ∈ reducedSpan u) :
    ∃ ψ : block f →ₗ[K] L, (connection f).Horizontal ComplexSeed.ambient ψ ∧
      (∀ x, ψ x ∈ fullSpan u) ∧ ∀ x, ground.mkQ (ψ x) = φ x := by
  let e := LinearEquiv.ofInjective (projection u) (projection_injective u h)
  let j : block f →ₗ[K] fullSpan u := e.symm.toLinearMap.comp
    (φ.codRestrict (LinearMap.range (projection u)) (fun x => by rw [projection_range]; exact hr x))
  have hj (z : block f) : projection u (j z) = φ z := by
    change ((e (e.symm ⟨φ z,_⟩)) : L ⧸ ground) = φ z
    rw [e.apply_symm_apply]
  refine ⟨(fullSpan u).subtype.comp j,?_,fun x => (j x).prop,hj⟩
  intro x
  have hh : j ((connection f).deriv x) =
      (ComplexSeed.ambient.restrictCyclic (series u)).deriv (j x) := by
    apply projection_injective u h
    rw [hj,hφ,← hj]
    rfl
  exact congrArg Subtype.val hh

variable {ι : Type*} [Fintype ι] (f : ι → Label)

/-- A sum of values of Laurent horizontal solutions of the homogeneous
seed equations. -/
def Homogeneous (u : ℕ → ℚ) : Prop :=
  ∃ ψ : ∀ i, block (f i) →ₗ[K] L,
    (∀ i, (connection (f i)).Horizontal ComplexSeed.ambient (ψ i)) ∧
    ∑ i, ψ i (vector (f i) 0) = series u

theorem homogeneous_of_injective (hf : Function.Injective f) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (f i).solutions)
    (h : (1 : L) ∉ fullSpan (∑ i, U i)) : Homogeneous f (∑ i, U i) := by
  let u := ∑ i, U i
  let φ (i) := evaluate ground (f i) (U i)
  have hφ (i) : (connection (f i)).Horizontal reducedConnection (φ i) :=
    evaluate_horizontal ground ground_stable ground_one _ _ (hu i)
  have hr (i : ι) (x : block (f i)) : φ i x ∈ reducedSpan u := by
    rw [← (basis (f i)).sum_repr x,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul,basis_eq]
    apply Submodule.smul_mem
    rw [show φ i (vector (f i) j.val) = ground.mkQ (jet (U i) j.val) from
      evaluate_all ground ground_stable ground_one _ _ (hu i) _]
    exact projection_mem f hf U hu i _
  choose ψ hψ hs he using fun i => horizontal_lift u h (f i) (φ i) (hφ i) (hr i)
  refine ⟨ψ,hψ,?_⟩
  let x : fullSpan u := ⟨∑ i, ψ i (vector (f i) 0), Submodule.sum_mem _ (fun i _ => hs i _)⟩
  let y : fullSpan u := ⟨series u,Submodule.subset_span ⟨0,rfl⟩⟩
  have heq : projection u x = projection u y := by
    change ground.mkQ (∑ i, ψ i (vector (f i) 0)) = ground.mkQ (jet (∑ i, U i) 0)
    rw [jet_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (he i _).trans (evaluate_all ground ground_stable ground_one _ _ (hu i) _)
  exact congrArg Subtype.val (projection_injective u h heq)

private theorem ground_rank : Module.finrank K ground = 1 := by
  have hr : ground = Submodule.span K {(1 : L)} := by
    apply le_antisymm
    · intro y hy
      obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp
        (show y ∈ (⊥ : IntermediateField K L) from hy)
      exact Submodule.mem_span_singleton.mpr ⟨a,by rw [Algebra.smul_def,mul_one,ha]⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact ground_one
  rw [hr]
  exact finrank_span_singleton («K» := RatFunc ℂ) (V := L) one_ne_zero

private theorem homogeneous_ground_zero (g : Label) (ψ : block g →ₗ[K] L)
    (hψ : (connection g).Horizontal ComplexSeed.ambient ψ)
    (x : block g) (hx : ψ x ∈ ground) : ψ x = 0 := by
  let A := ComplexSeed.ambient.restrict ground ground_stable
  have hi : Inequivalent (connection g) A := by
    intro e _
    have he := e.finrank_eq
    rw [rank,ground_rank] at he
    have h := g.homogeneous_lt_order
    unfold Label.homogeneous at h
    omega
  exact zero_of_mem_range (simple g) (A.simple_of_finrank_one ground_rank) hi hψ
    (ComplexSeed.ambient.horizontal_restrict ground ground_stable) ⟨⟨_,hx⟩,rfl⟩

private theorem span_expression {u : ℕ → ℚ} (ψ : ∀ i, block (f i) →ₗ[K] L)
    (hψ : ∀ i, (connection (f i)).Horizontal ComplexSeed.ambient (ψ i))
    (hy : ∑ i, ψ i (vector (f i) 0) = series u)
    (y : L) (h : y ∈ fullSpan u) : ∃ x : ∀ i, block (f i), ∑ i, ψ i (x i) = y := by
  induction h using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨n,rfl⟩ := hy'
    refine ⟨fun i => vector (f i) n,?_⟩
    change ∑ i, ψ i (vector (f i) n) = (ComplexSeed.ambient.deriv^[n]) (series u)
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [Function.iterate_succ_apply',← ih,map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← step,hψ]
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨fun i => x i + y i,by simp only [map_add,Finset.sum_add_distrib]⟩
  | smul a _ _ hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨fun i => a • x i,by simp only [map_smul,Finset.smul_sum]⟩

theorem one_not_mem_of_homogeneous (hf : Function.Injective f) {u : ℕ → ℚ}
    (h : Homogeneous f u) : (1 : L) ∉ fullSpan u := by
  rintro hm
  obtain ⟨ψ,hψ,hy⟩ := h
  obtain ⟨x,hx⟩ := span_expression f ψ hψ hy 1 hm
  let φ (i) := ground.mkQ.comp (ψ i)
  have hφ (i) : (connection (f i)).Horizontal reducedConnection (φ i) := by
    intro z
    rw [show φ i = ground.mkQ.comp (ψ i) from rfl,LinearMap.comp_apply,hψ]
    rfl
  have hz : ∑ i, φ i (x i) = 0 := by
    change (∑ i, ground.mkQ (ψ i (x i))) = 0
    rw [← map_sum,hx,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero ground).mpr ground_one]
  have ht := separate_evaluations (fun i => connection (f i)) (fun i => simple (f i))
    (fun _ _ h => inequivalent (hf.ne h)) Finset.univ x reducedConnection φ hφ hz
  apply (one_ne_zero : (1 : L) ≠ 0)
  refine hx.symm.trans (Finset.sum_eq_zero fun i hi => ?_)
  exact homogeneous_ground_zero (f i) (ψ i) (hψ i) (x i)
    ((Submodule.Quotient.mk_eq_zero ground).mp (ht i hi))

/-- For a nonzero germ in each label the least homogeneous order is
the sum of the seed orders, or one more. -/
theorem mixed_order (hf : Function.Injective f) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (f i).solutions)
    (hn : ∀ i, (U i : SequenceGerm) ≠ 0) :
    let d := (∑ i, (f i).order) + if Homogeneous f (∑ i, U i) then 0 else 1
    IsLeast {k | HasComplexOrderAtMost k (PowerSeries.mk (∑ i, U i))} d ∧
    IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk (∑ i, U i))} d := by
  let u := ∑ i, U i
  have : Module.Finite K (reducedConnection.cyclic (ground.mkQ (series u))) :=
    reduced_finite f hf U hu
  obtain ⟨hfin,hR⟩ := projection_rank u
  have he : Module.finrank K (fullSpan u) = (∑ i, (f i).order) +
      if Homogeneous f u then 0 else 1 := by
    change _ = Module.finrank K (reducedSpan u) + _ at hR
    rw [hR,show Module.finrank K (reducedSpan u) = _ from reduced_rank f hf U hu hn]
    by_cases h : (1 : L) ∈ fullSpan u
    · have hz : ¬Homogeneous f u := fun h0 => one_not_mem_of_homogeneous f hf h0 h
      rw [if_pos h,if_neg hz]
    · rw [if_neg h,if_pos (homogeneous_of_injective f hf U hu h)]
  have hh := full_order u
  rw [he] at hh
  exact ⟨hh,(least_complex_order_iff _ _).mp hh⟩

end
end BinomialPowerSums.SeedMixture
