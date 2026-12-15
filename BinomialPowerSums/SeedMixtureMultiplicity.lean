import BinomialPowerSums.SeedMixtureSchur

/-!
# Arbitrary multiplicities of simple seed modules

Suppose evaluations of each seed separately are independent
over the constants. Their images form a direct sum over ℂ(z). To see
this, quotient by the first image. If a constant combination of the
remaining evaluations of one seed sends the generator into that image, simplicity
makes it factor through the first evaluation. The resulting horizontal
morphism vanishes for different labels and is scalar for equal labels.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets
open scoped RatFunc Differential
noncomputable section
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

local notation "K" => RatFunc ℂ

variable {ι : Type*} {W : Type} [AddCommGroup W] [Module K W]
  {F : Connection K W} {f : Label}

private theorem scalar_of_mem_range {φ ψ : block f →ₗ[K] W}
    (hφ : (connection f).Horizontal F φ) (hψ : (connection f).Horizontal F ψ)
    (h : φ (vector f 0) ∈ LinearMap.range ψ) :
    ∃ c : ℂ, φ (vector f 0) = RatFunc.C c • ψ (vector f 0) := by
  by_cases hz : φ (vector f 0) = 0
  · exact ⟨0,by rw [hz,map_zero,zero_smul]⟩
  have ht : (LinearMap.range ψ).comap φ = ⊤ := by
    rcases (simple f).2 _ (hφ.comap_stable hψ.range_stable) with he|he
    · have hm : vector f 0 ∈ (LinearMap.range ψ).comap φ := h
      rw [he,Submodule.mem_bot] at hm
      exact (vector_ne_zero f hm).elim
    · exact he
  obtain ⟨y,hy⟩ := h
  have hi := injective_of_simple (simple f) hψ (show ψ y ≠ 0 by rw [hy]; exact hz)
  let e := LinearEquiv.ofInjective ψ hi
  let j : block f →ₗ[K] block f := e.symm.toLinearMap.comp
    (φ.codRestrict (LinearMap.range ψ) (fun z => by
      change z ∈ (LinearMap.range ψ).comap φ
      rw [ht]
      trivial))
  have hj (z : block f) : ψ (j z) = φ z := by
    change ((e (e.symm ⟨φ z,_⟩)) : W) = φ z
    rw [e.apply_symm_apply]
  have hhor : (connection f).Horizontal (connection f) j := by
    intro z
    apply hi
    rw [hj,hψ,hj,hφ]
  obtain ⟨c,hc⟩ := endomorphism f j hhor
  exact ⟨c,by rw [← hj,hc,map_smul]⟩

/-- Constant independence of the values on each individual label.
No relation between different labels has to be checked here. -/
def IndependentValues (s : Finset ι) (g : ι → Label)
    (φ : ∀ i, block (g i) →ₗ[K] W) : Prop :=
  ∀ (t : Finset ι), t ⊆ s → ∀ f, (∀ i ∈ t, g i = f) → ∀ b : ι → ℂ,
    (∑ i ∈ t, RatFunc.C (b i) • φ i (vector (g i) 0)) = 0 →
    ∀ i ∈ t, b i = 0

variable {s : Finset ι} {a : ι} {g : ι → Label} {φ : ∀ i, block (g i) →ₗ[K] W}

private theorem homogeneous_combination (hφ : ∀ i, (connection (g i)).Horizontal F (φ i))
    (t : Finset ι) (f : Label) (hg : ∀ i ∈ t, g i = f) (b : ι → ℂ) :
    ∃ T : block f →ₗ[K] W, (connection f).Horizontal F T ∧
      T (vector f 0) = ∑ i ∈ t, RatFunc.C (b i) • φ i (vector (g i) 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by intro x; simp,by simp⟩
  | @insert a t ha ih =>
    obtain ⟨T,hT,he⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h := hg a (Finset.mem_insert_self _ _)
    subst f
    refine ⟨RatFunc.C (b a) • φ a + T,?_,?_⟩
    · intro v
      rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        map_add,hφ,hT,Connection.leibniz,constant_deriv,zero_smul,zero_add]
    · rw [LinearMap.add_apply,LinearMap.smul_apply,he,Finset.sum_insert ha]

private theorem independent_quotient [DecidableEq ι] (ha : a ∉ s)
    (hφ : ∀ i, (connection (g i)).Horizontal F (φ i))
    (hi : IndependentValues (insert a s) g φ) :
    IndependentValues s g (fun i => (LinearMap.range (φ a)).mkQ.comp (φ i)) := by
  intro t ht f hg b hb
  obtain ⟨T,hhor,hT⟩ := homogeneous_combination hφ t f hg b
  have hr : T (vector f 0) ∈ LinearMap.range (φ a) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (LinearMap.range (φ a)).mkQ _ = 0
    rw [hT,map_sum]
    simpa only [LinearMap.comp_apply,map_smul] using hb
  by_cases hfa : f = g a
  · subst f
    obtain ⟨c,hc⟩ := scalar_of_mem_range hhor (hφ a) hr
    let b' (i : ι) := if i = a then -c else b i
    have hat : a ∉ t := fun h => ha (ht h)
    have he (i : ι) (h : i ∈ t) : b' i = b i := if_neg (by rintro rfl; contradiction)
    have hz : (∑ i ∈ insert a t, RatFunc.C (b' i) • φ i (vector (g i) 0)) = 0 := by
      rw [Finset.sum_insert hat,show b' a = -c from if_pos rfl,map_neg,neg_smul,← hc,hT]
      apply neg_add_eq_zero.mpr
      exact Finset.sum_congr rfl (fun i h => by rw [he i h])
    intro i hit
    rw [← he i hit]
    apply hi (insert a t) (Finset.insert_subset_insert a ht) (g a) _ b' hz i
      (Finset.mem_insert_of_mem hit)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · rfl
    · exact hg j h
  · have hz := zero_of_mem_range (simple f) (simple (g a)) (inequivalent hfa) hhor (hφ a) hr
    exact hi t (ht.trans (Finset.subset_insert _ _)) f hg b (hT.symm.trans hz)

/-- Within-label constant independence on the cyclic generator forces
joint directness of all images over the rational function field. -/
theorem independent_images (g : ι → Label) (s : Finset ι) (x : ∀ i, block (g i))
    {W : Type} [AddCommGroup W] [Module K W] (F : Connection K W)
    (φ : ∀ i, block (g i) →ₗ[K] W) (hφ : ∀ i, (connection (g i)).Horizontal F (φ i))
    (hi : IndependentValues s g φ) (hz : ∑ i ∈ s, φ i (x i) = 0) :
    ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hz
    let S := LinearMap.range (φ a)
    let G := F.quotient S (hφ a).range_stable
    have hq : S.mkQ (φ a (x a)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr ⟨_,rfl⟩
    have hz' := congrArg S.mkQ hz
    rw [map_add,hq,zero_add,map_sum,map_zero] at hz'
    have ht := ih G (fun i => S.mkQ.comp (φ i)) (by
      intro i z
      rw [LinearMap.comp_apply,hφ]
      rfl) (independent_quotient ha hφ hi) hz'
    have hn : φ a (vector (g a) 0) ≠ 0 := by
      intro h
      have hb : (∑ i ∈ ({a} : Finset ι), RatFunc.C (1 : ℂ) • φ i (vector (g i) 0)) = 0 := by
        rw [Finset.sum_singleton,h,smul_zero]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (hi {a} (by simp) (g a)
        (by simp) (fun _ => 1) hb a (Finset.mem_singleton_self _))
    intro i h
    rcases Finset.mem_insert.mp h with rfl|h
    · apply injective_of_simple (simple (g i)) (hφ i) hn
      rw [map_zero]
      rwa [Finset.sum_eq_zero (fun j hj => by rw [ht j hj,map_zero]),add_zero] at hz
    · exact ht i h

end
end BinomialPowerSums.SeedMixture
