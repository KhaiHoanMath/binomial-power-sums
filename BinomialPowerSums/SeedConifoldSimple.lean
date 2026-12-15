import BinomialPowerSums.SeedConifoldLocal

/-!
# Passing the fixed solutions of a larger equation to the minimal equation

Suppose that a seed and d independent single-valued local solutions
satisfy a common equation of order d+1. Span their simultaneous jets.
The kernel of projection to the seed has rank at most d+1−n. Since it
is stable under differentiation, restriction of the local solutions
to this kernel has constant rank at most d+1−n. This leaves at least
n−1 fixed solutions of the minimal equation, even if the original
annihilator was obtained by clearing an inhomogeneous polynomial.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient ComplexSeed Module
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 8000
set_option maxHeartbeats 750000

variable {n d : ℕ} {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
  [Differential F] [IsScalarTower ℂ K F] [DifferentialAlgebra K F]

omit [IsScalarTower ℂ K F] [DifferentialAlgebra K F] in
private theorem horizontal_bound {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (D : Connection K V)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (P : (Fin d → ℂ) →ₗ[ℂ] (V → F))
    (hp : ∀ a, ∃ f : V →ₗ[K] F, D.IsSolution f ∧ (f : V → F) = P a) :
    finrank ℂ (LinearMap.range P) ≤ finrank K V := by
  let m := finrank ℂ (LinearMap.range P)
  let b := Module.finBasis ℂ (LinearMap.range P)
  have hex (i : Fin m) : ∃ f : V →ₗ[K] F, D.IsSolution f ∧ (f : V → F) = (b i).val := by
    obtain ⟨a,ha⟩ := (b i).prop
    rw [← ha]
    exact hp a
  choose f h he using hex
  have hi : LinearIndependent ℂ (fun i => (f i : V → F)) := by
    simp_rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.range P).subtype_injective)
  have hl := Connection.independent_over_solution_field D (C := ℂ)
    (fun a ha => (hc a).mp ha) f h hi
  cases subsingleton_or_nontrivial V with
  | inl hv =>
    have ht : m = 0 := by
      by_contra h
      have hz : f ⟨0,Nat.pos_of_ne_zero h⟩ = 0 := LinearMap.ext fun v =>
        by rw [Subsingleton.elim v 0,map_zero]; rfl
      exact hl.ne_zero _ hz
    exact ht.le.trans (Nat.zero_le _)
  | inr hv =>
    simpa only [Fintype.card_fin,Module.finrank_linearMap_self] using hl.fintype_card_le_finrank

private def combined (F : Type) [Field F] [Algebra K F] [Differential F] [DifferentialAlgebra K F]
    (d : ℕ) : Connection K (L × (Fin d → F)) where
  deriv :=
    { toFun z := (ambient.deriv z.1, fun i => (z.2 i)′)
      map_zero' := by ext <;> simp
      map_add' := by intro a b; ext <;> simp }
  leibniz a v := by
    apply Prod.ext
    · exact ambient.leibniz a v.1
    · funext i
      change (a • v.2 i)′ = a′ • v.2 i + a • (v.2 i)′
      rw [Algebra.smul_def,Derivation.leibniz,deriv_algebraMap]
      simp only [smul_eq_mul,Algebra.smul_def]
      ring

omit [Algebra ℂ F] [IsScalarTower ℂ K F] in
private theorem jet_space (u : ℕ → ℂ)
    (y : Fin d → F) (R : Fin (d+2) → K) (hr : R (Fin.last (d+1)) ≠ 0)
    (hu : ∑ i,R i • jet u i.val = 0)
    (he : ∀ i, ∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] (y i) = 0) :
    ∃ S : Submodule K (L × (Fin d → F)), FiniteDimensional K S ∧
      finrank K S ≤ d + 1 ∧
      (∀ k, (jet u k, fun i => Differential.deriv^[k] (y i)) ∈ S) ∧
      ∀ v ∈ S, (combined F d).deriv v ∈ S := by
  let v (k : ℕ) : L × (Fin d → F) := (jet u k, fun i => Differential.deriv^[k] (y i))
  let w (i : Fin (d+1)) := v i.val
  let S := Submodule.span K (Set.range w)
  have hv (k : ℕ) (hk : k < d+1) : v k ∈ S := Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  have hsum : ∑ i, R i • v i.val = 0 := by
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,v,Prod.fst_zero,hu]
    · funext i
      simp only [Prod.snd_sum,Prod.smul_snd,v,Prod.snd_zero,Finset.sum_apply,Pi.zero_apply,
        Pi.smul_apply]
      simpa only [Algebra.smul_def] using he i
  have hl : v (d+1) ∈ S := by
    apply (S.smul_mem_iff hr).mp
    rw [Fin.sum_univ_castSucc] at hsum
    rw [show R (Fin.last (d+1)) • v (d+1) = _ from eq_neg_of_add_eq_zero_right hsum]
    exact S.neg_mem (S.sum_mem fun i _ => S.smul_mem _ (hv _ i.isLt))
  have hv' (k) : (combined F d).deriv (v k) = v (k+1) := by
    apply Prod.ext
    · exact deriv_jet _ _
    · funext i
      exact (Function.iterate_succ_apply' _ _ _).symm
  have hd : ∀ z ∈ S, (combined F d).deriv z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      unfold w
      rw [hv']
      by_cases h : i.val + 1 = d+1
      · exact h.symm ▸ hl
      · exact hv _ (by omega)
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul a x hx ih => rw [Connection.leibniz]; exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ ih)
  refine ⟨S,FiniteDimensional.span_of_finite _ (Set.finite_range _),?_,?_,hd⟩
  · have h := finrank_range_le_card (R := K) w
    rw [Fintype.card_fin] at h
    exact h
  · intro k
    change v k ∈ S
    induction k with
    | zero => exact hv 0 (by omega)
    | succ k ih => rw [← hv']; exact hd _ ih

/-- The retained local solutions can be chosen within the original
constant span, so in particular Taylor solutions remain Taylor. -/
theorem fixed_solutions_in_span (u : ℕ → ℂ) (hm : Least u n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (y : Fin d → F) (hi : LinearIndependent ℂ y)
    (hy : ∀ i, σ.val (y i) = y i)
    (R : Fin (d+2) → K) (hr : R (Fin.last (d+1)) ≠ 0)
    (hu : ∑ i,R i • jet u i.val = 0)
    (he : ∀ i, ∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] (y i) = 0) :
    ∃ z : Fin (n-1) → F, LinearIndependent ℂ z ∧ (∀ i, σ.val (z i) = z i) ∧
      (∀ i, LocalSolution u n (z i)) ∧
      ∀ i, z i ∈ Submodule.span ℂ (Set.range y) := by
  obtain ⟨S,hS,hb,hv,hd⟩ := jet_space u y R hr hu he
  let : AddCommGroup S := Submodule.addCommGroup _
  let p : S →ₗ[K] L := (LinearMap.fst K L (Fin d → F)).comp S.subtype
  let T := LinearMap.ker p
  have hle : spanJets u n ≤ LinearMap.range p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hv i.val⟩,rfl⟩
  have ht : finrank K T + n ≤ d + 1 := by
    have hl := Submodule.finrank_mono hle
    rw [finrank_spanJets hm] at hl
    have hz := LinearMap.finrank_range_add_finrank_ker (K := K) p
    rw [add_comm]
    exact (Nat.add_le_add_right hl _).trans (hz.le.trans hb)
  let D : Connection K T :=
    { deriv :=
        { toFun w := ⟨⟨_,hd _ w.val.prop⟩,by
            change ambient.deriv (p w.val) = 0
            rw [show p w.val = 0 from w.prop,map_zero]⟩
          map_zero' := Subtype.ext (Subtype.ext (map_zero _))
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _)) }
      leibniz := fun a w => Subtype.ext (Subtype.ext ((combined F d).leibniz a w.val.val)) }
  let e (i : Fin d) : T →ₗ[K] F :=
    (LinearMap.proj i).comp ((LinearMap.snd K L (Fin d → F)).comp (S.subtype.comp T.subtype))
  let P := Fintype.linearCombination ℂ (fun i => (e i : T → F))
  have hp (a) : ∃ f : T →ₗ[K] F, D.IsSolution f ∧ (f : T → F) = P a := by
    refine ⟨∑ i, algebraMap ℂ F (a i) • e i,?_,?_⟩
    case refine_2 =>
      funext v
      simp only [P,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp only [Algebra.smul_def]
    intro v
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz,(hc _).mpr ⟨a i,rfl⟩,smul_zero,add_zero]
    rfl
  have hk : n-1 ≤ finrank ℂ (LinearMap.ker P) := by
    have hl := horizontal_bound D hc P hp
    have hz := P.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hz
    simp only [Fintype.card_fin] at hz
    omega
  obtain ⟨b,hb'⟩ := exists_linearIndependent_of_le_finrank hk
  let f := Fintype.linearCombination ℂ y
  let z := fun i => f (b i).val
  refine ⟨z,?_,?_,?_,?_⟩
  · exact hb'.map' (f.comp (LinearMap.ker P).subtype)
      (LinearMap.ker_eq_bot.mpr (hi.fintypeLinearCombination_injective.comp Subtype.val_injective))
  · intro i
    simp only [z,f,Fintype.linearCombination_apply,Algebra.smul_def,map_sum,map_mul,
      Frame.automorphism_constant,hy]
  · intro i Q hQ
    let w (k : ℕ) : S := ⟨_,hv k⟩
    let t := ∑ j, Q j • w j.val
    have ht' : t ∈ T := by
      change p t = 0
      simp only [t,map_sum,map_smul]
      exact hQ
    have hzero : P (b i).val ⟨t,ht'⟩ = 0 := by
      rw [show P (b i).val = 0 from (b i).prop]
      rfl
    have hd' (k : ℕ) : Differential.deriv^[k] (z i) =
        ∑ l, (b i).val l • Differential.deriv^[k] (y l) := by
      induction k with
      | zero => exact Fintype.linearCombination_apply _ _ _
      | succ k ih =>
        rw [Function.iterate_succ_apply',ih,map_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [Function.iterate_succ_apply',Algebra.smul_def,Derivation.leibniz,
          (hc _).mpr ⟨_,rfl⟩,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def]
    have hel (l : Fin d) : e l ⟨t,ht'⟩ = ∑ j, Q j • Differential.deriv^[j.val] (y l) := by
      let g : S →ₗ[K] F := (LinearMap.proj l).comp ((LinearMap.snd K L (Fin d → F)).comp S.subtype)
      change g t = _
      simp only [t,map_sum,map_smul]
      rfl
    simp only [P,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
      hel,Finset.smul_sum] at hzero
    simp only [hd',Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Algebra.smul_def,mul_left_comm] using hzero

  · intro i
    rw [show z i = _ from Fintype.linearCombination_apply ℂ y (b i).val]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,rfl⟩)

private theorem fixed_solutions (u : ℕ → ℂ) (hm : Least u n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (y : Fin d → F) (hi : LinearIndependent ℂ y)
    (hy : ∀ i, σ.val (y i) = y i)
    (R : Fin (d+2) → K) (hr : R (Fin.last (d+1)) ≠ 0)
    (hu : ∑ i,R i • jet u i.val = 0)
    (he : ∀ i, ∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] (y i) = 0) :
    ∃ z : Fin (n-1) → F, LinearIndependent ℂ z ∧ (∀ i, σ.val (z i) = z i) ∧
      (∀ i, LocalSolution u n (z i)) := by
  obtain ⟨z,hz,hfix,hz',_⟩ := fixed_solutions_in_span u hm hc σ y hi hy R hr hu he
  exact ⟨z,hz,hfix,hz'⟩

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E]

theorem Frame.simple_variation (C : Frame n E) (u : ℕ → ℂ) (hm : Least u n)
    (hC : C.D = connection hm) (hn : 0 < n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (x : F) (hx : σ.val x ≠ x) (hs : LocalSolution u n x)
    (y : Fin d → F) (hi : LinearIndependent ℂ y) (hy : ∀ i, σ.val (y i) = y i)
    (R : Fin (d+2) → K) (hr : R (Fin.last (d+1)) ≠ 0)
    (hu : ∑ i,R i • jet u i.val = 0)
    (he : ∀ i, ∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] (y i) = 0) :
    RankOneVariation C.image := by
  obtain ⟨z,hz,hfix,hz'⟩ := fixed_solutions u hm hc σ y hi hy R hr hu he
  exact C.local_variation u hm hC hn hc σ x hx hs z hz hfix hz'

end
end BinomialPowerSums.SeedGalois
