import BinomialPowerSums.SeedConifoldTransport
import BinomialPowerSums.SeedJordanRestriction
import BinomialPowerSums.SeedGaloisOrigin

/-!
# A scalar local criterion for rank-one variation

It suffices to find one branched scalar solution and an independent
family of fixed scalar solutions of codimension one. The new solutions
need only satisfy the rational relations of order at most the seed rank.
The local and original ambient fields can be unrelated.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra ℂ E] [Algebra ℂ F] [Differential E] [Differential F] [IsScalarTower ℂ K E]
  [IsScalarTower ℂ K F] [DifferentialAlgebra K E] [DifferentialAlgebra K F]

omit [DifferentialAlgebra K F] [IsScalarTower ℂ K F] in
private theorem fixed_column (C : Frame n F) (σ : automorphisms F) (i : Fin n)
    (h : ∀ v, σ.val (C.u i v) = C.u i v) :
    (C.actionMatrix σ).mulVec (Pi.single i 1) = Pi.single i 1 := by
  rw [Matrix.mulVec_single_one]
  exact C.actionMatrix_unique σ i (Pi.single i 1) (fun v => by simp [h,Pi.single_apply])

theorem Frame.single_variation (C : Frame n F) (σ : automorphisms F) (j : Fin n)
    (h : ∀ i, i ≠ j → ∀ v, σ.val (C.u i v) = C.u i v)
    (hne : ∃ v, σ.val (C.u j v) ≠ C.u j v) : RankOneVariation C.image := by
  let A := C.actionMatrix σ
  let e : Fin n → Fin n → ℂ := fun i => Pi.single i 1
  have hmove : A.mulVec (e j) ≠ e j := by
    intro he
    obtain ⟨v,hv⟩ := hne
    apply hv
    rw [C.action_formula]
    have hc (i) : C.actionMatrix σ i j = (Pi.single j 1 : Fin n → ℂ) i := by
      simpa [A,e,Matrix.mulVec_single_one] using congrFun he i
    simp [hc,Pi.single_apply]
  let g := C.closed.linearAction (C.restriction σ)
  have hg (x) : g x = A.mulVec x := by
    change (C.closed.actionMatrix _).mulVec x = _
    rw [C.actionMatrix_restriction]
  refine ⟨g,⟨C.restriction σ,rfl⟩,fun hz => hmove ?_,
    A.mulVec (e j) - e j, sub_ne_zero.mpr hmove,fun x => ⟨x j,?_⟩⟩
  · rw [← hg,hz]; rfl
  · have hx : x = ∑ i, x i • e i := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [e]; rw [← Pi.single_smul']; simp
    conv_lhs => rw [hx,map_sum,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · rw [map_smul,hg,smul_sub]
    · intro i _ hi
      rw [map_smul,hg]
      exact sub_eq_zero.mpr (congrArg (x i • ·) (fixed_column C σ i (h i hi)))
    · simp

/-- All relations of order at most n are evaluated with the local
embedding of the parameter. -/
def LocalSolution (u : ℕ → ℂ) (n : ℕ) (x : F) : Prop :=
  ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
    (∑ i,algebraMap K F (R i) * Differential.deriv^[i.val] x) = 0

private theorem local_frame (u : ℕ → ℂ) (hm : Least u (n+1))
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (x : F) (hx : σ.val x ≠ x) (hs : LocalSolution u (n+1) x)
    (y : Fin n → F) (hi : LinearIndependent ℂ y)
    (hy : ∀ i, σ.val (y i) = y i) (he : ∀ i, LocalSolution u (n+1) (y i)) :
    ∃ C : Frame (n+1) F, C.D = connection hm ∧ RankOneVariation C.image := by
  let z : Fin (n+1) → F := Fin.cons x y
  have hz : LinearIndependent ℂ z := by
    apply linearIndependent_finSucc.mpr
    simp only [z,Fin.cons_zero]
    refine ⟨hi,fun h => hx ?_⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    change ∑ i, a i • y i = x at ha
    rw [← ha]
    simp only [Algebra.smul_def,map_sum,map_mul,Frame.automorphism_constant,hy]
  have hf (i : Fin (n+1)) : (connection hm).IsSolution (functional (z i)) := by
    apply functional_solution
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hs
    · rw [show z j.succ = y j from Fin.cons_succ _ _ _]
      exact he j
  let C : Frame (n+1) F :=
    { D := connection hm
      u := fun i => functional (z i)
      horizontal := hf
      constants := hc
      independent := by
        apply Connection.independent_over_solution_field (connection hm) (C := ℂ)
          (fun a ha => (hc _).mp ha) _ hf
        let v : Fin (n+1) → K := Pi.single 0 1
        apply LinearIndependent.of_comp (LinearMap.proj v : ((Fin (n+1) → K) → F) →ₗ[ℂ] F)
        convert hz using 1
        funext i
        exact functional_single (z i) 0 }
  refine ⟨C,rfl,C.single_variation σ 0 ?_ ?_⟩
  · intro i h v
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
    change σ.val (functional (z j.succ) v) = functional (z j.succ) v
    rw [functional_equivariant,show z j.succ = y j from Fin.cons_succ _ _ _,hy]
  · refine ⟨Pi.single 0 1,?_⟩
    change σ.val (functional (z 0) (Pi.single 0 1)) ≠ functional (z 0) (Pi.single 0 1)
    rw [functional_single]
    exact hx

theorem Frame.local_variation (C : Frame n E) (u : ℕ → ℂ) (hm : Least u n)
    (hC : C.D = connection hm) (hn : 0 < n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (x : F) (hx : σ.val x ≠ x) (hs : LocalSolution u n x)
    (y : Fin (n-1) → F) (hi : LinearIndependent ℂ y)
    (hy : ∀ i, σ.val (y i) = y i) (he : ∀ i, LocalSolution u n (y i)) :
    RankOneVariation C.image := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨D,hD,h⟩ := local_frame u hm hc σ x hx hs y hi hy he
  apply C.transport_variation D _ h
  unfold Frame.system
  rw [hC,hD]

end
end BinomialPowerSums.SeedGalois
