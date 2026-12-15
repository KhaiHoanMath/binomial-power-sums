import BinomialPowerSums.JetAffineSingletonSpaces
import BinomialPowerSums.JetOrbitColumnsBasis

/-!
# Homogeneous subspaces of recurrence germs

A rational linear combination representing a germ in the homogeneous
subspace can be taken with no finite correction. Such a lift is an
actual Taylor solution. Independent germs give independent complex
Taylor solutions.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm


theorem low_representative (f : Label) (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ low f) :
    ∃ v : ℕ → ℚ, (v : SequenceGerm) = (u : SequenceGerm) ∧
      f.taylorRow (fun k => (v k : ℂ)) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hu
  let v := ∑ j, a j • taylorSequence f j
  refine ⟨v,?_,?_⟩
  · change (Germ.coeRingHom atTop (R := ℚ)) (∑ j, a j • taylorSequence f j) = _
    rw [map_sum]
    exact ha
  · have he : ∃ c : TaylorIndex f → ℂ, ∀ k, (v k : ℂ) =
        ∑ j, c j * (taylorSequence f j k : ℂ) := by
      refine ⟨fun j => (a j : ℂ),fun k => ?_⟩
      simp [v,Finset.sum_apply]
    cases f <;> exact he

theorem independent_complex {I : Type} [Fintype I] (f : Label) (u : I → ℕ → ℚ)
    (hu : germSpan u ≤ f.solutions)
    (hi : LinearIndependent ℚ (fun i => (u i : SequenceGerm))) :
    LinearIndependent ℂ (fun i k => (u i k : ℂ)) := by
  have h := single_label_independent f u
    (fun i => hu (Submodule.subset_span (mem_range_self i))) hi
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he : (∑ j, RatFunc.C (a j) • series (u j)) = 0 := by
    have hz := taylor_combination (u:=0) u a (by
      intro k
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
        (congrFun ha k).symm)
    rw [← hz]
    change ComplexSeed.jet 0 0 = 0
    simp [ComplexSeed.jet,show PowerSeries.mk (0 : ℕ → ℂ) = 0 by ext; simp]
  exact RatFunc.C_injective (by
    simpa only [map_zero] using Fintype.linearIndependent_iff.mp h.linearIndependent
      (fun j => RatFunc.C (a j)) he i)

theorem low_representatives (f : Label) (S : G) (hs : S ≤ low f) :
    ∃ u : Fin (finrank ℚ S) → ℕ → ℚ,
      germSpan u = S ∧ LinearIndependent ℂ (fun i k => (u i k : ℂ)) ∧
      ∀ i, f.taylorRow (fun k => (u i k : ℂ)) := by
  have := finite_solutions f
  have := finite_subspace (hs.trans (low_le f))
  obtain ⟨v,hi,hv⟩ := representatives S
  choose u hu he using fun i => low_representative f (v i) (hs (by
    rw [← hv]; exact Submodule.subset_span (mem_range_self i)))
  have hs' : germSpan u = S := by simp only [germSpan,hu]; exact hv
  refine ⟨u,hs',independent_complex f u (hs'.le.trans (hs.trans (low_le f))) ?_,he⟩
  simpa only [hu] using hi

local instance (priority := 2300) lowTrdegBase (S : IntermediateField K L) : Algebra K S :=
  S.toSubalgebra.algebra

theorem low_trdeg {m : ℕ} (f : Label) (hg : f.classicalImage) (u : Fin m → ℕ → ℚ)
    (hi : LinearIndependent ℂ (fun i k => (u i k : ℂ)))
    (ht : ∀ i, f.taylorRow (fun k => (u i k : ℂ))) :
    Algebra.trdeg K (field u) = ↑(∑ i : Fin m, TaylorColumns.lengths f i) := by
  let p (i : Fin m) (k : ℕ) := (u i k : ℂ)
  have he : field u = TaylorColumns.generated p := by
    unfold field TaylorColumns.generated
    congr 1
    ext x
    exact ⟨fun ⟨⟨i,k⟩,h⟩ => ⟨i,mem_univ _,k,h⟩,fun ⟨i,_,k,h⟩ => ⟨(i,k),h⟩⟩
  rw [he]
  exact TaylorColumns.trdeg f p hi ht hg

end GermJets

end
end BinomialPowerSums.CompanionJets
