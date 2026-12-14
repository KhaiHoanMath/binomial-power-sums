import BinomialPowerSums.AutomorphismConstantDescent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Annihilators of constant coordinate subspaces

Scalar extension preserves whether a finite coordinate subspace is
nonzero or proper. We use the equivalent annihilator statement, with an
explicit separating functional over the original field. This is the
linear algebra input for differential Galois irreducibility descent.
-/

namespace BinomialPowerSums.ConstantCoordinates

noncomputable section

variable {C E I : Type*} [Field C] [Field E] [Algebra C E]
  [Fintype I] [DecidableEq I]

/-- Pair a constant coefficient vector with an extension-field vector. -/
def pair (c : I → C) : (I → E) →ₗ[E] E :=
  ∑ i, algebraMap C E (c i) • LinearMap.proj i

omit [DecidableEq I] in
theorem pair_apply (c : I → C) (v : I → E) :
    pair c v = ∑ i, algebraMap C E (c i)*v i := by
  simp only [pair,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul]

@[simp] theorem pair_single (c : I → C) (i : I) :
    pair c (Pi.single i (1 : E)) = algebraMap C E (c i) := by
  rw [pair_apply]
  simp [Pi.single_apply]

/-- The extension-field annihilator of a constant coordinate subspace. -/
def annihilator (S : Submodule C (I → C)) : Submodule E (I → E) :=
  ⨅ c : S, LinearMap.ker (pair (c : I → C))

omit [DecidableEq I] in
@[simp] theorem mem_annihilator (S : Submodule C (I → C)) (v : I → E) :
    v ∈ annihilator (E := E) S ↔ ∀ c ∈ S, pair c v = 0 := by
  simp only [annihilator,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

theorem annihilator_ne_top (S : Submodule C (I → C)) (hS : S ≠ ⊥) :
    annihilator (E := E) S ≠ ⊤ := by
  obtain ⟨c,hc,hcn⟩ := S.ne_bot_iff.mp hS
  have hex : ∃ i, c i ≠ 0 := by
    by_contra h
    apply hcn
    funext i
    have hz : ∀ j, c j = 0 := by simpa only [not_exists,not_not] using h
    exact hz i
  obtain ⟨i,hi⟩ := hex
  intro he
  have hm : Pi.single i (1 : E) ∈ annihilator S := by rw [he]; exact Submodule.mem_top
  have hz := (mem_annihilator S _).mp hm c hc
  rw [pair_single] at hz
  exact hi ((algebraMap C E).injective (hz.trans (map_zero _).symm))

private theorem functional_coordinates (f : (I → C) →ₗ[C] C) (c : I → C) :
    (∑ i, c i*f (Pi.single i 1)) = f c := by
  conv_rhs => rw [← Finset.univ_sum_single c]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Pi.single i (c i) = (c i) • Pi.single i (1 : C) := by
    rw [← Pi.single_smul']
    simp only [smul_eq_mul,mul_one]
  rw [he,map_smul,smul_eq_mul]

theorem annihilator_ne_bot (S : Submodule C (I → C)) (hS : S ≠ ⊤) :
    annihilator (E := E) S ≠ ⊥ := by
  obtain ⟨f,hfn,hfS⟩ := S.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hS)
    inferInstance
  let v : I → E := fun i => algebraMap C E (f (Pi.single i 1))
  have hv : v ∈ annihilator S := by
    rw [mem_annihilator]
    intro c hc
    rw [pair_apply]
    change (∑ i, algebraMap C E (c i)*algebraMap C E (f (Pi.single i 1))) = 0
    simp only [← map_mul,← map_sum,functional_coordinates]
    have hmem : f c ∈ S.map f := ⟨c,hc,rfl⟩
    rw [hfS,Submodule.mem_bot] at hmem
    rw [hmem,map_zero]
  have hvn : v ≠ 0 := by
    intro hz
    apply hfn
    apply LinearMap.ext
    intro c
    change f c = 0
    rw [← functional_coordinates f c]
    apply Finset.sum_eq_zero
    intro i _
    have hi : f (Pi.single i 1) = 0 :=
      (algebraMap C E).injective ((congrFun hz i).trans (map_zero _).symm)
    rw [hi,mul_zero]
  intro he
  exact hvn (by simpa only [he,Submodule.mem_bot] using hv)

end
end BinomialPowerSums.ConstantCoordinates
