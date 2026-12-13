import BinomialPowerSums.QuarticJetPrimitive

/-! # Two further increments over the primitive

Partial differentiation with respect to each new coordinate forces a
forbidden value of the residue if the next coordinate is algebraic.
-/

namespace BinomialPowerSums.QuarticJet

open PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def R : IntermediateField K L := IntermediateField.adjoin K {j,f,t}
def W : IntermediateField K L := IntermediateField.adjoin K {v,j,f,t}

theorem over_partial {A : IntermediateField K L} {z : L} (hz : Transcendental A z) :
    ∃ D : Derivation ℤ L L, Over D ∧ D z = 1 ∧ ∀ y ∈ A, D y = 0 := by
  obtain ⟨D,hD,hA⟩ := partial_exists hz
  exact ⟨D,fun c ↦ hA (algebraMap K A c),hD,fun y hy ↦ hA ⟨y,hy⟩⟩

theorem seed_comm {D : Derivation ℤ L L} (hd : Over D) (hf : D f = 0) (ht : D t = 0) :
    ⁅δ,D⁆ f = 0 ∧ ⁅δ,D⁆ t = 0 := by
  constructor
  · rw [Derivation.commutator_apply,hf,map_zero,δ_f,D.leibniz,hf,ht]
    simp
  · rw [Derivation.commutator_apply,ht,map_zero,δ_t,map_sub,map_sub,hd.b_zero,
      D.leibniz,hd.a_zero,D.leibniz_div,D.leibniz_pow,ht,deriv_ofNat D 2]
    simp

theorem v_transcendental : Transcendental R v := by
  obtain ⟨D,hd,hj,hD⟩ := over_partial j_transcendental
  have hf := hD f f_mem
  have ht := hD t t_mem
  have hc := seed_comm hd hf ht
  intro halg
  have hcj : ⁅δ,D⁆ j = 0 := by
    obtain ⟨c,h⟩ := δ_j
    rw [Derivation.commutator_apply,hj,Derivation.map_one_eq_zero,h,D.leibniz,hd c,hf]
    simp
  have hcv : ⁅δ,D⁆ v = 0 := by
    apply hd.comm.alg _ halg
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl
    · exact hcj
    · exact hc.1
    · exact hc.2
  rw [Derivation.commutator_apply,sub_eq_zero] at hcv
  apply no_minus (y := D v)
  rw [hcv,δ_v,map_sub,D.leibniz_div,D.leibniz,D.leibniz,hd.p_zero,hd.a_zero,hf,hj]
  simp only [smul_eq_mul]
  field_simp [p_ne,f_ne]
  ring

theorem last_transcendental : Transcendental W h := by
  obtain ⟨D,hd,hv,hD⟩ := over_partial v_transcendental
  have hf := hD f (IntermediateField.subset_adjoin _ _ (by simp))
  have ht := hD t (IntermediateField.subset_adjoin _ _ (by simp))
  have hj := hD j (IntermediateField.subset_adjoin _ _ (by simp))
  have hc := seed_comm hd hf ht
  let A := ⁅δ,D⁆ - a • D
  have hA : Over A := by
    intro c
    simp only [A,Derivation.sub_apply,Derivation.smul_apply,hd.comm c,hd c,smul_zero,sub_zero]
  have hcj : ⁅δ,D⁆ j = 0 := by
    obtain ⟨c,h⟩ := δ_j
    rw [Derivation.commutator_apply,hj,map_zero,h,D.leibniz,hd c,hf]
    simp
  have hcv : ⁅δ,D⁆ v = a := by
    rw [Derivation.commutator_apply,hv,Derivation.map_one_eq_zero,δ_v,map_sub,D.leibniz_div,
      D.leibniz,D.leibniz,hd.p_zero,hd.a_zero,hf,hj,hv]
    simp [smul_eq_mul]
  intro halg
  have hz : A h = 0 := by
    apply hA.alg _ halg
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl <;>
      simp only [A,Derivation.sub_apply,Derivation.smul_apply,hv,hj,hf,ht,
        hcv,hcj,hc.1,hc.2,smul_eq_mul,mul_one,mul_zero,sub_self]
  have he : D (δ h) = 1/f := by
    rw [δ_h,D.leibniz_div,hv,hf]
    simp only [smul_eq_mul]
    field_simp [f_ne]
    ring
  simp only [A,Derivation.sub_apply,Derivation.smul_apply,Derivation.commutator_apply,he,
    smul_eq_mul] at hz
  apply no_plus (y := D h)
  linear_combination hz

end
end BinomialPowerSums.QuarticJet
