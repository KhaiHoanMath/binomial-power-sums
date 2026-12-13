import BinomialPowerSums.RelativeQuarticPrimitive

/-! # Three successive quartic increments over the relative seed field

Over a differential auxiliary field only two inputs are needed. The
quartic seed and its Riccati coordinate must be independent, and the
second companion must be transcendental over their compositum. Partial
differentiation and the local residue obstructions then give the three
additional independent coordinates.
-/

namespace BinomialPowerSums.QuarticJet.Relative

open PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {A : Set L}

theorem base_le (A s : Set L) : field A ≤ field (A ∪ s) :=
  IntermediateField.adjoin.mono _ _ _ Set.subset_union_left

theorem v_transcendental (hδ : ∀ z ∈ A, δ z ∈ field A) (htj : Transcendental (base A) j) :
    Transcendental (field (A ∪ {j,f,t})) v := by
  obtain ⟨D,hd,hj,hD⟩ := over_partial htj
  have hDA (z : L) (hz : z ∈ field A) : D z = 0 := hD z (base_le A {f,t} hz)
  have hf := hD f (f_mem A)
  have ht := hD t (t_mem A)
  have hc := seed_comm hd hf ht
  intro halg
  have hcj : ⁅δ,D⁆ j = 0 := by
    obtain ⟨c,h⟩ := δ_j
    rw [Derivation.commutator_apply,hj,Derivation.map_one_eq_zero,h,D.leibniz,hd c,hf]
    simp
  have hcv : ⁅δ,D⁆ v = 0 := by
    apply hd.comm.alg _ halg
    rintro y (hy|hy)
    · exact comm_zero hδ hDA hy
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

theorem last_transcendental (hδ : ∀ z ∈ A, δ z ∈ field A)
    (htv : Transcendental (field (A ∪ {j,f,t})) v) :
    Transcendental (field (A ∪ {v,j,f,t})) h := by
  obtain ⟨D,hd,hv,hD⟩ := over_partial htv
  have hDA (z : L) (hz : z ∈ field A) : D z = 0 := hD z (base_le A {j,f,t} hz)
  have hf := hD f (IntermediateField.subset_adjoin K (A ∪ {j,f,t}) (.inr (by simp)))
  have ht := hD t (IntermediateField.subset_adjoin K (A ∪ {j,f,t}) (.inr (by simp)))
  have hj := hD j (IntermediateField.subset_adjoin K (A ∪ {j,f,t}) (.inr (by simp)))
  have hc := seed_comm hd hf ht
  let C := ⁅δ,D⁆ - a • D
  have hA : Over C := by
    intro c
    simp only [C,Derivation.sub_apply,Derivation.smul_apply,hd.comm c,hd c,smul_zero,sub_zero]
  have hcj : ⁅δ,D⁆ j = 0 := by
    obtain ⟨c,h⟩ := δ_j
    rw [Derivation.commutator_apply,hj,map_zero,h,D.leibniz,hd c,hf]
    simp
  have hcv : ⁅δ,D⁆ v = a := by
    rw [Derivation.commutator_apply,hv,Derivation.map_one_eq_zero,δ_v,map_sub,D.leibniz_div,
      D.leibniz,D.leibniz,hd.p_zero,hd.a_zero,hf,hj,hv]
    simp [smul_eq_mul]
  intro halg
  have hz : C h = 0 := by
    apply hA.alg _ halg
    rintro y (hy|hy)
    · have hm := IntermediateField.subset_adjoin K A hy
      simp only [C,Derivation.sub_apply,Derivation.smul_apply,comm_zero hδ hDA hy,
        hDA _ hm,smul_zero,sub_zero]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl <;>
      simp only [C,Derivation.sub_apply,Derivation.smul_apply,hv,hj,hf,ht,
        hcv,hcj,hc.1,hc.2,smul_eq_mul,mul_one,mul_zero,sub_self]
  have he : D (δ h) = 1/f := by
    rw [δ_h,D.leibniz_div,hv,hf]
    simp only [smul_eq_mul]
    field_simp [f_ne]
    ring
  simp only [C,Derivation.sub_apply,Derivation.smul_apply,Derivation.commutator_apply,he,
    smul_eq_mul] at hz
  apply no_plus (y := D h)
  linear_combination hz

private theorem prepend {n : ℕ} {y : Fin n → L} {z : L} {s : Set L}
    (hy : AlgebraicIndependent (field A) y) (hz : Transcendental (field (A ∪ s)) z)
    (hs : ∀ i, y i ∈ s) :
    AlgebraicIndependent (field A) (Matrix.vecCons z y) := by
  let B := IntermediateField.extendScalars (base_le A s)
  have hz' : Transcendental B z := hz
  have hm : Set.range y ⊆ Set.range (algebraMap B L) := by
    rintro _ ⟨i,rfl⟩
    have hmem : y i ∈ field (A ∪ s) :=
      IntermediateField.subset_adjoin K (A ∪ s) (.inr (hs i))
    exact ⟨⟨y i,hmem⟩,rfl⟩
  have hj := hy.sumElim_of_tower (S := B) hm
    (y := fun _ : Unit ↦ z) (algebraicIndependent_unique_type_iff.mpr hz')
  let e : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
  have hinj : Function.Injective e := by
    intro i k
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp [e]
  convert! hj.comp e hinj using 1
  funext i
  cases i using Fin.cases <;> rfl

/-- Relative independence of all five quartic coordinates. -/
theorem extend (A : Set L) (hδ : ∀ z ∈ A, δ z ∈ field A)
    (hi : AlgebraicIndependent (field A) ![f,t])
    (hg : Transcendental (field (A ∪ {f,t})) g) :
    AlgebraicIndependent (field A) ![f,t,j,v,h] := by
  have hj := j_transcendental hδ hi hg
  have hv := v_transcendental hδ hj
  have hh := last_transcendental hδ hv
  have h₃ : AlgebraicIndependent (field A) ![j,f,t] := prepend (s := {f,t}) hi hj (by
    intro i; fin_cases i <;> simp)
  have h₄ : AlgebraicIndependent (field A) ![v,j,f,t] := prepend h₃ hv (by
    intro i; fin_cases i <;> simp)
  have h₅ : AlgebraicIndependent (field A) ![h,v,j,f,t] := prepend h₄ hh (by
    intro i; fin_cases i <;> simp)
  let e : Fin 5 → Fin 5 := ![3,4,2,1,0]
  have hinj : Function.Injective e := by decide
  convert! h₅.comp e hinj using 1
  funext i
  fin_cases i <;> rfl

end
end BinomialPowerSums.QuarticJet.Relative
