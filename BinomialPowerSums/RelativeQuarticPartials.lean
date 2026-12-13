import BinomialPowerSums.QuarticJetSteps

/-! # Partial derivatives above an auxiliary differential field

Fix an arbitrary set of extra Laurent generators. Its field over the
rational functions is assumed stable under Euler differentiation.
The two partial derivations kill this field, so their commutation laws
remain valid over the relative algebraic closure of the seed coordinates.
-/

namespace BinomialPowerSums.QuarticJet.Relative

open PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def base (A : Set L) : IntermediateField K L := field (A ∪ {f,t})

variable {A : Set L}

theorem f_mem (A : Set L) : f ∈ base A :=
  IntermediateField.subset_adjoin K (A ∪ {f,t}) (.inr (by simp))

theorem t_mem (A : Set L) : t ∈ base A :=
  IntermediateField.subset_adjoin K (A ∪ {f,t}) (.inr (by simp))

theorem comm_zero {D : Derivation ℤ L L}
    (hδ : ∀ z ∈ A, δ z ∈ field A) (hD : ∀ z ∈ field A, D z = 0)
    {z : L} (hz : z ∈ A) : ⁅δ,D⁆ z = 0 := by
  rw [Derivation.commutator_apply,hD _ (IntermediateField.subset_adjoin K A hz),map_zero,
    hD _ (hδ _ hz),sub_zero]

/-- Both partials preserve the auxiliary generators and annihilate
all rational functions. -/
structure Pair (A : Set L) where
  P : Derivation ℤ L L
  U : Derivation ℤ L L
  pbase : Over P
  ubase : Over U
  pt : P t = 1
  pf : P f = 0
  ut : U t = 0
  uf : U f = f
  pA : ∀ z ∈ field A, P z = 0
  uA : ∀ z ∈ field A, U z = 0
  stable : ∀ z ∈ A, δ z ∈ field A

private theorem partial_aux {z y : L}
    (ht : Transcendental (IntermediateField.adjoin (field A) {z}) y) :
    ∃ D : Derivation ℤ L L, Over D ∧ D y = 1 ∧ D z = 0 ∧ ∀ w ∈ field A, D w = 0 := by
  obtain ⟨D,hD,hd⟩ := partial_exists ht
  have he (w : L) (hw : w ∈ field A) : D w = 0 :=
    hd (algebraMap (field A) (IntermediateField.adjoin (field A) {z}) ⟨w,hw⟩)
  exact ⟨D,fun c ↦ he _ ((field A).algebraMap_mem c),hD,
    hd (IntermediateField.AdjoinSimple.gen (field A) z),he⟩

theorem pair_exists (hδ : ∀ z ∈ A, δ z ∈ field A)
    (hi : AlgebraicIndependent (field A) ![f,t]) : Nonempty (Pair A) := by
  have ht : Transcendental (IntermediateField.adjoin (field A) {f}) t := by
    have h := hi.transcendental_adjoin (s := {(0 : Fin 2)}) (i := (1 : Fin 2)) (by decide)
    rw [Set.image_singleton] at h
    exact IntermediateField.transcendental_adjoin_iff.mpr h
  have hf : Transcendental (IntermediateField.adjoin (field A) {t}) f := by
    have h := hi.transcendental_adjoin (s := {(1 : Fin 2)}) (i := (0 : Fin 2)) (by decide)
    rw [Set.image_singleton] at h
    exact IntermediateField.transcendental_adjoin_iff.mpr h
  obtain ⟨P,hp,hpt,hpf,hPA⟩ := partial_aux ht
  obtain ⟨Q,hq,hqf,hqt,hQA⟩ := partial_aux hf
  refine ⟨P,f • Q,hp,?_,hpt,hpf,?_,?_,hPA,?_,hδ⟩
  · intro c
    rw [Derivation.smul_apply,hq c,smul_zero]
  · rw [Derivation.smul_apply,hqt,smul_zero]
  · rw [Derivation.smul_apply,hqf,smul_eq_mul,mul_one]
  · intro z hz
    rw [Derivation.smul_apply,hQA _ hz,smul_zero]

namespace Pair

variable (d : Pair A)

theorem P_alg {y : L} (hy : IsAlgebraic (base A) y) : IsAlgebraic (base A) (d.P y) := by
  let B := (algebraicClosure (base A) L).restrictScalars K
  have hle : base A ≤ B := fun z hz ↦ (algebraicClosure (base A) L).algebraMap_mem ⟨z,hz⟩
  have hs : StableBase K d.P := fun c ↦ ⟨0, by rw [d.pbase c,map_zero]⟩
  have hm : ∀ z ∈ base A, d.P z ∈ B := by
    intro z hz
    refine deriv_adjoin_mem d.P hs hle ?_ hz
    rintro r (hr|hr)
    · rw [d.pA r (IntermediateField.subset_adjoin K A hr)]
      exact B.zero_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl
    · rw [d.pf]; exact B.zero_mem
    · rw [d.pt]; exact B.one_mem
  exact mem_algebraicClosure_iff.mp
    (deriv_mem_of_isAlgebraic d.P hle hm (mem_algebraicClosure_iff.mpr hy) hy)

theorem δU {y : L} (hy : IsAlgebraic (base A) y) : δ (d.U y) = d.U (δ y) := by
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply]
  apply d.ubase.comm.alg _ hy
  rintro z (hz|hz)
  · exact comm_zero d.stable d.uA hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · rw [Derivation.commutator_apply,d.uf,δ_f,d.U.leibniz,d.uf,d.ut]
    simp [smul_eq_mul]
  · rw [Derivation.commutator_apply,d.ut,map_zero,δ_t,map_sub,map_sub,d.ubase.b_zero,
      d.U.leibniz,d.ubase.a_zero,d.U.leibniz_div,d.U.leibniz_pow,d.ut,deriv_ofNat d.U 2]
    simp

theorem UP {y : L} (hy : IsAlgebraic (base A) y) : d.U (d.P y) = d.P (d.U y) := by
  have hb : Over ⁅d.U,d.P⁆ := by
    intro c
    rw [Derivation.commutator_apply,d.pbase c,d.ubase c,map_zero,map_zero,sub_zero]
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply]
  apply hb.alg _ hy
  rintro z (hz|hz)
  · have hm := IntermediateField.subset_adjoin K A hz
    rw [Derivation.commutator_apply,d.pA z hm,d.uA z hm,map_zero,map_zero,sub_zero]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · rw [Derivation.commutator_apply,d.pf,d.uf,d.pf,map_zero,sub_zero]
  · rw [Derivation.commutator_apply,d.pt,d.ut,map_zero,Derivation.map_one_eq_zero,sub_zero]

theorem δP {y : L} (hy : IsAlgebraic (base A) y) :
    δ (d.P y) = d.P (δ y) + (a+t)*d.P y - d.U y := by
  let C := ⁅δ,d.P⁆ - (a+t) • d.P + d.U
  have hb : Over C := by
    intro c
    simp only [C,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
      d.pbase c,d.ubase c,d.pbase.comm c,smul_zero,sub_zero,add_zero]
  have hz : C y = 0 := by
    apply hb.alg _ hy
    rintro z (hz|hz)
    · have hm := IntermediateField.subset_adjoin K A hz
      simp only [C,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
        comm_zero d.stable d.pA hz,d.pA z hm,d.uA z hm,smul_zero,sub_zero,add_zero]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · simp only [C,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
        Derivation.commutator_apply,d.pf,d.uf,δ_f,d.P.leibniz,d.pt,smul_eq_mul,map_zero]
      ring
    · simp only [C,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
        d_t d.pbase d.pt,d.pt,d.ut,smul_eq_mul,mul_one,sub_self,add_zero]
  simp only [C,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
    Derivation.commutator_apply,smul_eq_mul] at hz
  linear_combination hz

end Pair
end
end BinomialPowerSums.QuarticJet.Relative
