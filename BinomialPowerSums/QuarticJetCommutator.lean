import BinomialPowerSums.QuarticJetSeed

/-! # Partial derivatives of the first integral

On the algebraic closure of the seed field in the Laurent field the
commutation rules follow from checking the two independent generators.
The two partials can be chosen on the entire ambient field. Their values
on transcendental elements outside the seed field are immaterial.
-/

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- Partial differentiation in the Riccati coordinate and Euler
differentiation in the seed, respectively. -/
structure Partials where
  P : Derivation ℤ L L
  U : Derivation ℤ L L
  pbase : Over P
  ubase : Over U
  pt : P t = 1
  pf : P f = 0
  ut : U t = 0
  uf : U f = f

theorem partials_exist : Nonempty Partials := by
  obtain ⟨D,ht,hd⟩ := partial_exists t_transcendental
  obtain ⟨Q,hf,hq⟩ := partial_exists f_transcendental
  have hq' : Over Q := fun c ↦ hq (algebraMap K (IntermediateField.adjoin K {t}) c)
  have hqt : Q t = 0 := hq (IntermediateField.AdjoinSimple.gen K t)
  refine ⟨D - (D f) • Q, f • Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [Derivation.sub_apply,Derivation.smul_apply,hd c,hq' c,smul_zero,sub_zero]
  · intro c
    simp only [Derivation.smul_apply,hq' c,smul_zero]
  · simp [ht,hqt]
  · simp [hf,smul_eq_mul]
  · simp [hqt]
  · simp [hf,smul_eq_mul]

namespace Partials

variable (d : Partials)

theorem P_alg {y : L} (hy : IsAlgebraic S y) : IsAlgebraic S (d.P y) :=
  d.pbase.alg_deriv (d.pf ▸ S.zero_mem) (d.pt ▸ S.one_mem) hy

theorem δU {y : L} (hy : IsAlgebraic S y) : δ (d.U y) = d.U (δ y) := by
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply]
  apply d.ubase.comm.alg _ hy
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · rw [Derivation.commutator_apply,d.uf,δ_f,d.U.leibniz,d.uf,d.ut]
    simp [smul_eq_mul]
  · rw [Derivation.commutator_apply,d.ut,map_zero,δ_t,map_sub,map_sub,d.ubase.b_zero,
      d.U.leibniz,d.ubase.a_zero,d.U.leibniz_div,d.U.leibniz_pow,d.ut,deriv_ofNat d.U 2]
    simp

theorem UP {y : L} (hy : IsAlgebraic S y) : d.U (d.P y) = d.P (d.U y) := by
  have hb : Over ⁅d.U,d.P⁆ := by
    intro c
    rw [Derivation.commutator_apply,d.pbase c,d.ubase c,map_zero,map_zero,sub_zero]
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply]
  apply hb.alg _ hy
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · rw [Derivation.commutator_apply,d.pf,d.uf,d.pf,map_zero,sub_zero]
  · rw [Derivation.commutator_apply,d.pt,d.ut,map_zero,Derivation.map_one_eq_zero,sub_zero]

theorem δP {y : L} (hy : IsAlgebraic S y) :
    δ (d.P y) = d.P (δ y) + (a+t)*d.P y - d.U y := by
  let A := ⁅δ,d.P⁆ - (a+t) • d.P + d.U
  have hb : Over A := by
    intro c
    simp only [A,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
      d.pbase c,d.ubase c,d.pbase.comm c,smul_zero,sub_zero,add_zero]
  have hz : A y = 0 := by
    apply hb.alg _ hy
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · simp only [A,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
        Derivation.commutator_apply,d.pf,d.uf,δ_f,d.P.leibniz,d.pt,smul_eq_mul,map_zero]
      ring
    · simp only [A,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
        d_t d.pbase d.pt,d.pt,d.ut,smul_eq_mul,mul_one,sub_self,add_zero]
  simp only [A,Derivation.add_apply,Derivation.sub_apply,Derivation.smul_apply,
    Derivation.commutator_apply,smul_eq_mul] at hz
  linear_combination hz

end Partials
end
end BinomialPowerSums.QuarticJet
