import BinomialPowerSums.QuarticJetSteps

/-! # Separating the two ordinary logarithmic derivatives

Assume the quartic seed is transcendental over the two cubic seed jets.
A dependence of the two logarithmic derivatives would force the square
of the change of Riccati coordinate, multiplied by the quotient of two
Wronskian factors, to be constant. Partial differentiation in the quartic
seed contradicts constancy.
-/

namespace BinomialPowerSums.QuarticJet.LogPair

open PowerSeries PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev y := emb cubic
def A := inc (Xr*((1+Xr)*(1-8*Xr)))
def B := inc (2+8*Xr)
def r := A * laurentD y / y
def c := x/A

theorem eq_y : series (ordinaryCompanion 3 0) = y := by
  unfold series y
  apply congrArg emb
  ext n
  simp [cubic]


private theorem A_ne : A ≠ 0 := by
  rw [A,map_mul,inc_Xr,map_mul,map_add,map_one,map_sub,map_one,map_mul,map_ofNat,inc_Xr]
  have hp : emb ((1+X)*(1-8*X)) ≠ 0 := by
    apply (map_ne_zero_iff _ emb_injective).mpr
    intro h
    have he := congrArg constantCoeff h
    simp at he
  rw [map_mul,map_add,map_one,map_sub,map_one,map_mul,map_ofNat] at hp
  exact mul_ne_zero x_ne hp

private theorem δ_y : δ y = c*r*y := by
  have hy : y ≠ 0 := cubic_nonzero
  rw [δ,Derivation.smul_apply,smul_eq_mul,c,r]
  field_simp [A_ne]

private theorem δ_r : δ r = x*B - c*r^2 := by
  have ha : laurentD (A * laurentD y) = B*y := cubic_self_adjoint
  have hy : y ≠ 0 := cubic_nonzero
  rw [δ,Derivation.smul_apply,smul_eq_mul,c,r,laurentD.leibniz_div,ha]
  simp only [smul_eq_mul]
  field_simp [A_ne]

private theorem r_trans : Transcendental K r := by
  have ht : Transcendental K (laurentD (series (ordinaryCompanion 3 0)) /
      series (ordinaryCompanion 3 0)) := LucasRelations.seed_log_transcendental (.ordinary 0)
  rw [eq_y] at ht
  intro hr
  apply ht
  rw [show laurentD y / y = A⁻¹*r by rw [r,← mul_div_assoc,inv_mul_cancel_left₀ A_ne]]
  exact (isAlgebraic_algebraMap (Xr*((1+Xr)*(1-8*Xr)))).inv.mul hr

private theorem δ_change {P : Derivation ℤ L L} (hp : Over P) (hr : P r = 1)
    (ht : IsAlgebraic (IntermediateField.adjoin K {r}) t) :
    δ (P t) = (2*c*r-a-t) * P t := by
  let U := ⁅δ,P⁆ - (2*c*r) • P
  have hu : Over U := by
    intro q
    simp only [U,Derivation.sub_apply,Derivation.smul_apply,hp q,hp.comm q,smul_zero,sub_zero]
  have hx : P x = 0 := by rw [← inc_Xr,hp]
  have hc : P c = 0 := by
    rw [c,P.leibniz_div,hx,A,hp]
    simp
  have hz : U t = 0 := by
    apply hu.alg _ ht
    rintro _ (rfl : _ = r)
    simp only [U,Derivation.sub_apply,Derivation.smul_apply,Derivation.commutator_apply,
      hr,Derivation.map_one_eq_zero,δ_r,map_sub,P.leibniz,hx,hc,P.leibniz_pow,
      show P B = 0 from hp _,smul_eq_mul]
    norm_num
    ring
  simp only [U,Derivation.sub_apply,Derivation.smul_apply,Derivation.commutator_apply,
    δ_t,map_sub,P.leibniz,P.leibniz_div,P.leibniz_pow,hp.a_zero,hp.b_zero,smul_eq_mul,
    deriv_ofNat P 2] at hz
  norm_num at hz
  linear_combination hz

private theorem change_ne {P : Derivation ℤ L L} (hp : Over P) (hr : P r = 1)
    (ht : IsAlgebraic (IntermediateField.adjoin K {r}) t) : P t ≠ 0 := by
  obtain ⟨Q,hQ,hq⟩ := partial_exists t_transcendental
  let U := Q - Q r • P
  have hu : Over U := by
    intro k
    simp only [U,Derivation.sub_apply,Derivation.smul_apply,hq k,hp k,smul_zero,sub_zero]
  have hz : U t = 0 := by
    apply hu.alg _ ht
    rintro _ (rfl : _ = r)
    simp [U,hr,smul_eq_mul]
  intro h
  simp [U,h,hQ] at hz

private theorem δ_constant {z : L} (hz : δ z = (2*c*r-a-t)*z) :
    δ (p*z^2*f^2/y^4) = 0 := by
  rw [δ.leibniz_div]
  simp only [Derivation.leibniz,Derivation.leibniz_pow,hz,δ_p',δ_f,δ_y,smul_eq_mul]
  ring

/-- Separation of the two logarithmic derivatives needs a single extra
seed, beyond the two jets of the cubic. -/
theorem t_over_r (hf : Transcendental (IntermediateField.adjoin K {y,laurentD y}) f) :
    Transcendental (IntermediateField.adjoin K {r}) t := by
  obtain ⟨P,hr,hp⟩ := partial_exists r_trans
  obtain ⟨D,hd,hf',hD⟩ := over_partial hf
  have hy := hD y (IntermediateField.subset_adjoin _ _ (by simp))
  have hy' := hD (laurentD y) (IntermediateField.subset_adjoin _ _ (by simp))
  have hdr : D r = 0 := by
    rw [r,D.leibniz_div,D.leibniz,hy,hy',A,hd]
    simp
  intro ht
  have hdt : D t = 0 := hd.alg (by rintro _ (rfl : _ = r); exact hdr) ht
  have hz : D (P t) = 0 := by
    have hcomm : Over ⁅D,P⁆ := by
      intro k
      rw [Derivation.commutator_apply,hd k,show P (inc k) = 0 from hp k,map_zero,map_zero,sub_zero]
    have h' : ⁅D,P⁆ t = 0 := by
      apply hcomm.alg _ ht
      rintro _ (rfl : _ = r)
      rw [Derivation.commutator_apply,hr,hdr,Derivation.map_one_eq_zero,map_zero,sub_zero]
    rwa [Derivation.commutator_apply,hdt,map_zero,sub_zero] at h'
  obtain ⟨q,hq⟩ := laurent_constant (δ_constant (δ_change hp hr ht))
  have hc := congrArg D hq
  change D _ = D (inc q) at hc
  rw [hd q,D.leibniz_div] at hc
  simp only [Derivation.leibniz,Derivation.leibniz_pow,hd.p_zero,hz,hf',hy,smul_eq_mul] at hc
  have hn := change_ne hp hr ht
  have hy₀ : y ≠ 0 := cubic_nonzero
  norm_num [hy₀,p_ne,f_ne,hn] at hc

abbrev cubicLog := laurentD y / y
abbrev quarticLog := laurentD f / f

theorem log_independent (hf : Transcendental (IntermediateField.adjoin K {y,laurentD y}) f) :
    AlgebraicIndependent K ![cubicLog,quarticLog] := by
  have hi : AlgebraicIndependent K ![r,t] := by
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image 1]
    constructor
    · let : Subsingleton {i : Fin 2 // i ≠ 1} :=
        ⟨by rintro ⟨i,hi⟩ ⟨k,hk⟩; apply Subtype.ext; dsimp; omega⟩
      exact (algebraicIndependent_singleton_iff (⟨0,by decide⟩ : {i : Fin 2 // i ≠ 1})).mpr r_trans
    · rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext i; fin_cases i <;> simp,Set.image_singleton]
      exact IntermediateField.transcendental_adjoin_iff.mp (t_over_r hf)
  let E := Algebra.adjoin K (Set.range ![cubicLog,quarticLog])
  have hc : cubicLog ∈ E := Algebra.subset_adjoin (Set.mem_range_self (0 : Fin 2))
  have hq : quarticLog ∈ E := Algebra.subset_adjoin (Set.mem_range_self (1 : Fin 2))
  apply independent_of_mem_adjoin hi
  intro i
  fin_cases i
  · change r ∈ E
    rw [r,mul_div_assoc]
    exact E.mul_mem (E.algebraMap_mem _) hc
  · change t ∈ E
    rw [t,δ,Derivation.smul_apply,smul_eq_mul,mul_div_assoc,← inc_Xr]
    exact E.mul_mem (E.algebraMap_mem _) hq

theorem from_three (ha : AlgebraicIndependent K ![y,laurentD y,f]) :
    AlgebraicIndependent K ![cubicLog,quarticLog] := by
  apply log_independent
  apply IntermediateField.transcendental_adjoin_iff.mpr
  have h' := ha.transcendental_adjoin (i := 2) (s := {0,1}) (by decide)
  rw [Set.image_insert_eq, Set.image_singleton] at h'
  exact h'

end
end BinomialPowerSums.QuarticJet.LogPair
