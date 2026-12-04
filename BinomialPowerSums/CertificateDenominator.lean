import BinomialPowerSums.CertificateOperator
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Finite poles of a rational binomial certificate -/

namespace BinomialPowerSums.RationalCertificate

open Polynomial
noncomputable section

private theorem finite_orbit_hits {E : Type*} {S : Set E} (hS : S.Finite) (g : ℕ → E)
    (hg : Function.Injective g) (h0 : g 0 ∈ S) (a : E)
    (hnext : ∀ n, g n ∈ S → g n ≠ a → g (n+1) ∈ S) : ∃ n, g n = a := by
  by_contra! h
  have stay (n : ℕ) : g n ∈ S := by
    induction n with
    | zero => exact h0
    | succ k ih => exact hnext k ih (h k)
  exact (Set.infinite_range_of_injective hg) (hS.subset (Set.range_subset_iff.mpr stay))

private theorem shift_polynomial_identity (ε : K) (r L : ℕ) (H : F) (Z : K[X])
    (h : RatFunc.C ε * emb ((C (row+(L:K))-X)^r) * translate H - emb ((X+1)^r)*H = emb Z) :
    C ε * (C (row+(L:K))-X)^r * taylor 1 H.num * H.denom -
      (X+1)^r * H.num * taylor 1 H.denom = Z * H.denom * taylor 1 H.denom := by
  apply (RatFunc.algebraMap_injective K)
  have hD : emb H.denom ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr H.denom_ne_zero
  have hD' : emb (taylor 1 H.denom) ≠ 0 := by
    rw [← translate_emb]
    exact (map_ne_zero translate).mpr hD
  have hn := RatFunc.num_div_denom H
  change emb H.num / emb H.denom = H at hn
  conv at h => lhs; rw [← hn,map_div₀,translate_emb,translate_emb]
  simp only [map_sub,map_mul,RatFunc.algebraMap_C]
  field_simp [hD,hD'] at h
  linear_combination h

/-- After the binomial pole factors have been cleared, no finite poles can
remain. Otherwise the first and last poles in an integer-translation orbit
would force the independent row variable to equal a rational integer. -/
theorem polynomial_of_weighted_difference {ε : K} (hε : ε ≠ 0) (r L : ℕ) (H : F) (Z : K[X])
    (h : RatFunc.C ε * emb ((C (row+(L:K))-X)^r) * translate H - emb ((X+1)^r)*H = emb Z) :
    ∃ A : K[X], H = emb A := by
  classical
  let E := AlgebraicClosure K
  let D := H.denom
  let N := H.num
  let S := D.rootSet E
  let ρ : E := algebraMap K E (row+L)
  have hD : D ≠ 0 := H.denom_ne_zero
  have mem (x : E) : x ∈ S ↔ aeval x D = 0 := (mem_rootSet.trans (and_iff_right hD))
  have hN {x : E} (hx : x ∈ S) : aeval x N ≠ 0 := by
    intro hNx
    obtain ⟨A,B,hAB⟩ := RatFunc.isCoprime_num_denom H
    change A*N+B*D = 1 at hAB
    have hh := congrArg (aeval x) hAB
    simp [hNx,(mem x).mp hx] at hh
  have eval_shift (P : K[X]) (x : E) : aeval x (taylor 1 P) = aeval (x+1) P := by
    simp [taylor_apply,aeval_comp]
  have eqn (x : E) :
      algebraMap K E ε * (ρ-x)^r * aeval (x+1) N * aeval x D -
        (x+1)^r * aeval x N * aeval (x+1) D = aeval x Z * aeval x D * aeval (x+1) D := by
    simpa only [map_sub,map_mul,map_pow,map_add,aeval_X,aeval_C,map_one,eval_shift,ρ,D,N] using
      congrArg (aeval x) (shift_polynomial_identity ε r L H Z h)
  have forward (x : E) (hx : x ∈ S) (hn : x ≠ -1) : x+1 ∈ S := by
    apply (mem _).mpr
    have hh := eqn x
    rw [(mem x).mp hx] at hh
    simp only [mul_zero,zero_mul,zero_sub,neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (pow_ne_zero _ (by intro hzero; apply hn; linear_combination hzero)) (hN hx))
  have backward (x : E) (hx : x ∈ S) (hn : x ≠ ρ+1) : x-1 ∈ S := by
    apply (mem _).mpr
    have hh := eqn (x-1)
    rw [sub_add_cancel,(mem x).mp hx] at hh
    simp only [mul_zero,sub_zero] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    refine mul_ne_zero (mul_ne_zero (by simpa using (algebraMap K E).injective.ne hε) (pow_ne_zero _ ?_)) (hN hx)
    exact sub_ne_zero.mpr (by intro z; apply hn; linear_combination -z)
  have empty (x : E) (hx : x ∈ S) : False := by
    obtain ⟨a,ha⟩ := finite_orbit_hits (D.rootSet_finite E) (fun k : ℕ ↦ x+k)
      (fun i j hij ↦ Nat.cast_injective (add_left_cancel hij)) (by simpa using hx) (-1)
      (fun k hh hne ↦ by simpa [Nat.cast_succ,add_assoc] using forward (x+k) hh hne)
    obtain ⟨b,hb⟩ := finite_orbit_hits (D.rootSet_finite E) (fun k : ℕ ↦ x-k)
      (fun i j hij ↦ Nat.cast_injective (sub_right_inj.mp hij)) (by simpa using hx) (ρ+1)
      (fun k hh hne ↦ by simpa [Nat.cast_succ,sub_add_eq_sub_sub] using backward (x-k) hh hne)
    have hm : row = RatFunc.C (-(a+b+L+2:ℚ)) := by
      apply (algebraMap K E).injective
      simp only [map_neg,map_add,map_natCast,map_ofNat]
      dsimp [ρ] at hb
      push_cast at ha hb ⊢
      linear_combination ha-hb
    have ht := congrArg RatFunc.intDegree hm
    change (RatFunc.X:K).intDegree = (RatFunc.C _).intDegree at ht
    rw [RatFunc.intDegree_X,RatFunc.intDegree_C] at ht
    omega
  have hn : D.degree = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero E D hh
    exact empty x ((mem x).mpr hx)
  have h1 : D = 1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom H) (natDegree_eq_of_degree_eq_some hn)
  refine ⟨N,?_⟩
  have hh := RatFunc.num_div_denom H
  change emb N / emb D = H at hh
  simpa [h1] using hh.symm

end
end BinomialPowerSums.RationalCertificate
