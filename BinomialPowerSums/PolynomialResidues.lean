import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Vanishing sum of the residues at equally spaced poles

Partial fraction remainders at poles of multiplicity `d+1` have degree at
most `d`. Their top coefficients sum to zero by comparing the top
coefficient of the cleared proper fraction. Taylor expansion identifies
these coefficients with the local residues. All identities are formal.
-/

namespace BinomialPowerSums.OddBoundary

open Finset Polynomial

private abbrev S := PowerSeries ℚ

noncomputable section

private def translate (a : ℚ) : Polynomial ℚ →+* S :=
  (PowerSeries.rescale (-1 : ℚ)).comp
    ((Polynomial.coeToPowerSeries.ringHom : Polynomial ℚ →+* S).comp (taylorAlgHom a).toRingHom)

private theorem rescale_const (b : ℚ) :
    PowerSeries.rescale (-1:ℚ) (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale,PowerSeries.coeff_C]

private theorem translate_linear (a b : ℚ) :
    translate a (X-C b) = PowerSeries.C (a-b) - PowerSeries.X := by
  simp [translate, sub_eq_add_neg,rescale_const]
  ring

private theorem translate_const (a b : ℚ) : translate a (C b) = PowerSeries.C b := by
  simp [translate,rescale_const]

private theorem translate_top (a : ℚ) (P : Polynomial ℚ) (d : ℕ) (hd : P.natDegree ≤ d) :
    PowerSeries.coeff d (translate a P) = (-1:ℚ)^d * P.coeff d := by
  change PowerSeries.coeff d (PowerSeries.rescale (-1:ℚ) (taylor a P : S)) = _
  rw [PowerSeries.coeff_rescale,Polynomial.coeff_coe]
  congr 1
  rcases hd.eq_or_lt with h|h
  · rw [← h, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by simpa using h)]

/-- Sum of all local residues vanishes for a constant numerator and poles of
multiplicity `d+1 ≥ 2`. The local coordinate is the negative displacement
from each pole, matching the binomial deformation convention. -/
theorem sum_residue_coeff_zero (N d : ℕ) (hd : 0 < d) (A : ℚ)
    (F : Fin (N+1) → S)
    (h : ∀ i, F i * ∏ j ∈ univ.erase i,
      (PowerSeries.C ((i.val:ℚ)-(j.val:ℚ)) - PowerSeries.X)^(d+1) = PowerSeries.C A) :
    ∑ i, PowerSeries.coeff d (F i) = 0 := by
  classical
  let g (i : Fin (N+1)) := (X - C (i.val : ℚ))^(d+1)
  let D (T : Finset (Fin (N+1))) := ∏ i ∈ T, g i
  let E (i : Fin (N+1)) := D (univ.erase i)
  have hg (i : Fin (N+1)) : (g i).Monic := (monic_X_sub_C _).pow _
  have hD (T) : (D T).Monic := monic_prod_of_monic T _ (fun i _ => hg i)
  have hdeg (T) : (D T).natDegree = T.card*(d+1) := by
    dsimp only [D]
    rw [natDegree_prod_of_monic _ _ (fun i _ => hg i)]
    simp only [g,natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,nsmul_eq_mul,Nat.cast_id]
  have hedeg (i) : (E i).natDegree = N*(d+1) := by simp [E,hdeg]
  have hinj : Function.Injective (fun i : Fin (N+1) => (i.val:ℚ)) := by
    intro i j hij
    apply Fin.ext
    change (i.val:ℚ) = (j.val:ℚ) at hij
    exact_mod_cast hij
  obtain ⟨q,R,hR,he⟩ := eq_quo_mul_prod_add_sum_rem_mul_prod (s := univ) (C A)
    (fun i _ => hg i) (fun i _ j _ hij => (pairwise_coprime_X_sub_C hinj hij).pow)
  change C A = q * D univ + ∑ i, R i * E i at he
  have hRdeg (i) : (R i).natDegree ≤ d := by
    have hi := hR i (mem_univ _)
    have hi' : (R i).degree < ↑(d+1 : ℕ) := by simpa only [g,degree_pow,degree_X_sub_C,nsmul_eq_mul,mul_one] using hi
    by_cases hz : R i = 0
    · simp [hz]
    · rw [degree_eq_natDegree hz, Nat.cast_lt] at hi'
      omega
  have hsum : (∑ i, R i * E i).natDegree ≤ d+N*(d+1) := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (Nat.add_le_add (hRdeg i) (hedeg i).le)
  have hq : q = 0 := by
    by_contra hn
    have he' : q*D univ = C A - ∑ i, R i * E i := by rw [he]; abel
    have hsmall : (q*D univ).natDegree ≤ d+N*(d+1) :=
      he' ▸ (natDegree_sub_le _ _).trans (max_le (by simp) hsum)
    rw [natDegree_mul hn (hD _).ne_zero,hdeg,card_univ,Fintype.card_fin] at hsmall
    nlinarith
  rw [hq,zero_mul,zero_add] at he
  have htop : ∑ i, (R i).coeff d = 0 := by
    have ht := congrArg (fun p : Polynomial ℚ => p.coeff (d+N*(d+1))) he
    simp only [finsetSum_coeff,coeff_C, if_neg (by omega : d+N*(d+1) ≠ 0)] at ht
    convert ht.symm using 1
    apply sum_congr rfl
    intro i _
    rw [coeff_mul_add_eq_of_natDegree_le (hRdeg i) (hedeg i).le, ←hedeg i,
      (hD _).coeff_natDegree, mul_one]
  have hlocal (i : Fin (N+1)) : PowerSeries.coeff d (F i) = (-1:ℚ)^d * (R i).coeff d := by
    let t := translate (i.val:ℚ)
    have htj (j : Fin (N+1)) : t (g j) =
        (PowerSeries.C ((i.val:ℚ)-(j.val:ℚ)) - PowerSeries.X)^(d+1) := by
      simp only [t,g,map_pow,translate_linear]
    have heval : F i * t (E i) = t (C A) := by
      change F i * t (∏ j ∈ univ.erase i, g j) = _
      rw [map_prod]
      simpa only [htj,t,translate_const] using h i
    have hunit : IsUnit (t (E i)) := by
      simp only [E, D,map_prod,htj, PowerSeries.isUnit_iff_constantCoeff,map_prod,map_pow,
        map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,sub_zero,isUnit_iff_ne_zero]
      apply prod_ne_zero_iff.mpr
      intro j hj
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun hij => (mem_erase.mp hj).1 (hinj hij.symm)))
    have hother (j : Fin (N+1)) (hj : j ≠ i) :
        (PowerSeries.X:S)^(d+1) ∣ t (R j * E j) := by
      change _ ∣ t (R j * ∏ k ∈ univ.erase j, g k)
      rw [map_mul,map_prod]
      have hti : (PowerSeries.X:S)^(d+1) ∣ t (g i) := by
        rw [htj,sub_self,map_zero,zero_sub,neg_eq_neg_one_mul,mul_pow]
        exact dvd_mul_left _ _
      have hp : t (g i) ∣ ∏ k ∈ univ.erase j, t (g k) :=
        Finset.dvd_prod_of_mem (fun k : Fin (N+1) => t (g k)) (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)
      exact (hti.trans hp).trans (dvd_mul_left _ _)
    have hdiff : (PowerSeries.X:S)^(d+1) ∣ F i - t (R i) := by
      apply hunit.dvd_mul_right.mp
      rw [sub_mul,heval, he,map_sum,← map_mul]
      have hh := Finset.add_sum_erase univ (fun j => t (R j * E j)) (mem_univ i)
      rw [← hh, add_sub_cancel_left]
      exact Finset.dvd_sum (fun j hj => hother j (mem_erase.mp hj).1)
    have hh := (PowerSeries.X_pow_dvd_iff.mp hdiff) d (by omega)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.trans (translate_top _ _ _ (hRdeg i))
  simp only [hlocal,← Finset.mul_sum,htop,mul_zero]

end
end BinomialPowerSums.OddBoundary
