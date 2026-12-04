import BinomialPowerSums.MinimalCertificateStructure
import BinomialPowerSums.CertificateFallingFactors

/-! # Transfer of a summation certificate between least recurrence arrays -/

namespace BinomialPowerSums.RationalCertificate

open Finset Filter Polynomial MinimalAnnihilator

noncomputable section

/-- A sequence recurrence with the sign and parameter conventions of
its summation-variable certificate. -/
def RowRecurrence (f : ℕ → ℚ) (ε q : ℚ) {d : ℕ} (P : Fin (d+1) → ℚ[X]) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∑ i, ε^i.val * (P i).eval (q*(n:ℚ)) * f (n+i.val) = 0

/-- Convert shift coefficients in the normalized alternating time to the original row parameter. -/
def alternatingLift (p : ℚ[X]) (i : ℕ) : ℚ[X] :=
  C ((-1:ℚ)^i) * p.comp (C (1/2:ℚ)*X)

@[simp] theorem alternatingLift_eval (p : ℚ[X]) (i : ℕ) (n : ℚ) :
    (-1:ℚ)^i * (alternatingLift p i).eval (2*n) = p.eval n := by
  simp only [alternatingLift,eval_mul,eval_C,eval_comp,eval_X]
  rw [show (1/2:ℚ)*(2*n)=n by ring,←mul_assoc,←mul_pow]
  norm_num

@[simp] theorem alternatingLift_eq_zero (p : ℚ[X]) (i : ℕ) :
    alternatingLift p i = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply Polynomial.funext
    intro n
    rw [← alternatingLift_eval p i n,h,eval_zero,mul_zero,eval_zero]
  · rintro rfl
    simp [alternatingLift]

/-- The lift realizes normalized shift recurrence coefficients in the selected
row recurrence, without changing their zero entries. -/
theorem alternatingLift_recurrence {f : ℕ → ℚ} {d : ℕ}
    (P : Fin (d+1) → ℚ[X]) :
    RowRecurrence f (-1) 2 (fun i ↦ alternatingLift (P i) i.val) ↔
    ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℚ)*f (n+i.val)=0 := by
  simp only [RowRecurrence,alternatingLift_eval]

private theorem drop_last {f : ℕ → ℚ} {d : ℕ}
    (hmin : HasLeastRecurrenceOrder (fun n ↦ (f n:ℂ)) d) {ε q : ℚ} (hε : ε ≠ 0) (hq : q ≠ 0)
    (P : Fin (d+1) → ℚ[X]) (h : RowRecurrence f ε q P) (hl : P (Fin.last d)=0) :
    ∀ i, P i = 0 := by
  intro i
  by_cases hi : i.val=d
  · exact (show i = Fin.last d from Fin.ext hi) ▸ hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by have := i.isLt; omega)
  let T (j : Fin ((k+1)+1)) : ℂ[X] :=
    (C (ε^j.val) * (P j).comp (C q*X)).map (Rat.castHom ℂ)
  have hT : Vanishes (k+1) (OreSymbol.extend T) (fun n ↦ (f n:ℂ)) := by
    filter_upwards [h] with n hn
    have H := congrArg (Rat.castHom ℂ) hn
    rw [action,← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (OreSymbol.extend T j).eval (n:ℂ)*(f (n+j):ℂ))]
    simp only [OreSymbol.extend_fin]
    have he (j) : (T j).eval (n:ℂ) = Rat.castHom ℂ (ε^j.val*(P j).eval (q*(n:ℚ))) := by
      dsimp only [T]
      rw [← map_natCast (Rat.castHom ℂ) n, eval_map_apply]
      simp [eval_comp]
    change ∑ j, (T j).eval (n:ℂ) * (Rat.castHom ℂ) (f (n+j.val)) = 0
    simpa only [he,map_sum,map_mul,map_zero] using H
  have hlast : OreSymbol.extend T (k+1)=0 := by
    change OreSymbol.extend T (Fin.last (k+1)).val = 0
    rw [OreSymbol.extend_fin]
    simp only [T,hl,zero_comp,mul_zero,Polynomial.map_zero]
  have hshort : Vanishes k (OreSymbol.extend T) (fun n ↦ (f n:ℂ)) :=
    hT.mono (fun n hn => (action_drop _ _ _ n hlast).symm.trans hn)
  have H := minimalWidth_of_least hmin k (Nat.lt_succ_self _) _ hshort i.val
    (by have := i.isLt; omega)
  rw [OreSymbol.extend_fin] at H
  change (C (ε^i.val) * (P i).comp (C q*X)).map (Rat.castHom ℂ)=0 at H
  rw [Polynomial.map_eq_zero] at H
  have hz := (mul_eq_zero.mp H).resolve_left (C_ne_zero.mpr (pow_ne_zero _ hε))
  have hc := congrArg (fun p : ℚ[X] ↦ p.comp (C q⁻¹*X)) hz
  have hid : (C q*X).comp (C q⁻¹*X) = X := by
    rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,mul_inv_cancel₀ hq,map_one,one_mul]
  simpa only [comp_assoc,hid,comp_X,zero_comp] using hc

/-- At the least width, any nonzero array has a nonvanishing last shift.
Every pair of such arrays is proportional over ℚ(n). -/
theorem parameter_proportional {f : ℕ → ℚ} {d : ℕ}
    (hmin : HasLeastRecurrenceOrder (fun n ↦ (f n:ℂ)) d) {ε q : ℚ} (hε : ε≠0) (hq : q≠0)
    (P Q : Fin (d+1) → ℚ[X]) (hP : RowRecurrence f ε q P) (hQ : RowRecurrence f ε q Q)
    (hnP : ∃ i, P i≠0) (hnQ : ∃ i, Q i≠0) :
    ∃ c : K, c≠0 ∧ ∀ i, parameter (P i) = c*parameter (Q i) := by
  have hp : P (Fin.last d) ≠ 0 := fun hz ↦ by
    obtain ⟨i,hi⟩ := hnP
    exact hi (drop_last hmin hε hq P hP hz i)
  have hq' : Q (Fin.last d) ≠ 0 := fun hz ↦ by
    obtain ⟨i,hi⟩ := hnQ
    exact hi (drop_last hmin hε hq Q hQ hz i)
  let R i := Q (Fin.last d)*P i-P (Fin.last d)*Q i
  have hR : RowRecurrence f ε q R := by
    filter_upwards [hP,hQ] with n hp hq
    calc
      _ = (Q (Fin.last d)).eval (q*n) * ∑ i,ε^i.val*(P i).eval (q*n)*f (n+i.val) -
          (P (Fin.last d)).eval (q*n) * ∑ i,ε^i.val*(Q i).eval (q*n)*f (n+i.val) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        simp only [R,eval_sub,eval_mul]
        ring
      _ = 0 := by rw [hp,hq,mul_zero,mul_zero,sub_self]
  have he := drop_last hmin hε hq R hR (by simp [R,mul_comm])
  have emb_ne {a : ℚ[X]} (ha : a ≠ 0) : parameter a ≠ 0 :=
    (map_ne_zero_iff parameter (RatFunc.algebraMap_injective ℚ)).mpr ha
  refine ⟨parameter (P (Fin.last d)) / parameter (Q (Fin.last d)),div_ne_zero (emb_ne hp) (emb_ne hq'),fun i ↦ ?_⟩
  have hI := congrArg parameter (sub_eq_zero.mp (he i))
  simp only [map_mul] at hI
  field_simp [emb_ne hq']
  linear_combination hI

/-- A rational Gosper witness for one nonzero least-width array gives a
witness for every other such array, including the signed double-row convention. -/
theorem transfer_certificate {f : ℕ → ℚ} {d : ℕ} (hmin : HasLeastRecurrenceOrder (fun n ↦ (f n:ℂ)) d)
    {ε q : ℚ} (hε : ε≠0) (hq : q≠0) (r t : ℕ) (sgn : K)
    (P Q : Fin (d+1) → ℚ[X]) (hP : RowRecurrence f ε q P) (hQ : RowRecurrence f ε q Q)
    (hnP : ∃ i, P i≠0) (hnQ : ∃ i, Q i≠0) {b : F}
    (hb : difference sgn r b = target r t (fun i ↦ parameter (Q i))) :
    ∃ b' : F, difference sgn r b' = target r t (fun i ↦ parameter (P i)) := by
  obtain ⟨c,_,hc⟩ := parameter_proportional hmin hε hq P Q hP hQ hnP hnQ
  refine ⟨RatFunc.C c*b,?_⟩
  have hdiff : difference sgn r (RatFunc.C c*b) = RatFunc.C c * difference sgn r b := by
    simp only [difference,map_mul,translate_parameter]
    ring
  rw [hdiff,hb,target,target,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hc,map_mul,mul_assoc]

end
end BinomialPowerSums.RationalCertificate
