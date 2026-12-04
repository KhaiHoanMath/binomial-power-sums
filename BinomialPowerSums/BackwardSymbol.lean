import BinomialPowerSums.OreSymbol
import BinomialPowerSums.CompanionSolutionSpaces

/-! # Spectral roots of any recurrence from one least-width backward certificate -/

namespace BinomialPowerSums.OreSymbol

open Filter Finset Polynomial Moment MinimalAnnihilator

private theorem last_of_minimal {d : ℕ} {f : ℕ → ℂ} (p : Fin (d+1) → ℂ[X])
    (hp : ∃ i,p i ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hv : Vanishes d (extend p) f) :
    p (Fin.last d) ≠ 0 := by
  obtain ⟨i,hi⟩ := hp
  cases d with
  | zero => exact (show i = Fin.last 0 from Fin.ext (by have := i.isLt; change _=0; omega)) ▸ hi
  | succ k =>
    intro h
    have hz : extend p (k+1)=0 := (extend_fin p (Fin.last (k+1))).trans h
    have hsmall : Vanishes k (extend p) f := by
      filter_upwards [hv] with n hn
      rwa [←action_drop (extend p) k f n hz]
    have hik : i.val ≤ k := by
      by_contra! hn
      have := i.isLt
      exact hi ((congrArg p (Fin.ext (show i.val = (Fin.last (k+1)).val by change _=k+1; omega))).trans h)
    exact hi (by simpa using minimalWidth_of_least hm k (by omega) (extend p) hsmall i.val hik)

/-- The maximal parameter degree in a nonzero rational backward certificate
defines its reversed characteristic polynomial. All of its roots occur
in every recurrence of the same sequence if the certificate has least width. -/
theorem root_of_backward {d k D : ℕ} {f : ℕ → ℚ} (p : Fin (d+1) → ℚ[X])
    (hp : ∃ i,p i ≠ 0) (hb : CommonBasis.SolvesBackward p f)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (f n:ℂ)) d)
    (z : ℂ)
    (hz : ∀ B : ℕ, (∀ i,(p i).natDegree ≤ B) → (∃ i,(p i).natDegree = B) →
      ∑ i, ((p i).coeff B : ℂ)*z^(d-i.val)=0)
    (v : Fin (k+1) → ℂ[X]) (hd : ∀ i,(v i).natDegree≤D)
    (hv : ∀ᶠ n : ℕ in atTop, ∑ i, (v i).eval (n:ℂ)*(f (n+i.val):ℂ)=0) :
    (leadingColumn v D).IsRoot z := by
  classical
  let P (i : Fin (d+1)) := ((p i).map (Rat.castHom ℂ))
  let M (i : Fin (d+1)) := (P i.rev).comp (X+C (d:ℂ))
  have Mdeg (i : Fin (d+1)) : (M i).natDegree = (p i.rev).natDegree := by
    change ((P i.rev).taylor _).natDegree = _
    simp [P,natDegree_taylor]
  have hM : Vanishes d (extend M) (fun n ↦ (f n:ℂ)) := by
    have h := CompanionSolutionSpaces.solves_cast hb
    have heb : ∀ᶠ n in atTop, backwardAction d (extend P) (fun n ↦ (f n:ℂ)) n=0 := by
      filter_upwards [h] with n hn
      rw [backwardAction,←Fin.sum_univ_eq_sum_range]
      simpa only [extend_fin,P] using hn
    have he := (backward_iff_forward _ _ _).mp heb
    filter_upwards [he] with n hn
    rw [action,←Fin.sum_univ_eq_sum_range] at hn ⊢
    convert hn using 1
    refine sum_congr rfl (fun i _ ↦ ?_)
    simp [M,forward,extend,show i.val≤d from Nat.le_of_lt_succ i.isLt,show d-i.val<d+1 by omega,Fin.rev]
  have hMn : ∃ i,M i ≠ 0 := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i.rev,by simpa [M,P] using (comp_X_add_C_ne_zero_iff (t:=(d:ℂ))).mpr (Polynomial.map_ne_zero (f:=Rat.castHom ℂ) hi)⟩
  let B := maxDegree M
  have hB (i : Fin (d+1)) : (p i).natDegree ≤ B := by simpa [Mdeg] using degree_le_max M i.rev
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup (univ:Finset (Fin (d+1))) ⟨0,mem_univ _⟩ (fun i ↦ (M i).natDegree)
  have hz' := hz B hB ⟨a.rev,(Mdeg a).symm.trans ha.symm⟩
  have hroot : (leadingColumn M B).IsRoot z := by
    simp only [IsRoot,leadingColumn,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    rw [←hz']
    apply Fintype.sum_equiv (Fin.revPerm) _ _
    intro i
    have htrans := coeff_translate (P i.rev) B (by simpa [P] using hB i.rev) d
    simp only [M,htrans,P,coeff_map,Rat.coe_castHom,Fin.revPerm_apply,Fin.val_rev]
    rw [show d-(d+1-(i.val+1))=i.val by have := i.isLt; omega]
  by_cases allzero : ∃ i,v i ≠ 0
  · have hvan : Vanishes k (extend v) (fun n ↦ (f n:ℂ)) := by
      filter_upwards [hv] with n h
      simpa only [action,←Fin.sum_univ_eq_sum_range,extend_fin] using h
    have hdiv := dvd_of_minimal M (last_of_minimal M hMn hm hM) hm hM v allzero hvan
    by_cases he : D = maxDegree v
    · subst D
      obtain ⟨g,hg⟩ := hdiv
      change (leadingColumn v (maxDegree v)).eval z = 0
      rw [hg,eval_mul,show (leadingColumn M (maxDegree M)).eval z = 0 from hroot, zero_mul]
    · have hlt : maxDegree v < D := lt_of_le_of_ne (Finset.sup_le (fun i _ ↦ hd i)) (Ne.symm he)
      suffices hh : leadingColumn v D = 0 by simp [hh]
      ext i
      rw [column_coeff,coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt ((extend_degree (degree_le_max v) i).trans_lt hlt)
  · push Not at allzero
    simp [leadingColumn,allzero]

end BinomialPowerSums.OreSymbol
