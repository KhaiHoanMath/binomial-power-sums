import BinomialPowerSums.LowerEulerMatrices
import BinomialPowerSums.SecondaryFranel
import BinomialPowerSums.QuarticJetRecurrence
import BinomialPowerSums.AlternatingCubes
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The actual lower companions solve the retained Euler blocks

The equations below are proved coefficient by coefficient from the
binomial-sum recurrences. Both ordinary rows retain their initial
discrepancy, represented by a constant coordinate in the linear system.
-/

namespace BinomialPowerSums.LowerEulerSystems

open PowerSeries Companions
open scoped PowerSeries Matrix
noncomputable section

def sourceSeries (u : ℕ → ℚ) : ℂ⟦X⟧ := mk fun n => (u n : ℂ)
def theta (s : ℂ⟦X⟧) : ℂ⟦X⟧ := X*derivative ℂ s
def discrepancy (u : ℕ → ℚ) : ℂ := (u 1 : ℂ)-2*(u 0 : ℂ)

theorem theta_coeff (s : ℂ⟦X⟧) (n : ℕ) :
    coeff n (theta s) = (n : ℂ)*coeff n s := by
  cases n with
  | zero => simp [theta]
  | succ n => simp [theta,coeff_derivative,mul_comm]

private theorem ordinary_euler_of_recurrence (u : ℕ → ℚ)
    (hu : ∀ n : ℕ, ((n : ℚ)+2)^2*u (n+2) =
      (7*(n : ℚ)^2+21*n+16)*u (n+1)+8*((n : ℚ)+1)^2*u n) :
    ordinaryDen (X : ℂ⟦X⟧)*theta (theta (sourceSeries u)) =
      (X*(2+8*X))*sourceSeries u+(7*X+16*X^2)*theta (sourceSeries u)+
        X*C (discrepancy u) := by
  let s := sourceSeries u
  have h : theta (theta s)-X*(C 7*theta (theta s)+C 7*theta s+C 2*s)-
      X*(X*(C 8*theta (theta s)+C 16*theta s+C 8*s)) = X*C (discrepancy u) := by
    ext n
    match n with
    | 0 => simp [theta]
    | 1 =>
      simp only [map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,theta_coeff,
        coeff_zero_X_mul,s,sourceSeries,coeff_mk]
      simp [discrepancy]
    | n+2 =>
      have h' := congrArg (Rat.castHom ℂ) (hu n)
      simp only [show ∀ a : ℚ, Rat.castHom ℂ a = (a : ℂ) from fun _ => rfl] at h'
      push_cast at h'
      simp only [map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,theta_coeff,
        coeff_C,s,sourceSeries,coeff_mk,Nat.cast_succ,Nat.succ_ne_zero,if_false]
      linear_combination h'
  change ordinaryDen (X : ℂ⟦X⟧)*theta (theta s) = _
  simp only [ordinaryDen,map_ofNat] at h ⊢
  linear_combination h

theorem ordinary_recurrence (i : Fin 2) (n : ℕ) :
    ((n : ℚ)+2)^2*ordinaryCompanion 3 i.val (n+2) =
      (7*(n : ℚ)^2+21*n+16)*ordinaryCompanion 3 i.val (n+1)+
        8*((n : ℚ)+1)^2*ordinaryCompanion 3 i.val n := by
  fin_cases i
  · simp only [ordinaryCompanion_zero]
    exact_mod_cast ordinary_three_step n
  · exact Franel.ordinaryCompanion_three_step n

theorem ordinary_source_euler (i : Fin 2) :
    ordinaryDen (X : ℂ⟦X⟧)*theta (theta (sourceSeries (ordinaryCompanion 3 i.val))) =
      (X*(2+8*X))*sourceSeries (ordinaryCompanion 3 i.val)+
        (7*X+16*X^2)*theta (sourceSeries (ordinaryCompanion 3 i.val))+
          X*C (discrepancy (ordinaryCompanion 3 i.val)) :=
  ordinary_euler_of_recurrence _ (ordinary_recurrence i)

theorem signed_source_euler :
    signedDen (X : ℂ⟦X⟧)*theta (theta (sourceSeries (fun n => (alternating 3 n : ℚ)))) =
      (6*X)*sourceSeries (fun n => (alternating 3 n : ℚ))+
        (27*X)*theta (sourceSeries (fun n => (alternating 3 n : ℚ))) := by
  let s := sourceSeries (fun n => (alternating 3 n : ℚ))
  have h : theta (theta s)-X*(C 27*theta (theta s)+C 27*theta s+C 6*s) = 0 := by
    ext n
    cases n with
    | zero => simp [theta]
    | succ n =>
      have h' : ((n : ℂ)+1)^2*(alternating 3 (n+1) : ℂ) =
          3*(3*(n : ℂ)+1)*(3*(n : ℂ)+2)*(alternating 3 n : ℂ) := by
        exact_mod_cast alternating_three_step n
      simp only [map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,theta_coeff,
        map_zero,s,sourceSeries,coeff_mk,Nat.cast_succ,Int.cast_ratCast]
      linear_combination h'
  change signedDen (X : ℂ⟦X⟧)*theta (theta s) = _
  simp only [signedDen,map_ofNat] at h ⊢
  linear_combination h

theorem quartic_source_euler (i : Fin 2) :
    quarticDen (X : ℂ⟦X⟧)*theta (theta (theta (sourceSeries (ordinaryCompanion 4 i.val)))) =
      (2*X+60*X^2)*sourceSeries (ordinaryCompanion 4 i.val)+
        (10*X+188*X^2)*theta (sourceSeries (ordinaryCompanion 4 i.val))+
          (18*X+192*X^2)*theta (theta (sourceSeries (ordinaryCompanion 4 i.val)))+
            X*C (discrepancy (ordinaryCompanion 4 i.val)) := by
  let s := sourceSeries (ordinaryCompanion 4 i.val)
  have h : theta (theta (theta s))-
      X*(C 12*theta (theta (theta s))+C 18*theta (theta s)+C 10*theta s+C 2*s)-
      X*(X*(C 64*theta (theta (theta s))+C 192*theta (theta s)+C 188*theta s+C 60*s)) =
        X*C (discrepancy (ordinaryCompanion 4 i.val)) := by
    ext n
    match n with
    | 0 => simp [theta]
    | 1 =>
      simp only [map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,theta_coeff,
        coeff_zero_X_mul,s,sourceSeries,coeff_mk]
      simp [discrepancy]
    | n+2 =>
      have h' := congrArg (Rat.castHom ℂ) (QuarticJet.recurrence i.val i.isLt n)
      simp only [show ∀ a : ℚ, Rat.castHom ℂ a = (a : ℂ) from fun _ => rfl] at h'
      push_cast at h'
      simp only [map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_C,theta_coeff,
        s,sourceSeries,coeff_mk,Nat.cast_succ,Nat.succ_ne_zero,if_false]
      linear_combination h'
  change quarticDen (X : ℂ⟦X⟧)*theta (theta (theta s)) = _
  simp only [quarticDen,map_ofNat] at h ⊢
  linear_combination h

def ordinarySource (i : Fin 2) : Fin 3 → ℂ⟦X⟧ :=
  ![sourceSeries (ordinaryCompanion 3 i.val),theta (sourceSeries (ordinaryCompanion 3 i.val)),
    C (discrepancy (ordinaryCompanion 3 i.val)/12)]

def signedSource : Fin 2 → ℂ⟦X⟧ :=
  ![sourceSeries (fun n => (alternating 3 n : ℚ)),
    theta (sourceSeries (fun n => (alternating 3 n : ℚ)))]

def quarticSource (i : Fin 2) : Fin 4 → ℂ⟦X⟧ :=
  ![sourceSeries (ordinaryCompanion 4 i.val),theta (sourceSeries (ordinaryCompanion 4 i.val)),
    theta (theta (sourceSeries (ordinaryCompanion 4 i.val))),
    C (discrepancy (ordinaryCompanion 4 i.val)/20)]

private theorem ordinaryDen_constant : constantCoeff (ordinaryDen (X : ℂ⟦X⟧)) = 1 := by
  simp [ordinaryDen]

private theorem signedDen_constant : constantCoeff (signedDen (X : ℂ⟦X⟧)) = 1 := by
  simp [signedDen]

private theorem quarticDen_constant : constantCoeff (quarticDen (X : ℂ⟦X⟧)) = 1 := by
  simp [quarticDen]

theorem ordinarySource_equation (i : Fin 2) :
    (fun j => theta (ordinarySource i j)) =
      ordinaryBlock X (ordinaryDen X)⁻¹ *ᵥ ordinarySource i := by
  funext j
  fin_cases j
  · simp [ordinarySource,ordinaryBlock,Matrix.mulVec,Fin.sum_univ_succ]
  · simp only [ordinarySource,ordinaryBlock,Matrix.mulVec,Fin.sum_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.cons_val_fin_one,Fin.val_zero,Fin.val_one,Fin.zero_eta,Fin.mk_one,
      Fin.sum_univ_zero,add_zero]
    have hd : constantCoeff (ordinaryDen (X : ℂ⟦X⟧)) ≠ 0 := by rw [ordinaryDen_constant]; exact one_ne_zero
    have h := congrArg ((ordinaryDen (X : ℂ⟦X⟧))⁻¹ * ·) (ordinary_source_euler i)
    rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hd,one_mul] at h
    have hc : 12*C (discrepancy (ordinaryCompanion 3 i.val)/12) =
        C (discrepancy (ordinaryCompanion 3 i.val)) := by
      rw [← map_ofNat (C : ℂ →+* ℂ⟦X⟧) 12,← map_mul]
      congr 1
      field_simp
    rw [h]
    linear_combination (X*(ordinaryDen (X : ℂ⟦X⟧))⁻¹)*hc
  · simp [ordinarySource,ordinaryBlock,theta,Matrix.mulVec,Fin.sum_univ_succ]

end
end BinomialPowerSums.LowerEulerSystems
