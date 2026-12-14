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
        map_zero,s,sourceSeries,coeff_mk,Nat.cast_succ]
      push_cast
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
  · simp [ordinarySource,ordinaryBlock,Matrix.mulVec]
  · norm_num [ordinarySource,ordinaryBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    have hd : constantCoeff (ordinaryDen (X : ℂ⟦X⟧)) ≠ 0 := by rw [ordinaryDen_constant]; exact one_ne_zero
    have h := congrArg ((ordinaryDen (X : ℂ⟦X⟧))⁻¹ * ·) (ordinary_source_euler i)
    rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hd,one_mul] at h
    have hc : 12*C (discrepancy (ordinaryCompanion 3 i.val)/12) =
        C (discrepancy (ordinaryCompanion 3 i.val)) := by
      rw [← map_ofNat (C : ℂ →+* ℂ⟦X⟧) 12,← map_mul]
      congr 1
      field_simp
    rw [← hc] at h
    rw [h]
    ring
  · simp [ordinarySource,ordinaryBlock,theta,Matrix.mulVec]

theorem signedSource_equation :
    (fun j => theta (signedSource j)) = signedBlock X (signedDen X)⁻¹ *ᵥ signedSource := by
  funext j
  fin_cases j
  · simp [signedSource,signedBlock,Matrix.mulVec]
  · norm_num [signedSource,signedBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    have hd : constantCoeff (signedDen (X : ℂ⟦X⟧)) ≠ 0 := by rw [signedDen_constant]; exact one_ne_zero
    have h := congrArg ((signedDen (X : ℂ⟦X⟧))⁻¹ * ·) signed_source_euler
    rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hd,one_mul] at h
    rw [h]
    ring

theorem quarticSource_equation (i : Fin 2) :
    (fun j => theta (quarticSource i j)) =
      quarticBlock X (quarticDen X)⁻¹ *ᵥ quarticSource i := by
  funext j
  fin_cases j
  · simp [quarticSource,quarticBlock,Matrix.mulVec]
  · simp [quarticSource,quarticBlock,Matrix.mulVec]
  · norm_num [quarticSource,quarticBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    have hd : constantCoeff (quarticDen (X : ℂ⟦X⟧)) ≠ 0 := by rw [quarticDen_constant]; exact one_ne_zero
    have h := congrArg ((quarticDen (X : ℂ⟦X⟧))⁻¹ * ·) (quartic_source_euler i)
    rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hd,one_mul] at h
    have hc : 20*C (discrepancy (ordinaryCompanion 4 i.val)/20) =
        C (discrepancy (ordinaryCompanion 4 i.val)) := by
      rw [← map_ofNat (C : ℂ →+* ℂ⟦X⟧) 20,← map_mul]
      congr 1
      field_simp
    rw [← hc] at h
    rw [h]
    ring
  · simp [quarticSource,quarticBlock,theta,Matrix.mulVec]

/-- The actual ordinary cubic row placed in the joint nine-dimensional system. -/
def ordinaryFullSource (i : Fin 2) : Index → ℂ⟦X⟧ := Sum.elim (ordinarySource i) 0

/-- The actual normalized alternating cubic row in the joint system. -/
def signedFullSource : Index → ℂ⟦X⟧ := Sum.elim 0 (Sum.elim signedSource 0)

/-- The actual ordinary quartic row placed in the joint system. -/
def quarticFullSource (i : Fin 2) : Index → ℂ⟦X⟧ := Sum.elim 0 (Sum.elim 0 (quarticSource i))

theorem ordinaryFullSource_equation (i : Fin 2) :
    (fun j => theta (ordinaryFullSource i j)) = originMatrix *ᵥ ordinaryFullSource i := by
  funext j
  rcases j with j | (j | j)
  · simpa [ordinaryFullSource,originMatrix,rawMatrix,Matrix.fromBlocks_mulVec,
      Function.comp_def] using congrFun (ordinarySource_equation i) j
  · simp [ordinaryFullSource,originMatrix,rawMatrix,theta,Matrix.mulVec,dotProduct]
  · simp [ordinaryFullSource,originMatrix,rawMatrix,theta,Matrix.mulVec,dotProduct]

theorem signedFullSource_equation :
    (fun j => theta (signedFullSource j)) = originMatrix *ᵥ signedFullSource := by
  funext j
  rcases j with j | (j | j)
  · simp [signedFullSource,originMatrix,rawMatrix,theta,Matrix.mulVec,dotProduct]
  · simpa [signedFullSource,originMatrix,rawMatrix,Matrix.fromBlocks_mulVec,
      Function.comp_def] using congrFun signedSource_equation j
  · simp [signedFullSource,originMatrix,rawMatrix,theta,Matrix.mulVec,dotProduct]

theorem quarticFullSource_equation (i : Fin 2) :
    (fun j => theta (quarticFullSource i j)) = originMatrix *ᵥ quarticFullSource i := by
  funext j
  rcases j with j | (j | j)
  · simp [quarticFullSource,originMatrix,rawMatrix,theta,Matrix.mulVec,dotProduct]
  · simp [quarticFullSource,originMatrix,rawMatrix,theta,Matrix.mulVec,dotProduct]
  · simpa [quarticFullSource,originMatrix,rawMatrix,Matrix.fromBlocks_mulVec,
      Function.comp_def] using congrFun (quarticSource_equation i) j

/-- All five lower companion columns, including the three seeds. -/
def sources : Fin 5 → Index → ℂ⟦X⟧ :=
  ![ordinaryFullSource 0,ordinaryFullSource 1,signedFullSource,
    quarticFullSource 0,quarticFullSource 1]

theorem sources_equation (i : Fin 5) :
    (fun j => theta (sources i j)) = originMatrix *ᵥ sources i := by
  fin_cases i
  · exact ordinaryFullSource_equation 0
  · exact ordinaryFullSource_equation 1
  · exact signedFullSource_equation
  · exact quarticFullSource_equation 0
  · exact quarticFullSource_equation 1

end
end BinomialPowerSums.LowerEulerSystems
