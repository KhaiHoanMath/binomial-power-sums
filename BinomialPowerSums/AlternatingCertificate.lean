import BinomialPowerSums.ClearedCertificate
import BinomialPowerSums.DeformedSummation
import BinomialPowerSums.CompanionSolutionSpaces

/-! # The normalized alternating recurrence represented by a cleared certificate -/

namespace BinomialPowerSums.Telescoping

open Filter Finset Polynomial DeformationBridge DeformedRows Companions CommonBasis
noncomputable section

/-- Account for the outer sign in the alternating sequence when reading the
coefficients of the cleared certificate. -/
def ClearedCertificate.signedBackward {r : ℕ} (T : ClearedCertificate r 0)
    (i : Fin (r/2+1)) : ℚ[X] := C ((-1:ℚ)^i.val) * T.backward i

/-- Every admissible alternating companion solves this specific certificate. -/
theorem ClearedCertificate.signed_companion {r : ℕ} (T : ClearedCertificate r 0) (j : ℕ)
    (hj : 2*j<r) : SolvesBackward T.signedBackward (alternatingCompanion r j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp T.identity
  let v (n : ℕ) := DeformedRows.row (-1) r (2*j) (2*n) 1
  have scale (n : ℕ) : alternatingCompanion r j n = (-1:ℚ)^n*v n := by
    unfold alternatingCompanion alternatingSeries
    rw [show (-1:PowerSeries ℚ)^n = PowerSeries.C ((-1:ℚ)^n) by simp,PowerSeries.coeff_C_mul]
    simp [v]
  filter_upwards [eventually_ge_atTop (N+r+1)] with n hn
  have I := congrArg (DeformationBridge.compressed (DeformedRows.row (-1) r (2*j) (2*n))) (hN (2*n) (by omega))
  simp only [map_sum,map_smul,smul_eq_mul,Nat.sub_zero] at I
  have hsg : ((-1:ℤ):ℚ)^(2*n)=1 := by simp [pow_mul]
  have left (i : Fin (r/2+1)) : DeformationBridge.compressed (DeformedRows.row (-1) r (2*j) (2*n))
      (contract 2 (falling (((2*n:ℕ):ℚ)/2) r (2*i.val))) =
        ((2*n).descFactorial (2*i.val):ℚ)^r * v (n-i.val) := by
    rw [lower_falling (-1) r (2*j) (2*n) (2*i.val) (by norm_num) ⟨j,by omega⟩ hj hsg
      (by have := i.isLt; omega),← Nat.mul_sub]
  have right (k) (hk : k∈T.indices) :
      DeformationBridge.compressed (DeformedRows.row (-1) r (2*j) (2*n)) (contract 2
        ((X+C (((2*n:ℕ):ℚ)/2))^r*(X-C (1/2:ℚ))^(certificateIndex r 0 k)))=0 := by
    apply lower_symbol (-1) r (2*j) (2*n) _ (by norm_num) ⟨j,by omega⟩ hj hsg _ (by omega)
    have hodd : Odd (2*n-1) := ⟨n-1,by omega⟩
    have hev := Nat.even_iff.mpr (certificateIndex_spec (by decide : 0≤1) (T.index_bound k hk)).2
    simp [hodd.neg_one_pow,hev.neg_one_pow]
  have Hraw : ∑ i, (T.backward i).eval (n:ℚ)*v (n-i.val)=0 := by
    change (∑ i : Fin (r/2+1), (T.backward i).eval (n:ℚ)*v (n-i.val))=0
    change (∑ i : Fin (r/2+1), _) = _ at I
    rw [show (∑ k ∈ T.indices, (T.weights k).eval (((2*n:ℕ):ℚ)/2) *
      DeformationBridge.compressed (DeformedRows.row (-1) r (2*j) (2*n))
        (contract 2 ((X+C (((2*n:ℕ):ℚ)/2))^r*(X-C (1/2:ℚ))^(certificateIndex r 0 k))))=0
      from sum_eq_zero (fun k hk => by rw [right k hk,mul_zero])] at I
    rw [← I]
    apply sum_congr rfl
    intro i _
    rw [left i]
    have hw : (descPochhammer ℚ (2*i.val)).eval (2*(n:ℚ)) = ((2*n).descFactorial (2*i.val):ℚ) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using descPochhammer_eval_eq_descFactorial ℚ (2*n) (2*i.val)
    simp [ClearedCertificate.backward,hw,mul_assoc]
  calc
    _ = (-1:ℚ)^n * ∑ i, (T.backward i).eval (n:ℚ)*v (n-i.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [ClearedCertificate.signedBackward,eval_mul,eval_C,scale]
      have hle : i.val ≤ n := by have := i.isLt; omega
      have he : (-1:ℚ)^i.val * (-1:ℚ)^(n-i.val) = (-1:ℚ)^n := by rw [←pow_add,Nat.add_sub_of_le hle]
      linear_combination ((T.backward i).eval (n:ℚ)*v (n-i.val))*he
    _ = 0 := by rw [Hraw,mul_zero]

/-- The signed coefficients do not all vanish. -/
theorem ClearedCertificate.signed_nonzero {r : ℕ} (T : ClearedCertificate r 0) :
    ∃ i, T.signedBackward i ≠ 0 := by
  obtain ⟨i,hi⟩ := T.backward_nonzero (by decide)
  exact ⟨i,mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hi⟩

/-- The ordinary alternating seed is the companion of index zero. -/
theorem ClearedCertificate.alternating_backward {r : ℕ} (T : ClearedCertificate r 0) (hr : 0<r) :
    SolvesBackward T.signedBackward (fun n => (alternating r n:ℚ)) := by
  simpa only [SolvesBackward,alternatingCompanion_zero] using T.signed_companion 0 (by omega)

/-- The sign twist preserves the polynomial degree of each shift coefficient. -/
@[simp] theorem ClearedCertificate.signed_natDegree {r : ℕ} (T : ClearedCertificate r 0)
    (i : Fin (r/2+1)) : (T.signedBackward i).natDegree = (T.backward i).natDegree :=
  natDegree_C_mul (pow_ne_zero i.val (by norm_num : (-1:ℚ) ≠ 0))

/-- Both endpoints of the explicit full companion recurrence are nonzero. -/
theorem ClearedCertificate.signed_endpoints {r : ℕ} (T : ClearedCertificate r 0) (hr : 0<r) :
    T.signedBackward 0 ≠ 0 ∧ T.signedBackward (Fin.last (r/2)) ≠ 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let Q := fun i => (T.signedBackward i).map (Rat.castHom ℂ)
  have hq : ∃ i, Q i ≠ 0 := by
    obtain ⟨i,hi⟩ := T.signed_nonzero
    exact ⟨i,Polynomial.map_ne_zero hi⟩
  have H := common_endpoints Q hq (fun i : Fin ((s+1)/2) => fun n => (alternatingCompanion (s+1) i.val n:ℂ))
    (fun i => CompanionSolutionSpaces.solves_cast (T.signed_companion i.val (by have := i.isLt; omega)))
    (alternatingCompanion_linearIndependent s)
  exact ⟨fun h => H.1 (by simp [Q,h]),fun h => H.2 (by simp [Q,h])⟩

end
end BinomialPowerSums.Telescoping
