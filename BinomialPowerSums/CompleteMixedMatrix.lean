import BinomialPowerSums.CompleteMixedSample5
import BinomialPowerSums.CompleteMixedSample6
import BinomialPowerSums.CompleteMixedSample7
import BinomialPowerSums.CompleteMixedSample8
import BinomialPowerSums.CompleteMixedSample9
import BinomialPowerSums.CompleteMixedSample10
import BinomialPowerSums.CompleteMixedSample11
import BinomialPowerSums.CompleteMixedSample12
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A rank certificate for exponents five through twelve

The matrix has integral entries n times the coefficient of order n,
where n runs from 1 to 16. A right inverse modulo 1009 witnesses a
nonzero determinant. Only the integer matrix and the modular witness
enter the computation, and the coefficient tables are checked separately.
-/

namespace BinomialPowerSums.CompleteMixed.Samples

open Finset PowerSeries
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

abbrev Row := Option (Fin 7) × Bool

def powers (i : Option (Fin 7)) := i.elim 5 (fun u ↦ u.val+6)

def encode (z : Row) : Fin 16 :=
  ⟨2 * (powers z.1 - 5) + z.2.toNat,by
    rcases z with ⟨_|u,_|_⟩ <;> simp [powers] <;> omega⟩

theorem encode_injective : Function.Injective encode := by
  change ∀ i j, encode i = encode j → i = j
  decide +kernel

def samples (i : Fin 16) : ℕ → ℚ :=
  match i.val with
  | 0 => h5
  | 1 => v5
  | 2 => h6
  | 3 => v6
  | 4 => h7
  | 5 => v7
  | 6 => h8
  | 7 => v8
  | 8 => h9
  | 9 => v9
  | 10 => h10
  | 11 => v10
  | 12 => h11
  | 13 => v11
  | 14 => h12
  | 15 => v12
  | _ => 0


theorem verified (z : Row) : agrees 16 (velocities₁ powers z) (samples (encode z)) := by
  rcases z with ⟨_|i,_|_⟩
  · exact jet5.1
  · exact jet5.2
  · fin_cases i
    · exact jet6.1
    · exact jet7.1
    · exact jet8.1
    · exact jet9.1
    · exact jet10.1
    · exact jet11.1
    · exact jet12.1
  · fin_cases i
    · exact jet6.2
    · exact jet7.2
    · exact jet8.2
    · exact jet9.2
    · exact jet10.2
    · exact jet11.2
    · exact jet12.2

def data : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j ↦
  (((j.val+1 : ℕ) : ℚ) * samples i (j.val+1)).num

theorem integral : ∀ i j : Fin 16,
    (data i j:ℚ) = ((j.val+1 : ℕ):ℚ)*samples i (j.val+1) := by
  decide +kernel

private def table : ℕ → List ℕ
  | 0 => [172, 76, 918, 929, 272, 247, 672, 252, 171, 827, 266, 345, 146, 674, 228, 594]
  | 1 => [885, 232, 358, 274, 436, 273, 511, 119, 421, 580, 115, 753, 927, 463, 73, 965]
  | 2 => [518, 620, 47, 669, 962, 688, 416, 981, 396, 760, 934, 13, 344, 731, 316, 657]
  | 3 => [365, 288, 742, 34, 402, 923, 185, 856, 562, 461, 445, 315, 438, 525, 970, 67]
  | 4 => [453, 978, 950, 16, 547, 305, 782, 116, 441, 10, 929, 398, 928, 129, 714, 435]
  | 5 => [614, 623, 145, 552, 195, 988, 991, 517, 313, 273, 707, 94, 282, 74, 977, 355]
  | 6 => [577, 193, 977, 122, 257, 887, 886, 741, 599, 999, 982, 82, 241, 417, 886, 393]
  | 7 => [926, 610, 719, 503, 470, 325, 267, 436, 964, 706, 90, 1001, 166, 442, 16, 156]
  | 8 => [429, 524, 620, 18, 222, 923, 670, 950, 922, 511, 851, 116, 272, 861, 292, 744]
  | 9 => [564, 592, 784, 538, 558, 163, 93, 179, 62, 859, 794, 303, 619, 427, 469, 316]
  | 10 => [446, 398, 833, 490, 600, 289, 21, 951, 489, 223, 630, 773, 520, 922, 1006, 468]
  | 11 => [641, 966, 659, 45, 531, 502, 510, 213, 987, 278, 348, 86, 934, 200, 621, 882]
  | 12 => [507, 204, 337, 121, 475, 540, 139, 821, 918, 750, 956, 612, 672, 887, 7, 716]
  | 13 => [287, 177, 975, 927, 60, 910, 533, 499, 216, 548, 216, 412, 928, 262, 338, 575]
  | 14 => [644, 838, 950, 81, 307, 502, 987, 916, 503, 791, 14, 976, 228, 804, 575, 489]
  | 15 => [738, 860, 933, 810, 494, 190, 650, 638, 908, 499, 910, 140, 38, 536, 415, 650]
  | _ => []

private def witness : Matrix (Fin 16) (Fin 16) (ZMod 1009) :=
  Matrix.of fun i j ↦ ((table i.val)[j.val]?.getD 0 : ℕ)

private theorem check_inverse :
    (data.map (fun x ↦ (x : ZMod 1009))) * witness = 1 := by
  have h : ∀ i j : Fin 16, (∑ k : Fin 16, (data i k : ZMod 1009) * witness k j) =
      (if i=j then 1 else 0) := by decide +kernel
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact h i j

private theorem nonsingular : data.det ≠ 0 := by
  intro h
  have hm := congrArg Matrix.det check_inverse
  rw [Matrix.det_mul,←Int.cast_det,h,Int.cast_zero,zero_mul,Matrix.det_one] at hm
  exact (by decide : (0 : ZMod 1009) ≠ 1) hm

theorem independent : LinearIndependent ℚ (velocities₁ powers) := by
  have hn : (data.map (fun x ↦ (x:ℚ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast nonsingular
  have hi := (Matrix.linearIndependent_rows_of_det_ne_zero hn).comp _ encode_injective
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  apply hi c
  funext j
  have hv := congrArg (coeff (j.val+1)) hc
  simp only [map_sum,coeff_smul,smul_eq_mul,map_zero] at hv
  have he (z : Row) := verified z (j.val+1) (by omega)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Function.comp_apply,
    Matrix.map_apply,integral,←he]
  simpa only [mul_sum,mul_zero,mul_left_comm] using congrArg (((j.val+1:ℕ):ℚ) * ·) hv

end
end BinomialPowerSums.CompleteMixed.Samples
