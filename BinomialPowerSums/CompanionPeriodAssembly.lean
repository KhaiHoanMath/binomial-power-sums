import BinomialPowerSums.DeformedPeriods

/-! # Generating series from the finite collection of harmonic period chains -/

namespace BinomialPowerSums.HarmonicPeriods

open Filter Finset Companions MvPolynomial

noncomputable section

private def rowShell (s d : ℕ) (x y : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n+1), x^k * y^(n-k) * (n.choose k:ℂ)^(s+1) *
    (deformationCoeff (s+1) k (n-k) d : ℂ)

/-- A universal harmonic polynomial assembles the monomial generating
series without varying the chains with the row. -/
private theorem finite_mixed_hasSum (s d : ℕ) :
    ∃ P : MvPolynomial (Bool×ℕ) ℚ, IsWeightedHomogeneous (fun v : Bool×ℕ => v.2+1) P d ∧
      ∀ (x y : ℂ) (L : ((Bool×ℕ) →₀ ℕ) → ℂ),
      (∀ e ∈ P.support, HasSum (fun n : ℕ => ∑ k ∈ range (n+1),
        (n.choose k:ℂ)*x^(n-k)*y^k*mixedIntegral s e (n-k) k) (L e)) →
      HasSum (rowShell s d x y) (∑ e ∈ P.support, ((P.coeff e:ℚ):ℂ)*L e) := by
  obtain ⟨P,hP,hcoef⟩ := deformation_mixed_periods s d
  refine ⟨P,hP,?_⟩
  intro x y L hL
  have H := hasSum_sum (fun e he => (hL e he).mul_left ((P.coeff e:ℚ) : ℂ))
  apply H.congr_fun
  intro n
  unfold rowShell
  rw [← sum_range_reflect _ (n+1)]
  simp only [Nat.add_sub_cancel]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range_succ_iff.mp hk
  rw [Nat.sub_sub_self hkn,Nat.choose_symm hkn]
  have h := hcoef (n-k) k
  rw [Nat.sub_add_cancel hkn] at h
  calc
    _ = x^(n-k)*y^k*((n.choose k:ℂ)^(s+1)*(deformationCoeff (s+1) (n-k) k d:ℂ)) := by ring
    _ = _ := by rw [h, Finset.mul_sum, Finset.mul_sum]; apply sum_congr rfl; intros; ring

private theorem rowShell_ordinary (s j n : ℕ) (z : ℂ) :
    rowShell s (2*j) z z n = (ordinaryCompanion (s+1) j n:ℂ)*z^n := by
  rw [ordinaryCompanion_eq_sum_deformationCoeff]
  push_cast
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range_succ_iff.mp hk
  simp only [←pow_add,Nat.add_sub_of_le hkn]
  ring

private theorem signed_row_coeff (r j n : ℕ) :
    PowerSeries.coeff (2*j) (row (-1) r n reciprocalWeight) =
      ∑ k ∈ range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)^r * deformationCoeff r k (n-k) (2*j) := by
  simp only [row,map_sum]
  apply sum_congr rfl
  intro k _
  have he : ((((-1:ℤ)^k * (n.choose k:ℤ)^r : ℤ):PowerSeries ℚ)) =
      PowerSeries.C ((-1:ℚ)^k*(n.choose k:ℚ)^r) := by simp
  rw [he,PowerSeries.coeff_C_mul]
  rfl

private theorem rowShell_signed (s j n : ℕ) (z : ℂ) :
    rowShell s (2*j) (-z) z n = z^n *
      ((PowerSeries.coeff (2*j) (row (-1) (s+1) n reciprocalWeight) : ℚ):ℂ) := by
  rw [signed_row_coeff]
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range_succ_iff.mp hk
  rw [show -z=(-1:ℂ)*z by ring,mul_pow]
  have he : z^k * z^(n-k) = z^n := by rw [←pow_add,Nat.add_sub_of_le hkn]
  linear_combination (-1:ℂ)^k * (n.choose k:ℂ)^(s+1)*(deformationCoeff (s+1) k (n-k) (2*j):ℂ)*he

private theorem rowShell_signed_even (s j n : ℕ) (z : ℂ) :
    rowShell s (2*j) (-z) z (2*n) = (alternatingCompanion (s+1) j n:ℂ)*(-z^2)^n := by
  rw [rowShell_signed,alternatingCompanion,alternatingSeries]
  rw [show ((-1 : PowerSeries ℚ)^n)=PowerSeries.C ((-1:ℚ)^n) by simp,PowerSeries.coeff_C_mul]
  push_cast
  rw [show -z^2=(-1:ℂ)*z^2 by ring,mul_pow,pow_mul]
  have he : ((-1:ℂ)^n)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  linear_combination -((z^2)^n)*((PowerSeries.coeff (2*j) (row (-1) (s+1) (2*n) reciprocalWeight):ℚ):ℂ)*(he)

private theorem rowShell_signed_odd (s j n : ℕ) (z : ℂ) :
    rowShell s (2*j) (-z) z (2*n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (2*j)) (row_reflection (R:=ℚ) (-1) (by norm_num) (s+1) (2*n+1) reciprocalWeight)
  have h₁ : (-1:ℚ)^(2*j)=1 := by rw [pow_mul]; norm_num
  have h₂ : (-1:ℤ)^(2*n+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [PowerSeries.coeff_rescale,h₁,h₂] at h
  simp only [one_mul,Int.cast_neg,Int.cast_one,neg_one_mul,map_neg] at h
  have hz : PowerSeries.coeff (2*j) (row (-1) (s+1) (2*n+1) reciprocalWeight) = 0 := by linarith
  simp only [rowShell_signed,hz,Rat.cast_zero,mul_zero]

/-- Diagonal and signed-even specializations of a bivariate harmonic
period representation. The signed normalization gives the argument −z². -/
theorem companion_mixed_hasSum (s j : ℕ) :
    ∃ P : MvPolynomial (Bool×ℕ) ℚ, IsWeightedHomogeneous (fun v : Bool×ℕ => v.2+1) P (2*j) ∧
      ∀ (z : ℂ) (L : ℂ → ℂ → ((Bool×ℕ)→₀ℕ) → ℂ),
      (∀ (x y : ℂ), (x=z ∨ x= -z) → y=z → ∀ e ∈ P.support, HasSum (fun n : ℕ =>
        ∑ k ∈ range (n+1),(n.choose k:ℂ)*x^(n-k)*y^k*mixedIntegral s e (n-k) k) (L x y e)) →
      HasSum (fun n : ℕ => (ordinaryCompanion (s+1) j n:ℂ)*z^n)
        (∑ e ∈ P.support,((P.coeff e:ℚ):ℂ)*L z z e) ∧
      HasSum (fun n : ℕ => (alternatingCompanion (s+1) j n:ℂ)*(-z^2)^n)
        (∑ e ∈ P.support,((P.coeff e:ℚ):ℂ)*L (-z) z e) := by
  obtain ⟨P,hP,H⟩ := finite_mixed_hasSum s (2*j)
  refine ⟨P,hP,?_⟩
  intro z L hL
  refine ⟨(H z z _ (hL z z (Or.inl rfl) rfl)).congr_fun fun n => (rowShell_ordinary s j n z).symm,?_⟩
  have h0 (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => 2*k)) : rowShell s (2*j) (-z) z n = 0 := by
    have hodd : n=2*(n/2)+1 := by
      have h' : n≠2*(n/2) := fun he => hn ⟨n/2,he.symm⟩
      omega
    conv_lhs => rw [hodd]
    exact rowShell_signed_odd _ _ _ _
  have hi : Function.Injective (fun k : ℕ => 2*k) := fun i k he => by dsimp at he; omega
  have hs := (hi.hasSum_iff h0).mpr (H (-z) z _ (hL (-z) z (Or.inr rfl) rfl))
  exact hs.congr_fun (fun n => (rowShell_signed_even s j n z).symm)

end
end BinomialPowerSums.HarmonicPeriods
