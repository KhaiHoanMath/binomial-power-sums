import BinomialPowerSums.QuadraticRows
import BinomialPowerSums.OddOrders

/-! # Transfer of quadratic row differences to finite moments

The two successive shifted rows determine a quadratic moment. The first
component is left arbitrary for the odd and even predecessor normalizations.
-/

namespace BinomialPowerSums

open Polynomial Filter Finset ArithmeticTransfer

/-- The scaled quadratic difference of adjacent rows. -/
def quadraticDifference (r n : ℕ) : ℚ :=
  ((ordinary r (n+2) : ℚ) - (2+(r : ℚ)*((n : ℚ)+1))*(ordinary r (n+1) : ℚ))/((n : ℚ)+1)^2

/-- Integral numerator of the moment in the second row correction. -/
def momentSample (r a : ℕ) : ℤ :=
  (r.choose 2 : ℤ)*(a : ℤ)^2*(ordinary r a : ℤ) - (2*(r.choose 2 : ℤ)+2*r)*(quadraticMoment r a : ℤ)

private theorem tracks_square_quotient (x : ℕ → ℤ) (c : ℤ)
    (h : ∀ p : ℕ, p.Prime → (x p : ZMod (p^3)) = (p : ZMod (p^3))^2*(c : ZMod (p^3))) :
    Tracks (fun p => (x p : ℚ)/(p : ℚ)^2) (c : ℚ) := by
  filter_upwards [] with p hp
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((p^3 : ℕ) : ℤ) ∣ x p - (p : ℤ)^2*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [h p hp]
  obtain ⟨z,hz⟩ := hd
  have he : (x p : ℚ) - (p : ℚ)^2*(c : ℚ) = (p : ℚ)^3 * (z : ℚ) := by exact_mod_cast hz
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : (x p : ℚ)/(p : ℚ)^2 - (c : ℚ) = (p : ℚ)*(z : ℚ) := by
    field_simp
    linear_combination he
  rw [hr, padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
    (padicNorm.padicNorm_p_lt_one hp.one_lt)

/-- A polynomial relation for the predecessor term, the next row and its quadratic difference. -/
def quadraticRelation (u : ℕ → ℚ) (r N : ℕ) (A B C : ℂ[X]) : Prop := ∀ n ≥ N,
    A.eval (n : ℂ)*(u n : ℂ) + B.eval (n : ℂ)*(ordinary r (n+1) : ℂ) +
      C.eval (n : ℂ)*(quadraticDifference r n : ℂ) = 0

/-- Transfer a polynomial relation to a fixed quadratic moment. -/
theorem quadratic_moment_transfer {N r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℚ) (A B C : ℂ[X])
    (h : quadraticRelation u r N A B C) (a : ℕ) (w₀ : ℚ)
    (hu : Tracks (fun p => u (p*a+(p-1))) w₀) :
    A.eval (-1)*(w₀ : ℂ) + B.eval (-1)*(ordinary r (a+1) : ℂ) +
      C.eval (-1)*((momentSample r (a+1) : ℂ)/((a : ℂ)+1)^2) = 0 := by
  let n (p : ℕ) := p*a+(p-1)
  let S := a+1
  have hS : (S : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have idx (p : ℕ) (hp : p.Prime) : n p+1 = p*S := by dsimp [n,S]; rw [Nat.mul_succ]; have := hp.pos; omega
  have ht : Tracks (fun p => (n p : ℚ)) (-1) := by
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using
      (tracks_of_residues (fun p => (n p : ℤ)) (-1) (by
        filter_upwards [] with p hp
        simp [n, Nat.cast_sub hp.pos]))
  have hv : Tracks (fun p => (ordinary r (n p+1) : ℚ)) (ordinary r S : ℚ) := by
    apply tracks_of_residues (fun p => (ordinary r (n p+1) : ℤ)) (ordinary r S : ℤ)
    filter_upwards [] with p hp
    simp only [Int.cast_natCast,idx p hp]
    simpa using ordinary_lucas hp (by omega : 0<r) S 0 hp.pos
  let x (p : ℕ) : ℤ := (ordinary r (p*S+1) : ℤ) - (2+(r : ℤ)*(p : ℤ)*S)*(ordinary r (p*S) : ℤ)
  have hx : Tracks (fun p => (x p : ℚ)/(p : ℚ)^2) (momentSample r S : ℚ) := by
    apply tracks_square_quotient
    intro p hp
    simpa [x,momentSample] using ordinary_power_mod_cube hr hp S
  have hw : Tracks (fun p => quadraticDifference r (n p)) ((momentSample r S : ℚ)/(S : ℚ)^2) := by
    have hs := hx.mul (Tracks.const ((S : ℚ)^2)⁻¹)
    filter_upwards [hs] with p H hp
    have hi : (n p : ℚ)+1 = (p : ℚ)*S := by exact_mod_cast idx p hp
    have hi' : n p+2 = p*S+1 := by have := idx p hp; omega
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have he : quadraticDifference r (n p) = ((x p : ℚ)/(p : ℚ)^2)*((S : ℚ)^2)⁻¹ := by
      simp only [quadraticDifference,x,idx p hp,hi',hi,Int.cast_sub,Int.cast_add,Int.cast_mul,
        Int.cast_ofNat,Int.cast_natCast]
      field_simp
    simpa only [he,div_eq_mul_inv] using H hp
  let P : Fin 3 → ℂ[X] := ![A,B,C]
  let v : Fin 3 → ℕ → ℚ := ![fun p => u (n p), fun p => ordinary r (n p+1),
    fun p => quadraticDifference r (n p)]
  let w : Fin 3 → ℚ := ![w₀,ordinary r S,(momentSample r S : ℚ)/(S : ℚ)^2]
  have hw' (i : Fin 3) : Tracks (v i) (w i) := by fin_cases i <;> first | exact hu | exact hv | exact hw
  have hR : ∀ᶠ p : ℕ in atTop, p.Prime → ∑ i, (P i).eval ((n p : ℚ) : ℂ)*(v i p : ℂ) = 0 := by
    filter_upwards [eventually_ge_atTop (N+1)] with p hp _
    simpa [Fin.sum_univ_three,P,v] using h (n p) (by dsimp [n]; omega)
  simpa [Fin.sum_univ_three,P,w,S] using transfer_samples P ht hw' hR

/-- A common root for all coefficient triples forces the leading coefficient to vanish. -/
theorem quadratic_order_descent {N r : ℕ} (u : ℕ → ℚ)
    (hroots : ∀ A B C : ℂ[X], quadraticRelation u r N A B C → A.IsRoot (-1) ∧ B.IsRoot (-1) ∧ C.IsRoot (-1))
    (A B C : ℂ[X]) (h : quadraticRelation u r N A B C) : A = 0 := by
  by_contra hA
  obtain ⟨h1,h2,h3⟩ := hroots A B C h
  obtain ⟨A',ha⟩ := dvd_iff_isRoot.2 h1
  obtain ⟨B',hb⟩ := dvd_iff_isRoot.2 h2
  obtain ⟨C',hc⟩ := dvd_iff_isRoot.2 h3
  have hA' : A' ≠ 0 := by rintro rfl; simp [ha] at hA
  have hdeg : A'.natDegree < A.natDegree := by
    rw [ha, Polynomial.natDegree_mul (X_sub_C_ne_zero _) hA', natDegree_X_sub_C]
    omega
  have h' : quadraticRelation u r N A' B' C' := by
    intro n hn
    have hs := h n hn
    rw [ha,hb,hc] at hs
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hs
    have hne : (n : ℂ) - -1 ≠ 0 := by rw [sub_neg_eq_add]; exact_mod_cast Nat.succ_ne_zero n
    apply (mul_eq_zero.mp _).resolve_left hne
    linear_combination hs
  exact hA' (quadratic_order_descent u hroots A' B' C' h')
termination_by A.natDegree
decreasing_by exact hdeg

end BinomialPowerSums
