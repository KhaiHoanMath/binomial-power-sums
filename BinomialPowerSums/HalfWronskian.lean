import BinomialPowerSums.HalfOdd
import BinomialPowerSums.PrimeJetIndependence
import BinomialPowerSums.AperyConstants

/-! # A shifted Wronskian at the first alternating exception

The exceptional coefficient occurs at M = (p+1)/2. On applying
2θ−1, its multiplier is exactly p. The odd harmonic row may already
have a simple pole at M−1, so we use the weak version of the jump test.
-/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries Filter Finset Companions PrimeJet CompanionJets AperyConstants
open scoped PowerSeries
noncomputable section

abbrev edge := front (.alternating 0)

def skew (x h : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (C 2 * euler x - x)*h - x*(C 2 * euler h)

def term (x h : ℚ⟦X⟧) (ij : ℕ × ℕ) :=
  (2*(ij.1:ℚ)-1-2*(ij.2:ℚ)) * coeff ij.1 x * coeff ij.2 h

theorem coeff_skew (x h : ℚ⟦X⟧) (n : ℕ) :
    coeff n (skew x h) = ∑ ij ∈ antidiagonal n, term x h ij := by
  rw [skew,map_sub,coeff_mul,coeff_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro ij _
  rw [map_sub,coeff_C_mul,coeff_C_mul,coeff_euler,coeff_euler,term]
  ring

theorem edge_eq {p : ℕ} (hp : p.Prime) (ho : 2 < p) : 2*(edge p : ℚ)-1 = p := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two ho.ne'
  have he : 2*edge p=p+1 := by simp only [edge,front]; omega
  have he' : 2*(edge p : ℚ)=(p:ℚ)+1 := by exact_mod_cast he
  rw [he',add_sub_cancel_right]

theorem den_term {x h : ℚ⟦X⟧} {i j p : ℕ} (hi : denExponent p (coeff i x) = 0) :
    denExponent p (term x h (i,j)) ≤ denExponent p (coeff j h) := by
  unfold term
  dsimp only
  have hz : denExponent p (2*(i:ℚ)-1-2*(j:ℚ)) = 0 := by
    rw [show 2*(i:ℚ)-1-2*(j:ℚ) = ((2*(i:ℤ)-1-2*(j:ℤ) : ℤ) : ℚ) by push_cast; rfl]
    exact (show ∀ z : ℤ, denExponent p (z : ℚ) = 0 from fun z => by simp [denExponent]) _
  exact (den_mul p _ _).trans (by
    have ha := den_mul p (2*(i:ℚ)-1-2*(j:ℚ)) (coeff i x)
    rw [hi,hz] at ha
    omega)

theorem early_terms {x h : ℚ⟦X⟧} {p n k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ i < edge p, denExponent p (coeff i x) = 0)
    (hh : ∀ i ≤ edge p, denExponent p (coeff i h) ≤ allowance (edge p) 1 i)
    {S : Finset (ℕ × ℕ)} (hn : n ≤ edge p)
    (hs : ∀ ij ∈ S, ij.1 + ij.2 = n ∧ ij.1 < edge p) :
    denExponent p (∑ ij ∈ S, term x h ij) ≤ allowance (edge p) k n := by
  apply den_sum
  rintro ⟨i,j⟩ hij
  obtain ⟨he,hl⟩ := hs (i,j) hij
  change i+j=n at he
  exact (den_term (hx i hl)).trans ((hh j (by omega)).trans
    (by unfold allowance; split_ifs <;> omega))

theorem skew_peak {x h : ℚ⟦X⟧} {p k : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hh : coeff 0 h ≠ 0) (hb : ((coeff 0 h)⁻¹).den < p)
    (hx : k+1 < denExponent p (coeff (edge p) x)) :
    k < denExponent p (term x h (edge p,0)) := by
  have he : term x h (edge p,0) = p * coeff (edge p) x * coeff 0 h := by
    simp [term,edge_eq hp ho]
  have ha := den_mul p (term x h (edge p,0)) (coeff 0 h)⁻¹
  have hb' := den_mul p (p:ℚ)⁻¹ ((p:ℚ) * coeff (edge p) x)
  have hv : denExponent p ((p:ℚ)⁻¹) = 1 := by
    unfold denExponent
    rw [Rat.den_inv_of_ne_zero (by exact_mod_cast hp.ne_zero), Rat.num_natCast,
      Int.natAbs_natCast,hp.factorization_self]
  rw [he, mul_assoc _ (coeff 0 h), mul_inv_cancel₀ hh,mul_one,den_zero_of_lt hb] at ha
  rw [inv_mul_cancel_left₀ (by exact_mod_cast hp.ne_zero),hv] at hb'
  rw [he]
  omega

theorem skew_jump {x h : ℚ⟦X⟧} {k : ℕ} (hk : 1 ≤ k)
    (hx : Jump edge (k+1) x) (hh : h ∈ rationalRing edge 1) (hu : coeff 0 h ≠ 0) :
    WeakJump edge k (skew x h) := by
  filter_upwards [hx,hh 0,eventually_gt_atTop 2,eventually_gt_atTop ((coeff 0 h)⁻¹).den]
    with p h₁ h₂ ho hb hp
  have he : 0 < edge p := by simp only [edge,front]; omega
  obtain ⟨h₃,h₄⟩ := h₁ hp
  have hd : ∀ i ≤ edge p, denExponent p (coeff i h) ≤ allowance (edge p) 1 i := h₂ hp he
  constructor
  · intro i hi
    rw [coeff_skew]
    apply early_terms hk h₃ hd hi.le
    rintro ⟨a,b⟩ hab
    have hab' : a+b=i := mem_antidiagonal.mp hab
    exact ⟨hab',by dsimp; omega⟩
  · have hl := skew_peak hp ho hu hb h₄
    have hm : (edge p,0) ∈ antidiagonal (edge p) := mem_antidiagonal.mpr (Nat.add_zero _)
    have ht : denExponent p (∑ ij ∈ (antidiagonal (edge p)).erase (edge p,0), term x h ij) ≤
        allowance (edge p) k (edge p) := by
      apply early_terms hk h₃ hd le_rfl
      rintro ⟨a,b⟩ hab
      obtain ⟨hne,hab'⟩ := mem_erase.mp hab
      have hs : a+b=edge p := mem_antidiagonal.mp hab'
      refine ⟨hs,?_⟩
      change a < edge p
      by_contra! hge
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [coeff_skew,← sum_erase_add _ _ hm,denExponent_add_eq p
      (ht.trans_lt (by unfold allowance; split <;> omega))]
    exact hl

end
end BinomialPowerSums.HalfBlocks
