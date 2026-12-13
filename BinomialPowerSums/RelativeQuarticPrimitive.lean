import BinomialPowerSums.RelativeQuarticPartials

/-! # Relative transcendence of the quartic primitive

The two residue obstructions are identities in the full Laurent field.
They therefore eliminate the same homogeneous corrections even when
the partial derivatives have a larger field of constants.
-/

namespace BinomialPowerSums.QuarticJet.Relative

open PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {A : Set L}

theorem h_transcendental (hg : Transcendental (base A) g) :
    Transcendental (base A) h := by
  intro ha
  apply hg
  rw [show g = h*f by rw [h,div_mul_cancel₀ _ f_ne]]
  exact ha.mul (isAlgebraic_algebraMap (A := L) (⟨_,f_mem A⟩ : base A))

private theorem remove_constant {c y : L} (hc : δ c = 0)
    (hy : δ y = -c/(p*f) - a*y) : c = 0 := by
  by_contra hn
  apply no_minus (y := y/(-c))
  rw [δ.leibniz_div,hy,map_neg,hc]
  simp only [smul_eq_mul]
  field_simp [p_ne,f_ne]
  ring

private theorem remove_homogeneous {z y : L} (hz : δ z = -a*z)
    (hy : δ y = z/f) : z = 0 := by
  by_contra hn
  apply no_plus (y := y/z)
  rw [δ.leibniz_div,hy,hz]
  simp only [smul_eq_mul]
  field_simp [f_ne]
  ring

namespace Pair

variable (d : Pair A)

theorem δUj (hj : IsAlgebraic (base A) j) : δ (d.U j - j) = 0 := by
  obtain ⟨c,hc⟩ := δ_j
  rw [map_sub,d.δU hj,hc,d.U.leibniz,d.ubase c,d.uf]
  simp [smul_eq_mul]

theorem δPj (hj : IsAlgebraic (base A) j) :
    δ (d.P j) = (a+t)*d.P j - d.U j := by
  obtain ⟨c,hc⟩ := δ_j
  rw [d.δP hj,hc,d.P.leibniz,d.pbase c,d.pf,smul_zero,smul_zero,zero_add,zero_add]

theorem δ_correction (hj : IsAlgebraic (base A) j) :
    δ (v + d.P j/(p*f)) = -(d.U j-j)/(p*f) - a*(v + d.P j/(p*f)) := by
  rw [map_add,δ_v,δ.leibniz_div,d.δPj hj,δ.leibniz,δ_p',δ_f]
  simp only [smul_eq_mul]
  field_simp [p_ne,f_ne]
  ring

theorem Uj (hj : IsAlgebraic (base A) j) : d.U j = j :=
  sub_eq_zero.mp (remove_constant (d.δUj hj) (d.δ_correction hj))

theorem δPPj (hj : IsAlgebraic (base A) j) :
    δ (d.P (d.P j)) = 2*(a+t)*d.P (d.P j) - d.P j := by
  rw [d.δP (d.P_alg hj),d.δPj hj,d.UP hj,d.Uj hj,map_sub,d.P.leibniz,map_add,d.pbase.a_zero,d.pt]
  simp only [smul_eq_mul]
  ring

theorem δ_difference (hj : IsAlgebraic (base A) j) :
    δ (h - d.P (d.P j)/(p*f^2)) = (v+d.P j/(p*f))/f := by
  rw [map_sub,δ_h,δ.leibniz_div,d.δPPj hj,δ.leibniz,δ_p',δ.leibniz_pow,δ_f]
  simp only [smul_eq_mul]
  field_simp [p_ne,f_ne]
  ring

theorem difference_constant (hj : IsAlgebraic (base A) j) :
    δ (h - d.P (d.P j)/(p*f^2)) = 0 := by
  have hc := d.δ_correction hj
  rw [d.Uj hj, sub_self, neg_zero, zero_div, zero_sub] at hc
  rw [d.δ_difference hj,remove_homogeneous (hc.trans (by ring)) (d.δ_difference hj),zero_div]

end Pair

/-- Transcendence of the first primitive over the relative seed field. -/
theorem j_transcendental (hδ : ∀ z ∈ A, δ z ∈ field A)
    (hi : AlgebraicIndependent (field A) ![f,t]) (hg : Transcendental (base A) g) :
    Transcendental (base A) j := by
  intro hj
  obtain ⟨d⟩ := pair_exists hδ hi
  obtain ⟨c,hc⟩ := laurent_constant (d.difference_constant hj)
  have hf : IsAlgebraic (base A) f := isAlgebraic_algebraMap (A := L) (⟨_,f_mem A⟩ : base A)
  have hp : IsAlgebraic (base A) p :=
    isAlgebraic_algebraMap (A := L) (⟨p,by rw [← inc_p]; exact (base A).algebraMap_mem _⟩ : base A)
  have hq : IsAlgebraic (base A) (inc c) :=
    isAlgebraic_algebraMap (A := L) (⟨_,(base A).algebraMap_mem c⟩ : base A)
  apply h_transcendental hg
  rw [sub_eq_iff_eq_add.mp hc,div_eq_mul_inv]
  exact hq.add ((d.P_alg (d.P_alg hj)).mul (hp.mul (hf.pow 2)).inv)

end
end BinomialPowerSums.QuarticJet.Relative
