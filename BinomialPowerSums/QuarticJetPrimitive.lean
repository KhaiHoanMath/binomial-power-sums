import BinomialPowerSums.QuarticJetCommutator
import BinomialPowerSums.PrimeJetIndependence

/-! # The primitive of the quartic seed is transcendental over the seed field

Assume the bilinear concomitant is algebraic. Partial differentiation
recovers the next two coordinates up to homogeneous solutions.
The residue at zero eliminates the possible corrections. This would
make the companion algebraic over the seed field, in contradiction to
its exceptional prime denominators.
-/

namespace BinomialPowerSums.QuarticJet

open PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

theorem g_transcendental : Transcendental S g := by
  have hs : S = field {f,laurentD f} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      let E := field {f,laurentD f}
      have hf : f ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      have hd : laurentD f ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact hf
      · rw [t,δ,Derivation.smul_apply,smul_eq_mul,← inc_Xr]
        exact E.div_mem (E.mul_mem (E.algebraMap_mem Xr) hd) hf
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact f_mem
      · change laurentD (jet (Companions.ordinaryCompanion 4 0) 0) ∈ S
        rw [laurentD_jet]
        exact seed_mem 1
  rw [hs]
  let F := Label.ordinary 1
  let i : Fin F.width := ⟨1,by decide⟩
  apply (companion_row F i).transcendental (by decide)
  intro z hz
  left
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact ⟨F,F.seedIndex,rfl,0,rfl⟩
  · exact ⟨F,F.seedIndex,rfl,1,(laurentD_jet _ 0).symm⟩

theorem h_transcendental : Transcendental S h := by
  intro ha
  apply g_transcendental
  rw [show g = h*f by rw [h,div_mul_cancel₀ _ f_ne]]
  exact ha.mul (isAlgebraic_algebraMap (A := L) (⟨_,f_mem⟩ : S))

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

namespace Partials

variable (d : Partials)

theorem δUj (hj : IsAlgebraic S j) : δ (d.U j - j) = 0 := by
  obtain ⟨c,hc⟩ := δ_j
  rw [map_sub,d.δU hj,hc,d.U.leibniz,d.ubase c,d.uf]
  simp [smul_eq_mul]

theorem δPj (hj : IsAlgebraic S j) :
    δ (d.P j) = (a+t)*d.P j - d.U j := by
  obtain ⟨c,hc⟩ := δ_j
  rw [d.δP hj,hc,d.P.leibniz,d.pbase c,d.pf,smul_zero,smul_zero,zero_add,zero_add]

theorem δ_correction (hj : IsAlgebraic S j) :
    δ (v + d.P j/(p*f)) = -(d.U j-j)/(p*f) - a*(v + d.P j/(p*f)) := by
  rw [map_add,δ_v,δ.leibniz_div,d.δPj hj,δ.leibniz,δ_p',δ_f]
  simp only [smul_eq_mul]
  field_simp [p_ne,f_ne]
  ring

theorem Uj (hj : IsAlgebraic S j) : d.U j = j :=
  sub_eq_zero.mp (remove_constant (d.δUj hj) (d.δ_correction hj))

theorem δPPj (hj : IsAlgebraic S j) :
    δ (d.P (d.P j)) = 2*(a+t)*d.P (d.P j) - d.P j := by
  rw [d.δP (d.P_alg hj),d.δPj hj,d.UP hj,d.Uj hj,map_sub,d.P.leibniz,map_add,d.pbase.a_zero,d.pt]
  simp only [smul_eq_mul]
  ring

theorem δ_difference (hj : IsAlgebraic S j) :
    δ (h - d.P (d.P j)/(p*f^2)) = (v+d.P j/(p*f))/f := by
  rw [map_sub,δ_h,δ.leibniz_div,d.δPPj hj,δ.leibniz,δ_p',δ.leibniz_pow,δ_f]
  simp only [smul_eq_mul]
  field_simp [p_ne,f_ne]
  ring

theorem difference_constant (hj : IsAlgebraic S j) :
    δ (h - d.P (d.P j)/(p*f^2)) = 0 := by
  have hc := d.δ_correction hj
  rw [d.Uj hj, sub_self, neg_zero, zero_div, zero_sub] at hc
  rw [d.δ_difference hj,remove_homogeneous (hc.trans (by ring)) (d.δ_difference hj),zero_div]

end Partials

/-- Transcendence of the first primitive over all derivatives of the seed. -/
theorem j_transcendental : Transcendental S j := by
  intro hj
  obtain ⟨d⟩ := partials_exist
  obtain ⟨c,hc⟩ := laurent_constant (d.difference_constant hj)
  have hf : IsAlgebraic S f := isAlgebraic_algebraMap (A := L) (⟨_,f_mem⟩ : S)
  have hp : IsAlgebraic S p :=
    isAlgebraic_algebraMap (A := L) (⟨p,by rw [← inc_p]; exact S.algebraMap_mem _⟩ : S)
  have hq : IsAlgebraic S (inc c) :=
    isAlgebraic_algebraMap (A := L) (⟨_,S.algebraMap_mem c⟩ : S)
  apply h_transcendental
  rw [sub_eq_iff_eq_add.mp hc,div_eq_mul_inv]
  exact hq.add ((d.P_alg (d.P_alg hj)).mul (hp.mul (hf.pow 2)).inv)

end
end BinomialPowerSums.QuarticJet
