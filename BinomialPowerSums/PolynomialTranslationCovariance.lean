import BinomialPowerSums.PolynomialTranslationSpace

/-!
# Affine and semilinear covariance of translation spaces

The space of translations preserving polynomial relations is unaffected
by translating the original tuple by base-field elements. A compatible
pair of field automorphisms transports this space semilinearly. These
statements allow an action on a homogeneous solution field to act on the
translation directions of its inhomogeneous extensions.
-/

namespace BinomialPowerSums.PolynomialTranslation

open MvPolynomial
noncomputable section

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Moving the origin by a base-field tuple preserves every allowable
translation direction. -/
theorem Preserves.translate {u : ι → L} {v : ι → K}
    (hv : Preserves u v) (w : ι → K) :
    Preserves (fun i => u i + algebraMap K L (w i)) v := by
  intro P hP
  have hQ : aeval u (shift w P) = 0 := by simpa only [aeval_shift] using hP
  have ht := hv (shift w P) hQ
  rw [aeval_shift] at ht
  convert ht using 1
  congr 2
  funext i
  ring

/-- Translation of the origin does not change the relation-preserving
translation space. -/
theorem preserves_translate_iff (u : ι → L) (v w : ι → K) :
    Preserves (fun i => u i + algebraMap K L (w i)) v ↔ Preserves u v := by
  constructor
  · intro h
    have ht := h.translate (-w)
    simpa only [Pi.neg_apply,map_neg,add_neg_cancel_right] using ht
  · exact fun h => h.translate w

/-- Evaluation commutes with compatible coefficient and extension-field
automorphisms. -/
theorem aeval_map_compatible (κ : K ≃+* K) (σ : L ≃+* L)
    (hκσ : ∀ c, σ (algebraMap K L c) = algebraMap K L (κ c))
    (u : ι → L) (P : MvPolynomial ι K) :
    σ (aeval u P) = aeval (fun i => σ (u i)) (map κ.toRingHom P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hκσ c
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P i hP => simp only [map_mul,aeval_X,map_X,hP]

/-- Compatible automorphisms carry relation-preserving translations to
the corresponding semilinearly transformed directions. -/
theorem Preserves.semilinear {u : ι → L} {v : ι → K}
    (hv : Preserves u v) (κ : K ≃+* K) (σ : L ≃+* L)
    (hκσ : ∀ c, σ (algebraMap K L c) = algebraMap K L (κ c)) :
    Preserves (fun i => σ (u i)) (fun i => κ (v i)) := by
  intro P hP
  let Q := map κ.symm.toRingHom P
  have hQmap : map κ.toRingHom Q = P := by
    change map κ.toRingHom (map κ.symm.toRingHom P) = P
    rw [map_map]
    have h : κ.toRingHom.comp κ.symm.toRingHom = RingHom.id K := by
      ext c
      exact κ.apply_symm_apply c
    rw [h,map_id]
  have hQ : aeval u Q = 0 := by
    apply σ.injective
    rw [map_zero,aeval_map_compatible κ σ hκσ,hQmap]
    exact hP
  have ht := congrArg σ (hv Q hQ)
  rw [map_zero,aeval_map_compatible κ σ hκσ,hQmap] at ht
  simpa only [map_add,hκσ] using ht

/-- An automorphism which moves the tuple by a base-field translation
acts on its relation-preserving translation space through its action on
the base field. -/
theorem Preserves.affine_semilinear {u : ι → L} {v : ι → K}
    (hv : Preserves u v) (κ : K ≃+* K) (σ : L ≃+* L)
    (hκσ : ∀ c, σ (algebraMap K L c) = algebraMap K L (κ c))
    (w : ι → K) (hu : ∀ i, σ (u i) = u i + algebraMap K L (w i)) :
    Preserves u (fun i => κ (v i)) := by
  have h := hv.semilinear κ σ hκσ
  simp only [hu] at h
  exact (preserves_translate_iff u _ w).mp h

end
end BinomialPowerSums.PolynomialTranslation
