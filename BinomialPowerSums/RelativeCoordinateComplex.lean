import BinomialPowerSums.RelativeTopDeRham
import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! # The relative exterior complex on the affine torus–cube

Increasing tuples index the coefficients of coordinate wedges. Removing one
direction gives an explicit signed formula for the exterior differential.
Commuting spatial derivatives cancel in pairs. Relative forms have vanishing
restrictions on every cube face, and the differential preserves this condition.

On the localized coordinate chart these coefficient arrays identify with all
exterior powers of the Kähler module. In positive dimension the image of the
last differential consists exactly of the divergences used in the relative
top quotient. In dimension zero its space of boundaries is zero.
-/

namespace BinomialPowerSums.RelativeTopDeRham

open Finset
noncomputable section

variable {d k : ℕ} {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A coordinate k-form is specified by its coefficients on increasing tuples of k directions. -/
abbrev CoordinateForm (d k : ℕ) (A : Type*) := (Fin k ↪o Fin d) → A

/-- Delete the indicated member of an increasing tuple. -/
def omitDirection (s : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) : Fin k ↪o Fin d :=
  i.succAboveOrderEmb.trans s

private theorem omit_swap (s : Fin (k+2) ↪o Fin d) (i j : Fin (k+1)) (hij : i ≤ j) :
    omitDirection (omitDirection s i.castSucc) j = omitDirection (omitDirection s j.succ) i := by
  apply DFunLike.ext
  intro l
  change j.removeNth (i.castSucc.removeNth (fun a => s a)) l =
    i.removeNth (j.succ.removeNth (fun a => s a)) l
  rw [Fin.removeNth_removeNth_eq_swap]
  simp [Fin.predAbove, not_lt_of_ge hij, Fin.succAbove]

/-- The usual exterior derivative on a coordinate chart. -/
def coordinateD (delta : Fin d → Derivation K A A) :
    CoordinateForm d k A →ₗ[K] CoordinateForm d (k+1) A where
  toFun w s := ∑ i : Fin (k+1), (-1:ℤ)^i.val • delta (s i) (w (omitDirection s i))
  map_add' f g := by ext s; simp [smul_add, sum_add_distrib]
  map_smul' a f := by ext s; simp [Finset.smul_sum]

/-- Exterior differentiation of a coefficient times a form is the usual
sum of its coefficient derivative wedged with the form and the differentiated form. -/
theorem coordinateD_mul (delta : Fin d → Derivation K A A) (a : A) (w : CoordinateForm d k A)
    (s : Fin (k+1) ↪o Fin d) :
    coordinateD delta (fun S => a * w S) s =
      (∑ i : Fin (k+1), (-1:ℤ)^i.val • (delta (s i) a * w (omitDirection s i))) +
      a * coordinateD delta w s := by
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • delta (s i) (a * w (omitDirection s i))) = _
  rw [show coordinateD delta w s =
    ∑ i : Fin (k+1), (-1:ℤ)^i.val • delta (s i) (w (omitDirection s i)) from rfl,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add, add_comm, mul_smul_comm ((-1:ℤ)^i.val)]
  rw [mul_comm (w (omitDirection s i))]

/-- The mixed partials cancel in pairs with opposite signs in the second exterior derivative. -/
theorem coordinateD_squared (delta : Fin d → Derivation K A A)
    (hd : ∀ i j, Function.Commute (delta i) (delta j)) (w : CoordinateForm d k A) :
    coordinateD delta (coordinateD delta w) = 0 := by
  ext s
  change (∑ i : Fin (k+2), (-1:ℤ)^i.val •
    delta (s i) (∑ j : Fin (k+1), (-1:ℤ)^j.val •
      delta (omitDirection s i j) (w (omitDirection (omitDirection s i) j)))) = 0
  simp only [map_sum, map_zsmul, Finset.smul_sum, Fin.sum_sum_eq_sum_triangle_add,
    Fin.val_castSucc, Fin.val_succ]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ici] at hj
  have ha : omitDirection s i.castSucc j = s j.succ := by
    simp [omitDirection, Fin.succAbove_of_le_castSucc, hj]
  have hb : omitDirection s j.succ i = s i.castSucc := by
    simp [omitDirection, Fin.succAbove_of_castSucc_lt, hj]
  rw [ha, hb, omit_swap s i j hj, hd (s i.castSucc) (s j.succ)]
  simp only [pow_succ, mul_neg, mul_one, neg_smul]
  rw [smul_comm]
  exact add_neg_cancel _

section Relative

variable {c : ℕ}

/-- A coefficient is constrained on a face precisely when its basis wedge
contains no differential in the normal direction. -/
def relativeCoordinateForms (K : Type*) [Field K] [Algebra K A]
    (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ) : Submodule K (CoordinateForm d k A) where
  carrier := {w | ∀ (s : Fin k ↪o Fin d) (j : Fin c), (∀ r : Fin k, s r ≠ normal j) → x j * (1-x j) ∣ w s}
  zero_mem' _ _ _ := dvd_zero _
  add_mem' hf hg s j h := dvd_add (hf s j h) (hg s j h)
  smul_mem' a f hf s j h := by
    change x j * (1-x j) ∣ a • f s
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hf s j h) _

/-- Coordinate differentiation in a tangent direction preserves vanishing
on the two parallel faces. -/
private theorem tangential_dvd (D : Derivation K A A) (z f : A) (hz : D z = 0)
    (h : z*(1-z) ∣ f) : z*(1-z) ∣ D f := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨D a, ?_⟩
  simp [D.leibniz, hz, smul_eq_mul]

/-- The coordinate exterior derivative preserves the relative face conditions in every degree. -/
theorem coordinateD_relative (delta : Fin d → Derivation K A A) (normal : Fin c → Fin d) (x : Fin c → A)
    (ht : ∀ i j, i ≠ normal j → delta i (x j) = 0)
    {w : CoordinateForm d k A} (hw : w ∈ relativeCoordinateForms K normal x k) :
    coordinateD delta w ∈ relativeCoordinateForms K normal x (k+1) := by
  intro s j hmiss
  rw [← Ideal.mem_span_singleton]
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • delta (s i) (w (omitDirection s i))) ∈ _
  apply Ideal.sum_mem
  intro i _
  apply (Ideal.span {x j*(1-x j)}).toAddSubgroup.zsmul_mem
  apply Ideal.mem_span_singleton.mpr
  apply tangential_dvd (delta (s i)) _ _ (ht _ _ (hmiss i))
  exact hw (omitDirection s i) j (fun r => hmiss (i.succAbove r))

/-- Differential of the complex of relative coordinate forms. -/
def relativeCoordinateD (delta : Fin d → Derivation K A A) (normal : Fin c → Fin d) (x : Fin c → A)
    (ht : ∀ i j, i ≠ normal j → delta i (x j) = 0) (k : ℕ) :
    relativeCoordinateForms K normal x k →ₗ[K] relativeCoordinateForms K normal x (k+1) where
  toFun w := ⟨coordinateD delta w.val, coordinateD_relative delta normal x ht w.prop⟩
  map_add' a b := Subtype.ext (map_add (coordinateD delta) a.val b.val)
  map_smul' a w := Subtype.ext (map_smul (coordinateD delta) a w.val)

theorem relativeCoordinateD_squared (delta : Fin d → Derivation K A A)
    (hd : ∀ i j, Function.Commute (delta i) (delta j)) (normal : Fin c → Fin d) (x : Fin c → A)
    (ht : ∀ i j, i ≠ normal j → delta i (x j) = 0) (w : relativeCoordinateForms K normal x k) :
    relativeCoordinateD delta normal x ht (k+1) (relativeCoordinateD delta normal x ht k w) = 0 :=
  Subtype.ext (coordinateD_squared delta hd w.val)

end Relative

section LastDifferential

variable {n c : ℕ}

/-- The oriented coefficient of the primitive omitting direction i. -/
def signedComponent (w : CoordinateForm (n+1) n A) (i : Fin (n+1)) : A :=
  (-1:ℤ)^i.val • w i.succAboveOrderEmb

/-- Evaluation of the top differential is the divergence of the signed coefficients. -/
theorem coordinateD_top (delta : Fin (n+1) → Derivation K A A) (w : CoordinateForm (n+1) n A) :
    coordinateD delta w (OrderIso.refl (Fin (n+1))).toOrderEmbedding =
      ∑ i, delta i (signedComponent w i) := by
  change (∑ i : Fin (n+1), (-1:ℤ)^i.val • delta i (w i.succAboveOrderEmb)) = _
  simp only [signedComponent, map_zsmul]

private theorem omit_injective : Function.Injective (@Fin.succAboveOrderEmb n) := by
  intro i j h
  have hx := congrArg (fun e : Fin n ↪o Fin (n+1) => Set.range e) h
  simp only [Fin.range_succAboveOrderEmb, compl_inj_iff] at hx
  exact Set.singleton_injective hx

private theorem sign_twice (i : Fin (n+1)) (a : A) :
    (-1:ℤ)^i.val • ((-1:ℤ)^i.val • a) = a := by
  rw [← mul_smul, ← mul_pow]
  simp

/-- Every choice of signed components on the omitted-coordinate wedges
gives a primitive. Its restriction to a face vanishes whenever its
corresponding normal component vanishes there. -/
theorem realize_relative_components (normal : Fin c → Fin (n+1)) (x : Fin c → A)
    (g : Fin (n+1) → A) (hg : ∀ j, x j*(1-x j) ∣ g (normal j)) :
    ∃ w : relativeCoordinateForms K normal x n, signedComponent w.val = g := by
  classical
  let f := Function.extend (@Fin.succAboveOrderEmb n) (fun i => (-1:ℤ)^i.val • g i) 0
  have hval (i : Fin (n+1)) : f i.succAboveOrderEmb = (-1:ℤ)^i.val • g i :=
    omit_injective.extend_apply _ _ _
  have hrel : f ∈ relativeCoordinateForms K normal x n := by
    intro s j hmiss
    by_cases he : ∃ i : Fin (n+1), i.succAboveOrderEmb = s
    · obtain ⟨i,rfl⟩ := he
      have hij : normal j = i := by
        by_contra h
        obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq h
        exact hmiss r hr
      rw [hval, ← hij, ← Ideal.mem_span_singleton]
      exact (Ideal.span {x j*(1-x j)}).toAddSubgroup.zsmul_mem
        (Ideal.mem_span_singleton.mpr (hg j)) _
    · rw [show f s = 0 from Function.extend_apply' _ _ _ he]
      exact dvd_zero _
  refine ⟨⟨f,hrel⟩,?_⟩
  funext i
  change (-1:ℤ)^i.val • f i.succAboveOrderEmb = g i
  rw [hval, sign_twice]

/-- The image of the top relative differential consists exactly of divergences
whose normal primitive coefficient vanishes on each of the two opposite faces. -/
theorem relative_top_image_iff (delta : Fin (n+1) → Derivation K A A)
    (normal : Fin c → Fin (n+1)) (x : Fin c → A) (a : A) :
    (∃ w : relativeCoordinateForms K normal x n,
      coordinateD delta w.val (OrderIso.refl (Fin (n+1))).toOrderEmbedding = a) ↔
      ∃ g : Fin (n+1) → A, (∀ j, x j*(1-x j) ∣ g (normal j)) ∧ ∑ i, delta i (g i) = a := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨signedComponent w.val, ?_, (coordinateD_top delta w.val).symm.trans hw⟩
    intro j
    have h := w.prop (normal j).succAboveOrderEmb j (Fin.succAbove_ne (normal j))
    rw [← Ideal.mem_span_singleton]
    exact (Ideal.span {x j*(1-x j)}).toAddSubgroup.zsmul_mem (Ideal.mem_span_singleton.mpr h) _
  · rintro ⟨g,hg,ha⟩
    obtain ⟨w,hw⟩ := realize_relative_components (K:=K) normal x g hg
    exact ⟨w, by rw [coordinateD_top, hw, ha]⟩

end LastDifferential

section Affine

variable {t c : ℕ}

open KaehlerDifferential RelativePeriodAlgebra

/-- The graded coordinate coefficients are exactly the components of the
exterior powers of the relative Kähler module in the ordered coordinate basis. -/
def kaehlerFormEquiv (B : MvPolynomial (Index t c) K) (k : ℕ) :
    (⋀[OpenRing B]^k Ω[OpenRing B⁄K]) ≃ₗ[OpenRing B] CoordinateForm (t+c) k (OpenRing B) :=
  ((((cotangentBasis B).reindex finSumFinEquiv).exteriorPower k).reindex
    Set.powersetCard.ofFinEmbEquiv.symm).equivFun

/-- The exterior derivative of the actual principal-open coordinate algebra. -/
def affineD (B : MvPolynomial (Index t c) K) (k : ℕ) :
    CoordinateForm (t+c) k (OpenRing B) →ₗ[K] CoordinateForm (t+c) (k+1) (OpenRing B) :=
  coordinateD fun i => fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i)

/-- In degree zero the coordinate differential gives the coefficients of the
universal Kähler derivative in the actual coordinate basis. -/
theorem affineD_of_function (B : MvPolynomial (Index t c) K) (a : OpenRing B)
    (s : Fin 1 ↪o Fin (t+c)) :
    affineD B 0 (fun _ => a) s =
      (cotangentBasis B).coord (finSumFinEquiv.symm (s 0)) (KaehlerDifferential.D K (OpenRing B) a) := by
  rw [cotangent_coord_D]
  change (∑ i : Fin 1, (-1:ℤ)^i.val •
    RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm (s i)) a) = _
  simp

theorem affineD_squared (B : MvPolynomial (Index t c) K) (w : CoordinateForm (t+c) k (OpenRing B)) :
    affineD B (k+1) (affineD B k w) = 0 :=
  coordinateD_squared _ (fun _ _ => fiber_fiber_commute _ _ _) w

/-- Every coordinate tangent to a cube face differentiates its defining equation to zero. -/
theorem frame_tangent_coordinate (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)
    (i : Fin d) (j : Fin c) (h : i ≠ e (.inr j)) :
    fiberDerivative (polarPolynomial B) (e.symm i) (coordinate B (.inr j)) = 0 := by
  have hij : (.inr j : Index t c) ≠ e.symm i := fun he => h (e.symm_apply_eq.mp he.symm)
  change fiberDerivative _ _ (algebraMap _ _ (MvPolynomial.X (.inr j) : MvPolynomial (Index t c) K)) = 0
  rw [fiberDerivative_algebraMap, MvPolynomial.pderiv_X_of_ne hij, map_zero]

/-- The relative exterior complex on the torus–cube complement in all degrees. -/
abbrev AffineRelativeForms (B : MvPolynomial (Index t c) K) (k : ℕ) :=
  relativeCoordinateForms K (fun j : Fin c => (finSumFinEquiv : Index t c ≃ _ ) (.inr j))
    (fun j => coordinate B (.inr j)) k

def affineRelativeD (B : MvPolynomial (Index t c) K) (k : ℕ) :
    AffineRelativeForms B k →ₗ[K] AffineRelativeForms B (k+1) :=
  relativeCoordinateD _ _ _ (frame_tangent_coordinate B finSumFinEquiv) k

theorem affineRelativeD_squared (B : MvPolynomial (Index t c) K) (w : AffineRelativeForms B k) :
    affineRelativeD B (k+1) (affineRelativeD B k w) = 0 :=
  Subtype.ext (affineD_squared B w.val)

/-- Computing the last coboundary of the full relative complex gives exactly
the previously constructed top-degree relative de Rham quotient. The equivalence
`e` orders the positive-dimensional coordinate frame. -/
theorem affine_topClass_eq_zero_iff_last_differential (B : MvPolynomial (Index t c) K)
    {n : ℕ} (e : Index t c ≃ Fin (n+1)) (a : OpenRing B) :
    topClass (coordinate B) (fiberDerivative (polarPolynomial B)) a = 0 ↔
      ∃ w : relativeCoordinateForms K (fun j : Fin c => e (.inr j)) (fun j => coordinate B (.inr j)) n,
        coordinateD (fun i => fiberDerivative (polarPolynomial B) (e.symm i)) w.val
          (OrderIso.refl (Fin (n+1))).toOrderEmbedding = a := by
  rw [topClass_eq_zero_iff, relative_top_image_iff]
  constructor
  · rintro ⟨g,hg,ha⟩
    refine ⟨fun i => g (e.symm i), ?_, ?_⟩
    · intro j
      simpa only [Equiv.symm_apply_apply] using (faceFactor_dvd_iff _ _).mpr (hg j)
    · exact (e.symm.sum_comp (fun i => fiberDerivative (polarPolynomial B) i (g i))).trans ha
  · rintro ⟨g,hg,ha⟩
    refine ⟨fun i => g (e i), fun j => (faceFactor_dvd_iff _ _).mp (hg j), ?_⟩
    have h := e.sum_comp (fun i => fiberDerivative (polarPolynomial B) (e.symm i) (g i))
    simpa only [Equiv.symm_apply_apply] using h.trans ha

/-- In dimension zero there is no preceding differential. -/
theorem point_topClass_eq_zero_iff (B : MvPolynomial (Index 0 0) K) (a : OpenRing B) :
    topClass (coordinate B) (fiberDerivative (polarPolynomial B)) a = 0 ↔ a = 0 := by
  rw [topClass_eq_zero_iff]
  constructor
  · rintro ⟨g,_,hg⟩
    simpa using hg.symm
  · intro h
    refine ⟨0, fun j => Fin.elim0 j, ?_⟩
    simp [h]

end Affine

section TopCohomology

open RelativePeriodAlgebra
variable {n c : ℕ}

private theorem full_frame_unique (s : Fin n ↪o Fin n) :
    s = (OrderIso.refl (Fin n)).toOrderEmbedding := by
  apply Set.powersetCard.ofFinEmbEquiv.injective
  apply Subtype.ext
  exact (Finset.eq_univ_of_card _ (by simp)).trans (Finset.eq_univ_of_card _ (by simp)).symm

/-- Every top form satisfies the boundary condition. Its sole coefficient
on the full coordinate frame identifies relative top forms with the coefficient ring. -/
def relativeTopEval (normal : Fin c → Fin n) (x : Fin c → A) :
    relativeCoordinateForms K normal x n ≃ₗ[K] A where
  toFun w := w.val (OrderIso.refl _).toOrderEmbedding
  invFun a := ⟨fun _ => a, by
    intro s j h
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective s.injective (normal j)
    exact False.elim (h i hi)⟩
  left_inv w := Subtype.ext (funext fun s => congrArg w.val (full_frame_unique s).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The next exterior degree is zero, so every top form is closed. -/
theorem above_top_eq_zero (w : CoordinateForm n (n+1) A) : w = 0 := by
  funext s
  have h := Fintype.card_le_of_injective s s.injective
  simp at h

section Affine
variable {t : ℕ}

/-- The relative top cohomology of the full ordered-coordinate exterior
complex is the quotient by the image of its last differential. -/
def affineTopCohomologyEquiv (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin (n+1)) :
    let delta := fun i => fiberDerivative (polarPolynomial B) (e.symm i)
    let normal := fun j : Fin c => e (.inr j)
    let x := fun j : Fin c => coordinate B (.inr j)
    (relativeCoordinateForms K normal x (n+1) ⧸
      LinearMap.range (relativeCoordinateD delta normal x (frame_tangent_coordinate B e) n)) ≃ₗ[K] OpenTop B := by
  dsimp only
  let delta := fun i => fiberDerivative (polarPolynomial B) (e.symm i)
  let normal := fun j : Fin c => e (.inr j)
  let x := fun j : Fin c => coordinate B (.inr j)
  let v := relativeTopEval (K:=K) normal x
  let phi := (topClass (coordinate B) (fiberDerivative (polarPolynomial B))).comp v.toLinearMap
  have hphi : Function.Surjective phi := (Submodule.mkQ_surjective _).comp v.surjective
  let ht := frame_tangent_coordinate B e
  let lastD := relativeCoordinateD delta normal x ht n
  have hk : LinearMap.range lastD = LinearMap.ker phi := by
    ext w
    change (∃ f, lastD f = w) ↔ topClass _ _ (v w) = 0
    rw [affine_topClass_eq_zero_iff_last_differential B e (v w)]
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨f,rfl⟩
    · rintro ⟨f,hf⟩
      exact ⟨f,v.injective hf⟩
  exact (Submodule.quotEquivOfEq _ _ hk).trans (phi.quotKerEquivOfSurjective hphi)

end Affine
end TopCohomology

section KaehlerExterior

open scoped Classical
open KaehlerDifferential RelativePeriodAlgebra
variable {t c : ℕ} (B : MvPolynomial (Index t c) K)

private abbrev orderedBasis := (cotangentBasis B).reindex finSumFinEquiv

private theorem exterior_coordinates (v : Fin k → Ω[OpenRing B⁄K]) (s : Fin k ↪o Fin (t+c)) :
    kaehlerFormEquiv B k (exteriorPower.ιMulti _ k v) s =
      (Matrix.of fun i j => (orderedBasis B).coord (s j) (v i)).det := by
  simp only [kaehlerFormEquiv, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply, orderedBasis]

/-- In the ordered Kähler coordinate frame a basis wedge has its single
coefficient equal to one. -/
private theorem coordinate_wedge (s u : Fin k ↪o Fin (t+c)) :
    kaehlerFormEquiv B k (exteriorPower.ιMulti _ k (fun i => orderedBasis B (s i))) u =
      if s = u then 1 else 0 := by
  classical
  let b := ((orderedBasis B).exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have h : b s = exteriorPower.ιMulti _ k (fun i => orderedBasis B (s i)) := by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply, Function.comp_def]
  rw [← h]
  exact b.equivFun_self _ _

/-- The chart differential on relative Kähler exterior powers. -/
def kaehlerExteriorD (k : ℕ) :
    (⋀[OpenRing B]^k Ω[OpenRing B⁄K]) →ₗ[K] (⋀[OpenRing B]^(k+1) Ω[OpenRing B⁄K]) :=
  (((kaehlerFormEquiv B (k+1)).symm.toLinearMap.restrictScalars K).comp (affineD B k)).comp
    ((kaehlerFormEquiv B k).toLinearMap.restrictScalars K)

/-- On every coefficient times a coordinate wedge, exterior differentiation
gives the universal Kähler differential of the coefficient wedged on the left. -/
theorem kaehlerExteriorD_coordinate_wedge (a : OpenRing B) (u : Fin k ↪o Fin (t+c)) :
    let dx := fun i => D K (OpenRing B) (coordinate B (finSumFinEquiv.symm (u i)))
    kaehlerExteriorD B k (a • exteriorPower.ιMulti _ k dx) =
      exteriorPower.ιMulti _ (k+1) (Fin.cons (D K (OpenRing B) a) dx) := by
  classical
  let dx := fun i => orderedBasis B (u i)
  have hdx (i) : dx i = D K (OpenRing B) (coordinate B (finSumFinEquiv.symm (u i))) := by
    simp [dx, orderedBasis, Module.Basis.reindex_apply]
  change kaehlerExteriorD B k (a • exteriorPower.ιMulti _ k (fun i => D K _ _)) = _
  simp_rw [← hdx]
  apply (kaehlerFormEquiv B (k+1)).injective
  ext s
  change kaehlerFormEquiv B (k+1) ((kaehlerFormEquiv B (k+1)).symm _) s = _
  rw [LinearEquiv.apply_symm_apply, exterior_coordinates, Matrix.det_succ_row_zero]
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm (s i))
    (kaehlerFormEquiv B k (a • exteriorPower.ιMulti _ k dx) (omitDirection s i))) = _
  apply Finset.sum_congr rfl
  intro i _
  let j := finSumFinEquiv.symm (s i)
  have hc : (orderedBasis B).coord (s i) (D K (OpenRing B) a) = fiberDerivative (polarPolynomial B) j a := by
    simpa [orderedBasis, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply, j] using cotangent_coord_D B j a
  have hminor :
      ((Matrix.of fun r q => (orderedBasis B).coord (s q) (Fin.cons (α := fun _ : Fin (k+1) => Ω[OpenRing B⁄K]) (D K (OpenRing B) a) dx r)).submatrix
        Fin.succ i.succAbove).det = kaehlerFormEquiv B k (exteriorPower.ιMulti _ k dx) (omitDirection s i) := by
    rw [exterior_coordinates]
    congr 1
  rw [hminor, Matrix.of_apply, Fin.cons_zero, hc, map_smul, Pi.smul_apply, smul_eq_mul,
    coordinate_wedge, zsmul_eq_mul]
  by_cases he : u = omitDirection s i <;> simp [he,j]

private theorem kaehlerExteriorD_coordinates (w : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    kaehlerFormEquiv B (k+1) (kaehlerExteriorD B k w) = affineD B k (kaehlerFormEquiv B k w) :=
  (kaehlerFormEquiv B (k+1)).apply_symm_apply _

/-- The Kähler exterior differential squares to zero on the polar open. -/
theorem kaehlerExteriorD_squared (w : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    kaehlerExteriorD B (k+1) (kaehlerExteriorD B k w) = 0 := by
  apply (kaehlerFormEquiv B (k+2)).injective
  rw [kaehlerExteriorD_coordinates, kaehlerExteriorD_coordinates, affineD_squared, map_zero]

end KaehlerExterior

section Parameter

open RelativePeriodAlgebra
open scoped Differential
variable {t c : ℕ} [Differential K]
attribute [local instance 2000] Ring.toIntAlgebra

/-- Relative forms in an ordered spatial frame. -/
abbrev FrameForms (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) (k : ℕ) :=
  relativeCoordinateForms K (fun j : Fin c => e (.inr j)) (fun j => coordinate B (.inr j)) k

/-- The relative exterior differential in the indicated frame. -/
abbrev frameD (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) (k : ℕ) :
    FrameForms B e k →ₗ[K] FrameForms B e (k+1) :=
  relativeCoordinateD _ _ _ (frame_tangent_coordinate B e) k

private theorem parameter_relative (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)
    (w : FrameForms B e k) :
    (fun s => parameterDerivative (polarPolynomial B) (w.val s)) ∈
      relativeCoordinateForms K (fun j : Fin c => e (.inr j)) (fun j => coordinate B (.inr j)) k := by
  intro s j hmiss
  obtain ⟨a,ha⟩ := w.prop s j hmiss
  let P := parameterDerivative (polarPolynomial B)
  refine ⟨P a, ?_⟩
  change P (w.val s) = _
  have h := parameter_coordinate (polarPolynomial B) (.inr j : Index t c)
  change P (coordinate B (.inr j)) = 0 at h
  rw [ha]
  simp [P.leibniz, h, smul_eq_mul]

/-- Differentiate the coefficients of the relative form while fixing its ordered differential factors. -/
def frameDegreeConnection (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) (k : ℕ) :
    PeriodSubquotient.Connection K (FrameForms B e k) where
  deriv :=
    { toFun := fun w => ⟨_,parameter_relative B e w⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun a b => Subtype.ext (funext fun s =>
        map_add (parameterDerivative (polarPolynomial B)) (a.val s) (b.val s)) }
  leibniz b w := by
    apply Subtype.ext
    funext s
    change parameterDerivative (polarPolynomial B) (b • w.val s) =
      b′ • w.val s + b • parameterDerivative (polarPolynomial B) (w.val s)
    simp only [Algebra.smul_def, Derivation.leibniz, parameter_algebraMap, Algebra.algebraMap_self_apply]
    ring

/-- The differential in each frame commutes with coefficientwise parameter differentiation. -/
theorem frameD_horizontal (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) (k : ℕ) :
    (frameDegreeConnection B e k).Horizontal (frameDegreeConnection B e (k+1)) (frameD B e k) := by
  intro w
  apply Subtype.ext
  funext s
  symm
  change parameterDerivative (polarPolynomial B)
      (∑ i : Fin (k+1), (-1:ℤ)^i.val • fiberDerivative (polarPolynomial B) (e.symm (s i))
        (w.val (omitDirection s i))) =
    ∑ i : Fin (k+1), (-1:ℤ)^i.val • fiberDerivative (polarPolynomial B) (e.symm (s i))
      (parameterDerivative (polarPolynomial B) (w.val (omitDirection s i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, parameter_fiber_commute (polarPolynomial B) (e.symm (s i))]

/-- The parameter connection on each degree in the standard torus–cube order. -/
abbrev relativeDegreeConnection (B : MvPolynomial (Index t c) K) (k : ℕ) :
    PeriodSubquotient.Connection K (AffineRelativeForms B k) := frameDegreeConnection B finSumFinEquiv k

/-- The relative exterior differential is horizontal. -/
theorem affineRelativeD_horizontal (B : MvPolynomial (Index t c) K) (w : AffineRelativeForms B k) :
    (relativeDegreeConnection B (k+1)).deriv (affineRelativeD B k w) =
      affineRelativeD B k ((relativeDegreeConnection B k).deriv w) :=
  (frameD_horizontal B finSumFinEquiv k w).symm

/-- The cohomology connection obtained from the degreewise connection by dividing
out the image of the last differential. Its stability follows from horizontality of that differential. -/
def topCohomologyConnection {n : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin (n+1)) :
    PeriodSubquotient.Connection K (FrameForms B e (n+1) ⧸ LinearMap.range (frameD B e n)) :=
  (frameDegreeConnection B e (n+1)).quotient _ (frameD_horizontal B e n).range_stable

omit [Differential K] in
/-- On a representative the comparison takes its full-frame coefficient. -/
theorem affineTopCohomologyEquiv_mk {n : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin (n+1))
    (w : FrameForms B e (n+1)) :
    affineTopCohomologyEquiv B e (Submodule.Quotient.mk w) =
      topClass (coordinate B) (fiberDerivative (polarPolynomial B)) (w.val (OrderIso.refl _).toOrderEmbedding) := by
  rfl

/-- The identification of top cohomology with the divergence quotient is an
isomorphism of differential modules with their independently constructed connections. -/
theorem affineTopCohomologyEquiv_horizontal {n : ℕ} (B : MvPolynomial (Index t c) K)
    (e : Index t c ≃ Fin (n+1)) :
    (topCohomologyConnection B e).Horizontal (openConnection B) (affineTopCohomologyEquiv B e).toLinearMap := by
  intro v
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change affineTopCohomologyEquiv B e (Submodule.Quotient.mk ((frameDegreeConnection B e (n+1)).deriv w)) =
    (openConnection B).deriv (affineTopCohomologyEquiv B e (Submodule.Quotient.mk w))
  rw [affineTopCohomologyEquiv_mk, affineTopCohomologyEquiv_mk]
  rfl

omit [Differential K] in
/-- On a zero-dimensional chart all degree-zero forms are closed and there are no
incoming boundaries. Taking their coefficient identifies them with the top quotient. -/
def pointCohomologyEquiv (B : MvPolynomial (Index 0 0) K) :
    AffineRelativeForms B 0 ≃ₗ[K] OpenTop B := by
  let ev := relativeTopEval (K:=K) (fun j : Fin 0 => finSumFinEquiv (.inr j : Index 0 0))
    (fun j => coordinate B (.inr j))
  let f := (topClass (coordinate B) (fiberDerivative (polarPolynomial B))).comp ev.toLinearMap
  refine LinearEquiv.ofBijective f ⟨?_,(Submodule.mkQ_surjective _).comp ev.surjective⟩
  intro u v h
  apply ev.injective
  apply sub_eq_zero.mp
  apply (point_topClass_eq_zero_iff B _).mp
  rw [map_sub]
  exact sub_eq_zero.mpr h

/-- The degree-zero comparison on a point commutes with parameter differentiation. -/
theorem pointCohomologyEquiv_horizontal (B : MvPolynomial (Index 0 0) K) :
    (relativeDegreeConnection B 0).Horizontal (openConnection B) (pointCohomologyEquiv B).toLinearMap :=
  fun _ => rfl

end Parameter

end
end BinomialPowerSums.RelativeTopDeRham
