import BinomialPowerSums.SplitExteriorPullback

/-! # The residue sequence for a smooth principal divisor in an adapted coframe

The ambient algebra need not be a polynomial algebra over its divisor. Choose a
closed coframe whose first differential is dt and whose remaining differentials
restrict to a coframe of A/(t). Logarithmic coefficients replace dt by dlog t.
Their numerator embeds in the ordinary exterior power of A and regular forms
have numerator tω. The residue is the normal coefficient reduced modulo t.
-/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open scoped ExteriorAlgebra Classical
open KaehlerDifferential RelativeTopDeRham ProductLogResidue.SplitLaurent
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d n : ℕ}

abbrev DivisorRing (t : A) := A ⧸ Ideal.span ({t} : Set A)
private abbrev reduce (t : A) : A →ₐ[K] DivisorRing t :=
  Ideal.Quotient.mkₐ K (Ideal.span ({t} : Set A))

@[simp] private theorem reduce_equation (t : A) : reduce (K:=K) t t = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)

/-- An adapted closed coframe. The coframes live on the actual ambient and
divisor Kähler modules. No decomposition of the algebra as B[t] is assumed. -/
structure Frame (K A : Type u) [Field K] [CommRing A] [Algebra K A] (t : A) (d : ℕ) where
  ambient : Module.Basis (Fin (d+1)) A Ω[A⁄K]
  divisor : Module.Basis (Fin d) (DivisorRing t) Ω[DivisorRing t⁄K]
  regular : Function.Injective (t * ·)
  normal : ambient 0 = D K A t
  tangent : ∀ i, KaehlerDifferential.map K K A (DivisorRing t) (ambient i.succ) = divisor i
  closed : ∀ i j, Function.Commute (frameDerivative ambient i) (frameDerivative ambient j)

variable {t : A} (F : Frame K A t d)

private def hasNormal (s : Fin n ↪o Fin (d+1)) : Prop := ∃ i, s i = 0
private theorem noNormal_tangent (s : Fin n ↪o Fin d) : ¬hasNormal (tangentTuple s) :=
  fun ⟨_,hi⟩ => (Fin.succ_ne_zero _) hi
private theorem hasNormal_normal (s : Fin n ↪o Fin d) : hasNormal (normalTuple s) := ⟨0,rfl⟩
private theorem normal_injective : Function.Injective (@normalTuple d n) := by
  intro s z h
  apply DFunLike.ext
  intro i
  exact Fin.succ_injective _ (congrArg (fun y : Fin (n+1) ↪o Fin (d+1) => y i.succ) h)

private def regularScale (t : A) (s : Fin n ↪o Fin (d+1)) : A := if hasNormal s then t else 1
private def numeratorScale (t : A) (s : Fin n ↪o Fin (d+1)) : A := if hasNormal s then 1 else t

/-- Coefficients in the ordered frame dlog t, b₁, …, b_d. -/
abbrev LogForms (A : Type u) (d n : ℕ) := CoordinateForm (d+1) n A

private def multiplier (c : (Fin n ↪o Fin (d+1)) → A) :
    LogForms A d n →ₗ[K] LogForms A d n where
  toFun f s := c s * f s
  map_add' f g := funext fun s => mul_add (c s) (f s) (g s)
  map_smul' a f := funext fun s => mul_smul_comm a (c s) (f s)

/-- Regular forms in the logarithmic frame, including functions. -/
def incl (n : ℕ) : (⋀[A]^n Ω[A⁄K]) →ₗ[K] LogForms A d n :=
  (multiplier (regularScale t)).comp ((formCoordinates F.ambient n).restrictScalars K).toLinearMap

/-- In the logarithmic coframe the coefficient of a regular form picks up
a factor t exactly in wedge directions that contain the normal cotangent. -/
theorem incl_coordinates (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) (s : Fin n ↪o Fin (d+1)) :
    incl F n x s = (if ∃ i, s i=0 then t else 1) * formCoordinates F.ambient n x s := by
  change regularScale t s * formCoordinates F.ambient n x s = _
  by_cases h : hasNormal s
  · have hs : regularScale t s = t := if_pos h
    have hz : ∃ i, s i=0 := h
    rw [hs,if_pos hz]
  · have hs : regularScale t s = 1 := if_neg h
    have hz : ¬∃ i, s i=0 := h
    rw [hs,if_neg hz]

/-- Numerator of the genuine form with denominator t. The image lies in
the ordinary exterior power of the ambient algebra. -/
def numerator (n : ℕ) : LogForms A d n →ₗ[K] ⋀[A]^n Ω[A⁄K] :=
  ((formCoordinates F.ambient n).symm.restrictScalars K).toLinearMap.comp (multiplier (numeratorScale t))

theorem numerator_injective (n : ℕ) : Function.Injective (numerator F n) := by
  intro a b h
  apply_fun (formCoordinates F.ambient n) at h
  change formCoordinates _ _ ((formCoordinates _ _).symm _) =
    formCoordinates _ _ ((formCoordinates _ _).symm _) at h
  simp only [LinearEquiv.apply_symm_apply] at h
  funext s
  have hs := congrFun h s
  change numeratorScale t s * a s = numeratorScale t s * b s at hs
  by_cases hz : hasNormal s
  · simpa [numeratorScale,hz] using hs
  · exact F.regular (by simpa [numeratorScale,hz] using hs)

theorem numerator_incl (n : ℕ) (a : ⋀[A]^n Ω[A⁄K]) : numerator F n (incl F n a) = t • a := by
  apply (formCoordinates F.ambient n).injective
  change (formCoordinates _ _) ((formCoordinates _ _).symm _) = _
  rw [LinearEquiv.apply_symm_apply, map_smul]
  funext s
  change numeratorScale t s * (regularScale t s * formCoordinates F.ambient n a s) =
    t * formCoordinates F.ambient n a s
  by_cases h : hasNormal s <;> simp [numeratorScale,regularScale,h]

theorem incl_injective (n : ℕ) : Function.Injective (incl F n) := by
  intro a b h
  apply (formCoordinates F.ambient n).injective
  funext s
  have hs := congrFun h s
  change regularScale t s * _ = regularScale t s * _ at hs
  by_cases hz : hasNormal s
  · exact F.regular (by simpa [regularScale,hz] using hs)
  · simpa [regularScale,hz] using hs

/-- Poincaré residue as a genuine Kähler exterior form of A/(t). -/
def residue (n : ℕ) : LogForms A d (n+1) →ₗ[K] ⋀[DivisorRing t]^n Ω[DivisorRing t⁄K] :=
  ((formCoordinates F.divisor n).symm.restrictScalars K).toLinearMap.comp
    (LinearMap.pi fun s => (reduce (K:=K) t).toLinearMap.comp (LinearMap.proj (normalTuple s)))

@[simp] theorem residue_coords (n : ℕ) (z : LogForms A d (n+1)) (s : Fin n ↪o Fin d) :
    formCoordinates F.divisor n (residue F n z) s = reduce (K:=K) t (z (normalTuple s)) := by
  change formCoordinates _ _ ((formCoordinates _ _).symm _) s = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem residue_surjective (n : ℕ) : Function.Surjective (residue F n) := by
  intro ω
  choose f hf using fun s : Fin n ↪o Fin d =>
    Ideal.Quotient.mk_surjective (I:=Ideal.span ({t} : Set A)) (formCoordinates F.divisor n ω s)
  refine ⟨Function.extend normalTuple f 0, (formCoordinates F.divisor n).injective ?_⟩
  funext s
  rw [residue_coords, normal_injective.extend_apply]
  exact hf s

theorem residue_incl (n : ℕ) (a : ⋀[A]^(n+1) Ω[A⁄K]) : residue F n (incl F (n+1) a) = 0 := by
  apply (formCoordinates F.divisor n).injective
  funext s
  rw [residue_coords, map_zero]
  change reduce (K:=K) t (regularScale t (normalTuple s) * _) = 0
  simp [regularScale,hasNormal_normal]

/-- Exactness of regular inclusion and residue in every positive degree. -/
theorem residue_ker (n : ℕ) : (residue F n).ker = LinearMap.range (incl F (n+1)) := by
  ext a
  constructor
  · intro h
    have hz : residue F n a = 0 := h
    have vanish (s : Fin n ↪o Fin d) : reduce (K:=K) t (a (normalTuple s)) = 0 := by
      rw [← residue_coords F n a s,hz,map_zero]; rfl
    have divide (s : Fin (n+1) ↪o Fin (d+1)) (hs : hasNormal s) : ∃ z, t*z = a s := by
      obtain ⟨u,rfl⟩ | ⟨u,rfl⟩ := tuple_cases s
      · exact False.elim ((noNormal_tangent u) hs)
      · obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp (vanish u))
        exact ⟨b, (mul_comm t b).trans hb⟩
    let w (s : Fin (n+1) ↪o Fin (d+1)) := if h : hasNormal s then (divide s h).choose else a s
    refine ⟨(formCoordinates F.ambient (n+1)).symm w, ?_⟩
    funext s
    change regularScale t s * formCoordinates _ _ ((formCoordinates _ _).symm w) s = _
    rw [LinearEquiv.apply_symm_apply]
    by_cases hs : hasNormal s
    · simpa [w,regularScale,hs] using (divide s hs).choose_spec
    · simp [w,regularScale,hs]
  · rintro ⟨b,rfl⟩
    exact residue_incl F n b

theorem incl_zero_surjective : Function.Surjective (incl F 0) := by
  intro w
  refine ⟨(formCoordinates F.ambient 0).symm w,?_⟩
  funext s
  have h : ¬hasNormal s := fun ⟨i,_⟩ => Fin.elim0 i
  change regularScale t s * formCoordinates _ _ ((formCoordinates _ _).symm w) s = _
  simp [regularScale,h]

private theorem tangent_dt {i : Fin (d+1)} (hi : i ≠ 0) : frameDerivative F.ambient i t = 0 := by
  change F.ambient.coord i (D K A t) = 0
  rw [← F.normal]
  simp [Module.Basis.coord_apply,hi]

/-- The logarithmic dual fields are t∂₀ and the regular tangential fields. -/
def logField (i : Fin (d+1)) : Derivation K A A :=
  if i = 0 then t • frameDerivative F.ambient i else frameDerivative F.ambient i

@[simp] theorem logField_zero : logField F 0 = t • frameDerivative F.ambient 0 := by simp [logField]
@[simp] theorem logField_succ (i : Fin d) : logField F i.succ = frameDerivative F.ambient i.succ := by
  simp [logField]

private theorem logField_commute (i j : Fin (d+1)) : Function.Commute (logField F i) (logField F j) := by
  intro a
  by_cases he : i = j
  · subst j; rfl
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · exact False.elim (he (hi.trans hj.symm))
  · subst i
    rw [logField_zero, show logField F j = frameDerivative F.ambient j from if_neg hj]
    change t * frameDerivative F.ambient 0 (frameDerivative F.ambient j a) =
      frameDerivative F.ambient j (t * frameDerivative F.ambient 0 a)
    rw [Derivation.leibniz,tangent_dt F hj]
    simpa only [smul_eq_mul,mul_zero,add_zero] using congrArg (t * ·) (F.closed 0 j a)
  · subst j
    rw [logField_zero, show logField F i = frameDerivative F.ambient i from if_neg hi]
    change frameDerivative F.ambient i (t * frameDerivative F.ambient 0 a) =
      t * frameDerivative F.ambient 0 (frameDerivative F.ambient i a)
    rw [Derivation.leibniz,tangent_dt F hi]
    simpa only [smul_eq_mul,mul_zero,add_zero] using congrArg (t * ·) (F.closed i 0 a)
  · simpa only [logField,if_neg hi,if_neg hj] using F.closed i j a

def logD (n : ℕ) : LogForms A d n →ₗ[K] LogForms A d (n+1) := coordinateD (logField F)

theorem logD_sq (n : ℕ) (a : LogForms A d n) : logD F (n+1) (logD F n a) = 0 :=
  coordinateD_squared _ (logField_commute F) a

private theorem omit_hasNormal (s : Fin (n+1) ↪o Fin (d+1)) (i : Fin (n+1)) (hi : s i ≠ 0) :
    hasNormal (omitDirection s i) ↔ hasNormal s := by
  constructor
  · rintro ⟨k,hk⟩; exact ⟨i.succAbove k,hk⟩
  · rintro ⟨k,hk⟩
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq_iff.mpr hki
    exact ⟨u, by change s (i.succAbove u) = 0; rw [hu,hk]⟩

private theorem field_scale (s : Fin (n+1) ↪o Fin (d+1)) (i : Fin (n+1)) (a : A) :
    logField F (s i) (regularScale t (omitDirection s i) * a) =
      regularScale t s * frameDerivative F.ambient (s i) a := by
  by_cases hi : s i = 0
  · have h1 : hasNormal s := ⟨i,hi⟩
    have h0 : ¬hasNormal (omitDirection s i) := by
      rintro ⟨z,hz⟩
      exact Fin.succAbove_ne i z (s.injective (hz.trans hi.symm))
    simp [regularScale,h1,h0,hi,logField,smul_eq_mul]
  · have hiff := omit_hasNormal s i hi
    by_cases hs : hasNormal s
    · simp [regularScale,hs,hiff.mpr hs,logField,hi,Derivation.leibniz,tangent_dt F hi,smul_eq_mul]
    · have ho : ¬hasNormal (omitDirection s i) := fun h => hs (hiff.mp h)
      simp [regularScale,hs,ho,logField,hi]

theorem incl_d (n : ℕ) (a : ⋀[A]^n Ω[A⁄K]) :
    logD F n (incl F n a) = incl F (n+1) (frameExteriorD F.ambient n a) := by
  funext s
  change (∑ i : Fin (n+1), (-1:ℤ)^i.val • logField F (s i)
    (regularScale t (omitDirection s i) * formCoordinates F.ambient n a (omitDirection s i))) =
      regularScale t s * formCoordinates F.ambient _ (frameExteriorD F.ambient n a) s
  rw [frameExteriorD_coords]
  change _ = _ * ∑ i : Fin (n+1), (-1:ℤ)^i.val • frameDerivative F.ambient (s i) _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [field_scale, mul_smul_comm]

/-- Tangential derivations descend to the actual divisor Kähler frame. -/
private theorem pullback_one_coord (i : Fin d) (z : Ω[A⁄K]) :
    F.divisor.coord i (KaehlerDifferential.map K K A (DivisorRing t) z) =
      reduce (K:=K) t (F.ambient.coord i.succ z) := by
  let L := ((F.divisor.coord i).restrictScalars A).comp (KaehlerDifferential.map K K A (DivisorRing t))
  let R := (Algebra.linearMap A (DivisorRing t)).comp (F.ambient.coord i.succ)
  have h : L = R := by
    apply F.ambient.ext
    intro j
    induction j using Fin.cases with
    | zero =>
      change F.divisor.coord i (KaehlerDifferential.map K K A (DivisorRing t) (F.ambient 0)) =
        reduce (K:=K) t (F.ambient.coord i.succ (F.ambient 0))
      rw [F.normal, KaehlerDifferential.map_D]
      change F.divisor.coord i (D K _ (reduce (K:=K) t t)) = _
      simp [Module.Basis.coord_apply,← F.normal]
    | succ j =>
      change F.divisor.coord i (KaehlerDifferential.map K K A (DivisorRing t) (F.ambient j.succ)) =
        reduce (K:=K) t (F.ambient.coord i.succ (F.ambient j.succ))
      rw [F.tangent]
      by_cases e : i = j
      · subst j; simp [Module.Basis.coord_apply]
      · simp [Module.Basis.coord_apply,e]
  exact LinearMap.congr_fun h z

private theorem tangent_reduce (i : Fin d) (a : A) :
    reduce (K:=K) t (frameDerivative F.ambient i.succ a) =
      frameDerivative F.divisor i (reduce (K:=K) t a) := by
  have h := pullback_one_coord F i (D K A a)
  rw [KaehlerDifferential.map_D] at h
  exact h.symm


/-- The frame on the divisor is itself closed: its tangent derivations descend
from a commuting subfamily of the ambient coordinate vector fields. -/
theorem divisor_fields_commute (i j : Fin d) :
    Function.Commute (frameDerivative F.divisor i) (frameDerivative F.divisor j) := by
  intro z
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (I:=Ideal.span ({t} : Set A)) z
  change reduce (K:=K) t a = z at ha
  subst z
  rw [← tangent_reduce F j, ← tangent_reduce F i, ← tangent_reduce F i, ← tangent_reduce F j]
  exact congrArg (reduce (K:=K) t) (F.closed i.succ j.succ a)

/-- Pulling back a genuine form to the divisor keeps its tangential
coefficients and reduces each of them modulo the equation. -/
theorem pullback_coords (w : ⋀[A]^n Ω[A⁄K]) (s : Fin n ↪o Fin d) :
    formCoordinates F.divisor n (exteriorPullback K A (DivisorRing t) n w) s =
      reduce (K:=K) t (formCoordinates F.ambient n w (tangentTuple s)) := by
  have hw : w ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n (M := Ω[A⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨v,rfl⟩ := h
    rw [exteriorPullback_wedge, formCoordinates_wedge, formCoordinates_wedge, AlgHom.map_det]
    congr 1
    ext i j
    exact pullback_one_coord F (s j) (v i)
  | zero =>
    simp
  | add x y _ _ hx hy =>
    simp only [map_add,Pi.add_apply,hx,hy]
  | smul a x _ hx =>
    simp only [map_smul,Pi.smul_apply]
    rw [← IsScalarTower.algebraMap_smul (DivisorRing t) a,map_smul,Pi.smul_apply,hx]
    exact (map_mul (reduce (K:=K) t) a (formCoordinates F.ambient n x (tangentTuple s))).symm

private theorem is_tangent_of_no_normal (s : Fin n ↪o Fin (d+1)) (h : ¬hasNormal s) :
    ∃ u, s = tangentTuple u := by
  have hn (i : Fin n) : s i ≠ 0 := fun hi => h ⟨i,hi⟩
  let u := OrderEmbedding.ofStrictMono (fun i => (s i).pred (hn i))
    (Fin.strictMono_pred_comp hn s.strictMono)
  exact ⟨u, DFunLike.ext _ _ (fun i => (Fin.succ_pred (s i) (hn i)).symm)⟩

/-- An intrinsic characterization of logarithmic numerators valid in every
degree: they are precisely the regular forms whose pullback to the divisor is
zero. Here the map on the right is the Kähler exterior pullback. -/
theorem numerator_range (n : ℕ) : LinearMap.range (numerator F n) =
    (exteriorPullback K A (DivisorRing t) n).ker.restrictScalars K := by
  ext w
  constructor
  · rintro ⟨a,rfl⟩
    change exteriorPullback K A (DivisorRing t) n (numerator F n a) = 0
    apply (formCoordinates F.divisor n).injective
    funext s
    rw [pullback_coords F, map_zero]
    change reduce (K:=K) t (formCoordinates F.ambient n ((formCoordinates F.ambient n).symm _) _) = 0
    rw [LinearEquiv.apply_symm_apply]
    change reduce (K:=K) t (numeratorScale t (tangentTuple s) * _) = 0
    simp [numeratorScale,noNormal_tangent]
  · intro h
    change exteriorPullback K A (DivisorRing t) n w = 0 at h
    let c := formCoordinates F.ambient n w
    have div (s : Fin n ↪o Fin (d+1)) (hs : ¬hasNormal s) : ∃ u, t*u = c s := by
      obtain ⟨v,rfl⟩ := is_tangent_of_no_normal s hs
      have hz : reduce (K:=K) t (c (tangentTuple v)) = 0 := by
        rw [show c (tangentTuple v) = formCoordinates F.ambient n w (tangentTuple v) from rfl,
          ← pullback_coords F w v,h,map_zero]
        rfl
      obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      exact ⟨u,(mul_comm t u).trans hu⟩
    let a (s : Fin n ↪o Fin (d+1)) := if hs : hasNormal s then c s else (div s hs).choose
    refine ⟨a,(formCoordinates F.ambient n).injective ?_⟩
    change formCoordinates _ _ ((formCoordinates _ _).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    funext s
    change numeratorScale t s * a s = c s
    by_cases hs : hasNormal s
    · simp [numeratorScale,a,hs]
    · simpa [numeratorScale,a,hs] using (div s hs).choose_spec

/-- The intrinsic regular numerator module is a model of logarithmic
forms with denominator t. -/
def logNumeratorEquiv (n : ℕ) : LogForms A d n ≃ₗ[K]
    ((exteriorPullback K A (DivisorRing t) n).ker.restrictScalars K) :=
  (LinearEquiv.ofInjective (numerator F n) (numerator_injective F n)).trans
    (LinearEquiv.ofEq _ _ (numerator_range F n))

private theorem normal_derivative (δ : Fin (d+1) → Derivation K A A)
    (w : LogForms A d (n+1)) (s : Fin (n+1) ↪o Fin d) :
    coordinateD δ w (normalTuple s) = δ 0 (w (tangentTuple s)) -
      coordinateD (fun i => δ i.succ) (w ∘ normalTuple) s := by
  change (∑ i : Fin (n+2), (-1:ℤ)^i.val • δ (normalTuple s i) (w (omitDirection (normalTuple s) i))) = _
  rw [Fin.sum_univ_succ]
  change (1:ℤ) • δ 0 (w (omitDirection (normalTuple s) 0)) +
    (∑ i : Fin (n+1), (-1:ℤ)^(i.val+1) • δ (s i).succ (w (omitDirection (normalTuple s) i.succ))) = _
  rw [one_smul,omit_normal_zero]
  change _ + _ = _ - ∑ i : Fin (n+1), (-1:ℤ)^i.val • δ (s i).succ (w (normalTuple (omitDirection s i)))
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [omit_normal_succ,pow_succ]
  simp

/-- The residue anticommutes with d. This is the shift by one in the
divisor de Rham complex. -/
theorem residue_d (n : ℕ) (a : LogForms A d (n+1)) :
    residue F (n+1) (logD F (n+1) a) = -frameExteriorD F.divisor n (residue F n a) := by
  apply (formCoordinates F.divisor (n+1)).injective
  funext s
  rw [residue_coords, map_neg, Pi.neg_apply, frameExteriorD_coords]
  change reduce (K:=K) t (coordinateD (logField F) a (normalTuple s)) = _
  rw [normal_derivative, logField_zero]
  change reduce (K:=K) t (t * frameDerivative F.ambient 0 _ - _) = _
  rw [map_sub,map_mul,reduce_equation,zero_mul,zero_sub]
  congr 1
  change reduce (K:=K) t (∑ i : Fin (n+1), (-1:ℤ)^i.val • logField F (s i).succ _) =
    ∑ i : Fin (n+1), (-1:ℤ)^i.val • frameDerivative F.divisor (s i)
      (formCoordinates F.divisor n (residue F n a) (omitDirection s i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,logField_succ,tangent_reduce,residue_coords]
  rfl


theorem residue_logD_zero (a : LogForms A d 0) : residue F 0 (logD F 0 a) = 0 := by
  obtain ⟨w,rfl⟩ := incl_zero_surjective F a
  rw [incl_d,residue_incl]

theorem divisorD_sq (n : ℕ) (a : ⋀[DivisorRing t]^n Ω[DivisorRing t⁄K]) :
    frameExteriorD F.divisor (n+1) (frameExteriorD F.divisor n a) = 0 := by
  obtain ⟨z,rfl⟩ := residue_surjective F n a
  have h := congrArg (residue F (n+2)) (logD_sq F (n+1) z)
  rw [residue_d,residue_d,map_neg,neg_neg,map_zero] at h
  exact h

end
end BinomialPowerSums.CartierFrameResidue
