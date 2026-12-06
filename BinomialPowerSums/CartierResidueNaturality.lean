import BinomialPowerSums.CartierResidueEquation
import BinomialPowerSums.UniversalDeRhamSheaf

/-! # Restriction of Poincaré residue on smooth Cartier charts

For a homomorphism of chart algebras carrying the first equation to a unit
times the second, the induced restrictions on the complement and the divisor
commute with Poincaré residue.  The complement map is constructed by the
universal property of localization and the divisor map by quotient descent. -/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open CategoryTheory KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary
  CartierLogLocalization UniversalExterior
open scoped ExteriorAlgebra Classical
universe u
variable {K A B S T : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
variable [Algebra K A] [Algebra K B] [Algebra K S] [Algebra K T]
variable [Algebra A S] [IsScalarTower K A S] [Algebra B T] [IsScalarTower K B T]
variable {t : A} {s : B} [IsLocalization.Away t S] [IsLocalization.Away s T]
variable (f : A →ₐ[K] B) (u : Bˣ) (h : f t = (u:B) * s)

/-- The induced map between the punctured algebras. -/
def punctureMap : S →ₐ[K] T :=
  IsLocalization.Away.liftAlgHom t (f:=(IsScalarTower.toAlgHom K B T).comp f) (by
    change IsUnit (algebraMap B T (f t))
    rw [h,map_mul]
    exact (u.isUnit.map _).mul (IsLocalization.Away.algebraMap_isUnit s))

@[simp] theorem punctureMap_apply_base (a : A) :
    punctureMap (S:=S) (T:=T) f u h (algebraMap A S a) = algebraMap B T (f a) := by
  simp [punctureMap]

/-- The induced map of the scheme-theoretic Cartier quotients. -/
def divisorMap : DivisorRing t →ₐ[K] DivisorRing s :=
  Ideal.quotientMapₐ (I:=Ideal.span ({t} : Set A)) (Ideal.span ({s} : Set B)) f (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    change f t ∈ Ideal.span ({s} : Set B)
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s))))

@[simp] theorem divisorMap_apply_base (a : A) :
    divisorMap f u h (algebraMap A (DivisorRing t) a) = algebraMap B (DivisorRing s) (f a) := rfl

variable {f u h}
private theorem pull_generator_value {C E : Type u} [CommRing C] [CommRing E] [Algebra K C] [Algebra K E]
    (g : C →ₐ[K] E) {n : ℕ} (a : C) (v : Fin n → C) :
    pullForm g n (a • exteriorPower.ιMulti C n (fun i => D K C (v i))) =
      g a • exteriorPower.ιMulti E n (fun i => D K E (g (v i))) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K C E := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  change exteriorPullback K C E n (a • exteriorPower.ιMulti C n _) = _
  rw [map_smul,exteriorPullback_wedge,← IsScalarTower.algebraMap_smul E a]
  simpa only [map_D] using (rfl : g a • exteriorPower.ιMulti E n (fun i => D K E (g (v i))) = _)

private theorem pull_base {C E : Type u} [CommRing C] [CommRing E] [Algebra K C] [Algebra K E]
    [Algebra C E] [IsScalarTower K C E] (n : ℕ) (x : ⋀[C]^n Ω[C⁄K]) :
    pullForm (IsScalarTower.toAlgHom K C E) n x = exteriorPullback K C E n x := by
  have he : (pullForm (IsScalarTower.toAlgHom K C E) n).toAddMonoidHom =
      (exteriorPullback K C E n).toAddMonoidHom := by
    apply ext_on_exact_generators
    intro a v
    change pullForm _ n (a • exteriorPower.ιMulti C n _) = exteriorPullback K C E n (a • exteriorPower.ιMulti C n _)
    rw [pull_generator_value,map_smul,exteriorPullback_wedge,← IsScalarTower.algebraMap_smul E a]
    simp only [map_D,IsScalarTower.toAlgHom_apply]
  exact DFunLike.congr_fun he x

private theorem pull_comp {C E H : Type u} [CommRing C] [CommRing E] [CommRing H]
    [Algebra K C] [Algebra K E] [Algebra K H] (a : C →ₐ[K] E) (b : E →ₐ[K] H) (n : ℕ)
    (x : ⋀[C]^n Ω[C⁄K]) : pullForm b n (pullForm a n x) = pullForm (b.comp a) n x := by
  have z := (formFunctor K n).map_comp (CommAlgCat.ofHom a) (CommAlgCat.ofHom b)
  exact (congrArg (fun l : ModuleCat.of K (⋀[C]^n Ω[C⁄K]) ⟶ ModuleCat.of K (⋀[H]^n Ω[H⁄K]) => l x) z).symm

private theorem pull_base_square {C E C' E' : Type u} [CommRing C] [CommRing E] [CommRing C'] [CommRing E']
    [Algebra K C] [Algebra K E] [Algebra K C'] [Algebra K E'] [Algebra C E] [Algebra C' E']
    [IsScalarTower K C E] [IsScalarTower K C' E'] (a : C →ₐ[K] C') (b : E →ₐ[K] E')
    (sq : ∀ z, b (algebraMap C E z) = algebraMap C' E' (a z)) (n : ℕ) (x : ⋀[C]^n Ω[C⁄K]) :
    pullForm b n (exteriorPullback K C E n x) = exteriorPullback K C' E' n (pullForm a n x) := by
  rw [← pull_base,← pull_base,pull_comp,pull_comp]
  exact congrArg (fun z => pullForm z n x) (AlgHom.ext sq)

private theorem pull_wedge_dlog {C E : Type u} [CommRing C] [CommRing E] [Algebra K C] [Algebra K E]
    (b : C →ₐ[K] E) (v : Cˣ) (n : ℕ) (x : ⋀[C]^n Ω[C⁄K]) :
    pullForm b (n+1) (wedgeOne n (dlog v) x) =
      wedgeOne n (dlog (Units.map b.toMonoidHom v)) (pullForm b n x) := by
  let := b.toRingHom.toAlgebra
  have : IsScalarTower K C E := IsScalarTower.of_algebraMap_eq fun r => (b.commutes r).symm
  change exteriorPullback K C E (n+1) (wedgeOne n (dlog v) x) = _
  rw [wedgeOne_pullback,map_dlog]
  rfl

variable {d e : ℕ} (F : Frame K A t d) (G : Frame K B s e) (f u h)
local notation "vA" => (fun _ : Unit => equation (S:=S) t)
local notation "vB" => (fun _ : Unit => equation (S:=T) s)

/-- The restriction of a genuine logarithmic form is logarithmic and its
residue is the restriction of the original residue under the quotient map. -/
theorem intrinsicResidue_restriction (n : ℕ) (x : weightSpace (K:=K) (A:=A) vA (n+1) 1) :
    ∃ y : weightSpace (K:=K) (A:=B) vB (n+1) 1,
      y.val = pullForm (punctureMap (T:=T) f u h) (n+1) x.val ∧
      intrinsicResidue G n y = pullForm (divisorMap f u h) n (intrinsicResidue F n x) := by
  let g := punctureMap (S:=S) (T:=T) f u h
  let q := divisorMap f u h
  have pbase := pull_base_square f g (punctureMap_apply_base f u h)
  have qbase := pull_base_square f q (divisorMap_apply_base f u h)
  have hu : Units.map g.toMonoidHom (equation (S:=S) t) =
      Units.map (algebraMap B T).toMonoidHom u * equation (S:=T) s := by
    apply Units.ext
    change g (algebraMap A S t) = algebraMap B T (u:B) * algebraMap B T s
    rw [punctureMap_apply_base,h,map_mul]
  obtain ⟨η,hη⟩ := divisorPullback_surjective F n (intrinsicResidue F n x)
  let z := normalExtension (S:=S) (t:=t) n η
  have hres : intrinsicResidue F n z = intrinsicResidue F n x := (intrinsicResidue_normalExtension F n η).trans hη
  obtain ⟨w,hw⟩ := (intrinsicResidue_exact F n (x-z)).mp
    ((map_sub (intrinsicResidue F n) x z).trans (sub_eq_zero.mpr hres.symm))
  have hx : x.val = exteriorPullback K A S (n+1) w +
      wedgeOne n (dlog (equation t)) (exteriorPullback K A S n η) := by
    change x.val = exteriorPullback K A S (n+1) w + z.val
    rw [hw]
    exact (sub_add_cancel x.val z.val).symm
  let yw := intrinsicLogEquiv (S:=T) G (n+1) (incl G (n+1) (pullForm f (n+1) w))
  have hyw : yw.val = exteriorPullback K B T (n+1) (pullForm f (n+1) w) := onComplement_incl G _ _
  have hrw : intrinsicResidue G n yw = 0 := (intrinsicResidue_exact G n yw).mpr ⟨_,hyw.symm⟩
  obtain ⟨yz,hyz,hrz⟩ := intrinsicResidue_changedEquation (S:=T) G n u (pullForm f n η)
  refine ⟨yw+yz,?_,?_⟩
  · change yw.val+yz.val = pullForm g (n+1) x.val
    rw [hx,map_add,pbase,pull_wedge_dlog,hu,pbase,hyw,hyz]
  · rw [map_add,hrw,zero_add,hrz,← hη]
    exact (qbase n η).symm

end
end BinomialPowerSums.CartierFrameResidue
