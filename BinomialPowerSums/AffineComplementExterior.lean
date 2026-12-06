import BinomialPowerSums.AffineExteriorSheaf
import BinomialPowerSums.DivisorialLogSheaf

/-! # Punctured affine sections in the intrinsic logarithmic filtration

On two intersecting distinguished opens the actual sheafification map is invertible.
Under its inverse, the generators used by the global logarithmic complex are exactly
the intrinsic weighted Kähler forms for the restriction of functions.
-/
namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open UniversalExterior
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

private abbrev p := Spec.map (CommRingCat.ofHom (algebraMap K A))
private abbrev D (a : A) : Opens (Spec (CommRingCat.of A)) := PrimeSpectrum.basicOpen a
private abbrev V := SchemeForms.regularAlgebras (p (K := K) (A := A))
private abbrev meet (a t : A) := (D t).isOpenEmbedding.functor.obj ((Opens.map (D t).inclusion').obj (D a))

private theorem isIso_regular_basic (a : A) (n : ℕ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (formPresheaf (V (K := K) (A := A)) n)).app (op (D a))) := by
  let P := formPresheaf (V (K := K) (A := A)) n
  let Q := formPresheaf (affineAlgebras K A) n
  let J := Opens.grothendieckTopology (PrimeSpectrum.Top A)
  let e : P ≅ Q := Functor.isoWhiskerRight (affineAlgebrasIso K A) (formFunctor K n)
  haveI := isIso_toSheafify_exterior_basic (K := K) a n
  let s := ((sheafToPresheaf _ _).mapIso ((presheafToSheaf J _).mapIso e)).app (op (D a))
  have h := NatTrans.congr_app (toSheafify_naturality J e.hom) (op (D a))
  apply (isIso_comp_right_iff ((toSheafify J P).app (op (D a))) s.hom).mp
  change IsIso ((toSheafify J P).app _ ≫ ((presheafToSheaf J _).map e.hom).hom.app _)
  change e.hom.app (op (D a)) ≫ (toSheafify J Q).app (op (D a)) =
    (toSheafify J P).app (op (D a)) ≫ ((presheafToSheaf J _).map e.hom).hom.app (op (D a)) at h
  rw [← h]
  exact inferInstanceAs (IsIso ((e.app (op (D a))).hom ≫ (toSheafify J Q).app (op (D a))))

private theorem isIso_regular_meet (a t : A) (n : ℕ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (formPresheaf (V (K := K) (A := A)) n)).app (op (meet a t))) := by
  have h : meet a t = D (a*t) := (Opens.functor_map_eq_inf _ _).trans (PrimeSpectrum.basicOpen_mul _ _).symm
  rw [h]
  exact isIso_regular_basic (a*t) n

/-- The direct image on the principal complement evaluated on D(a) is the ordinary
exterior cotangent power of the function ring of D(a) ∩ D(t). -/
def complementBasicIso (a t : A) (n : ℕ) :
    (onComplement (p (K := K) (A := A)) (D t) n).obj (op (D a)) ≅
      (formPresheaf (V (K := K) (A := A)) n).obj (op (meet a t)) := by
  haveI := isIso_regular_meet (K := K) a t n
  exact (asIso ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (formPresheaf (V (K := K) (A := A)) n)).app (op (meet a t)))).symm

/-- The precise weighted submodule of the punctured section ring whose sheaf images
are the generators in the global construction. -/
def basicWeight (a t : A) (n w : ℕ) :=
  ringWeight (((V (K := K) (A := A)).map
    (homOfLE (show meet a t ≤ D a by rw [meet, Opens.functor_map_eq_inf]; exact inf_le_left)).op).hom) n w

theorem mem_generators_basic_iff (a t : A) (w n : ℕ)
    (x : (onComplement (p (K := K) (A := A)) (D t) n).obj (op (D a))) :
    x ∈ generators (p (K := K) (A := A)) (D t) w n (op (D a)) ↔
      (complementBasicIso (K := K) a t n).hom x ∈ basicWeight (K := K) a t n w := by
  let e := complementBasicIso (K := K) a t n
  change (∃ y, y ∈ basicWeight (K := K) a t n w ∧ e.inv y = x) ↔ e.hom x ∈ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [ModuleCat.hom_inv_apply] using hy
  · intro hx
    exact ⟨e.hom x,hx,ModuleCat.inv_hom_apply e x⟩

end
end BinomialPowerSums.DivisorialLog
