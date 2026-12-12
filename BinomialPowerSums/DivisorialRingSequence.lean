import BinomialPowerSums.DivisorialRingComplex
import BinomialPowerSums.DivisorialKatzOda
import BinomialPowerSums.KatzOdaSheaves

/-! # The Katz–Oda sequence of each logarithmic lattice

For sections over the complement, left wedge with dz and projection are
natural transformations of the weighted presheaves. Passing to sheaves
gives a short complex with the signed delay of the relative term on the
left. This construction is independent of coordinate systems.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent
open scoped ExteriorAlgebra ZeroObject
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

private instance (priority := 50) lowerAlg (A : CommAlgCat.{0} K) : Algebra ℚ A :=
  ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra

private instance (priority := 50) lowerTower (A : CommAlgCat.{0} K) : IsScalarTower ℚ K A :=
  by
    constructor
    intro q r a
    rw [RatFunc.smul_eq_C_mul]
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
    rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

variable {X : TopCat.{0}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X)
    (b : Option ℕ)

abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
abbrev shQ := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
abbrev lower := R ⋙ lowerAlgebras ℚ K
abbrev relP (n : ℕ) := presheaf R U b n ⋙ res
abbrev relD (n : ℕ) := Functor.whiskerRight (differential R U b n) res
abbrev absP (n : ℕ) := presheaf (lower R) U b n

/-- Absolute forms are taken over ℚ with the same weight bound. -/
abbrev absolute := sheafComplex (lower R) U b

/-- Restrict scalars to ℚ before sheafifying relative forms. -/
def relative := CochainComplex.of (fun n => shQ.obj (relP R U b n))
    (fun n => shQ.map (relD R U b n)) (by
  intro n
  rw [← Functor.map_comp]
  have hd : relD R U b n ≫ relD R U b (n+1) = 0 := by
    apply NatTrans.ext
    funext V
    change res.map _ ≫ res.map _ = 0
    rw [← Functor.map_comp]
    have h := NatTrans.congr_app (differential_squared R U b n) V
    rw [show (differential R U b n).app V ≫ (differential R U b (n+1)).app V = 0 from h,
      Functor.map_zero]
  rw [hd, Functor.map_zero])

theorem relative_d (n : ℕ) : (relative R U b).d n (n+1) = shQ.map (relD R U b n) := by
  apply CochainComplex.of_d

/-- Wedge with dz maps the relative lattice into the absolute one. -/
def dzP (n : ℕ) : relP R U b n ⟶ absP R U b (n+1) where
  app V := ModuleCat.ofHom (X := (relP R U b n).obj V) (Y := (absP R U b (n+1)).obj V)
    { toFun := fun x => ⟨(wedgeDzNat n).app (R.obj ((meetFunctor U).obj V)) x.1, ringWeight_mono _ _ (next_bound b n)
        (canonicalWedgeDz_ringWeight (rho R U V) n (bound b n) x.2)⟩
      map_add' := fun x y => Subtype.ext (map_add ((wedgeDzNat n).app (R.obj ((meetFunctor U).obj V))).hom x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul
        ((wedgeDzNat n).app (R.obj ((meetFunctor U).obj V))).hom c x.val) }
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.congr_fun ((wedgeDzNat n).naturality (R.map ((meetFunctor U).map i))) x.1

/-- Projection on weighted sections at a single open. -/
def projApp (n : ℕ) (V : (Opens X)ᵒᵖ) :
    (absP R U b n).obj V ⟶ (relP R U b n).obj V :=
  let F := ((baseProjectionNat (k:=ℚ) n).app (R.obj ((meetFunctor U).obj V))).hom
  ModuleCat.ofHom (X := (absP R U b n).obj V) (Y := (relP R U b n).obj V)
    { toFun := fun x => ⟨F x.1, projection_ringWeight (rho R U V) n (bound b n) x.2⟩
      map_add' := fun x y => Subtype.ext (map_add F x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul F c x.val) }

theorem rel_ext (n : ℕ) (V : (Opens X)ᵒᵖ) {x y : (relP R U b n).obj V}
    (h : x.val = y.val) : x = y := Subtype.ext h

private theorem projApp_natural (n : ℕ) {V W : (Opens X)ᵒᵖ} (i : V ⟶ W)
    (x : (absP R U b n).obj V) :
    projApp R U b n W ((absP R U b n).map i x) =
      (relP R U b n).map i (projApp R U b n V x) := by
  apply rel_ext R U b n W
  let P := baseProjectionNat (k:=ℚ) («K»:=K) n
  let a := R.map ((meetFunctor U).map i)
  exact CategoryTheory.congr_fun (P.naturality a) x.val

/-- Projection to relative forms on the same lattice. -/
def projP (n : ℕ) : absP R U b n ⟶ relP R U b n where
  app := projApp R U b n
  naturality _ _ i := ModuleCat.hom_ext <| LinearMap.ext (projApp_natural R U b n i)

theorem projP_d (n : ℕ) :
    projP R U b n ≫ relD R U b n =
      differential (lower R) U b n ≫ projP R U b (n+1) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply rel_ext R U b (n+1) V
  exact LinearMap.congr_fun
    (baseProjection_d (k:=ℚ) («K»:=K) (A:=R.obj ((meetFunctor U).obj V)) n).symm x.1

theorem dzP_d (n : ℕ) :
    dzP R U b n ≫ differential (lower R) U b (n+1) =
      -(relD R U b n ≫ dzP R U b (n+1)) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (canonicalWedgeDz_d (A:=R.obj ((meetFunctor U).obj V)) n) x.1

theorem dzP_projP (n : ℕ) : dzP R U b n ≫ projP R U b (n+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply rel_ext R U b (n+1) V
  exact LinearMap.congr_fun (projection_canonicalWedgeDz (A:=R.obj ((meetFunctor U).obj V)) n) x.1

/-- The quotient map of complexes. -/
def proj : absolute R U b ⟶ relative R U b :=
  CochainComplex.ofHom (fun n => shQ.map (projP R U b n)) fun n => by
    rw [relative_d, sheafComplex_d, ← Functor.map_comp, ← Functor.map_comp, projP_d]

private def dzMap : ∀ n : ℕ, (degreeDelay (relative R U b)).X n ⟶ (absolute R U b).X n
  | 0 => 0
  | n+1 => shQ.map (dzP R U b n)

/-- The inclusion from the signed delay of the relative complex. -/
def dz : degreeDelay (relative R U b) ⟶ absolute R U b :=
  CochainComplex.ofHom (dzMap R U b) fun n => by
    cases n with
    | zero =>
      erw [degreeDelay_zero_d (relative R U b)]
      exact zero_comp.trans zero_comp.symm
    | succ n =>
      erw [degreeDelay_succ_d (relative R U b) n, sheafComplex_d]
      change shQ.map (dzP R U b n) ≫ shQ.map (differential (lower R) U b (n+1)) =
        (-(relative R U b).d n (n+1)) ≫ shQ.map (dzP R U b (n+1))
      rw [relative_d, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp,
        dzP_d, Functor.map_neg]

/-- The logarithmic Katz–Oda sequence, before imposing a chart hypothesis. -/
def sequence : ShortComplex (CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) X) ℕ) :=
  ShortComplex.mk (dz R U b) (proj R U b) (by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => exact zero_comp
    | succ n =>
      change shQ.map (dzP R U b n) ≫ shQ.map (projP R U b (n+1)) = 0
      rw [← Functor.map_comp, dzP_projP, Functor.map_zero])

theorem projP_surjective (n : ℕ) (V : (Opens X)ᵒᵖ) :
    Function.Surjective ((projP R U b n).app V) := by
  intro x
  obtain ⟨y,hy,he⟩ := projection_ringWeight_surjective (rho R U V) n (bound b n) x.2
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem proj_iso_zero : IsIso ((proj R U b).f 0) := by
  have : IsIso (projP R U b 0) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨?_, projP_surjective R U b 0 V⟩
    intro x y h
    apply Subtype.ext
    exact (baseProjection_zero_bijective (k:=ℚ) («K»:=K)
      (A:=R.obj ((meetFunctor U).obj V))).injective
      (congrArg (fun z : term R U b 0 V => z.val) h)
  change IsIso (shQ.map (projP R U b 0))
  infer_instance

end
end BinomialPowerSums.DivisorialLog.RingComplex
