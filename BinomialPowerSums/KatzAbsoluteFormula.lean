import BinomialPowerSums.KatzAbsoluteForms

/-!
# The Čech coefficient maps on affine sections

All formulas use the actual maps of the extended complexes. In particular
the signed kernel drops out of the projection onto the relative forms and
the inclusion is exterior multiplication by the parameter differential.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent RelativePeriodAlgebra AffineComparison KaehlerDifferential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

section Units
variable {T : TopCat.{0}}
private abbrev J (T : TopCat.{0}) := Opens.grothendieckTopology T
private abbrev sh (T : TopCat.{0}) := presheafToSheaf (J T) (ModuleCat.{0} ℚ)

variable {P Q : T.Presheaf (ModuleCat.{0} ℚ)}
  {F G : T.Sheaf (ModuleCat.{0} ℚ)} (e : F ≅ (sh T).obj P) (f : G ≅ (sh T).obj Q)

private abbrev unit : P ⟶ F.obj := toSheafify (J T) P ≫ e.inv.hom

private theorem unit_res {U W : Opens T} (i : W ≤ U) (x : P.obj (op U)) :
    F.obj.map (homOfLE i).op ((unit e).app (op U) x) =
      (unit e).app (op W) (P.map (homOfLE i).op x) :=
  (ConcreteCategory.congr_hom ((unit e).naturality (homOfLE i).op) x).symm

private theorem unit_eq (m : P ⟶ Q) (g : F ⟶ G)
    (hg : g = e.hom ≫ (sh T).map m ≫ f.inv) {U : Opens T} (x : P.obj (op U)) :
    g.hom.app (op U) ((unit e).app (op U) x) = (unit f).app (op U) (m.app (op U) x) := by
  have h : unit e ≫ g.hom = m ≫ unit f := by
    change toSheafify (J T) P ≫ (e.inv ≫ g).hom = _
    rw [hg, Iso.inv_hom_id_assoc]
    change toSheafify (J T) P ≫ ((sh T).map m).hom ≫ f.inv.hom =
      m ≫ toSheafify (J T) Q ≫ f.inv.hom
    rw [← Category.assoc m, toSheafify_naturality]
    rw [Category.assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) x

end Units

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)

private abbrev emb := ComplexShape.embeddingUpNat
private abbrev V := SchemeForms.regularAlgebras p
private abbrev r (q : ℕ) :
    (sequence p).X₃.X (q : ℤ) ≅ (sh (TopCat.of X)).obj (relP p q) :=
  (KO p).X₃.extendXIso emb (i := q) rfl
private abbrev a (q : ℕ) :
    (sequence p).X₂.X (q : ℤ) ≅ (sh (TopCat.of X)).obj (absP p q) :=
  (KO p).X₂.extendXIso emb (i := q) rfl
private abbrev k (q : ℕ) :
    (sequence p).X₁.X ((q : ℤ)+1) ≅ (sh (TopCat.of X)).obj (relP p q) :=
  (KO p).X₁.extendXIso emb (i := q+1) rfl

theorem rel_res (i : W ≤ U) (q : ℕ) (x : Rel (alg p U) q) :
    ((sequence p).X₃.X (q : ℤ)).obj.map (homOfLE i).op ((relIso p hU q).hom x) =
      (relIso p hW q).hom (pullForm (algRes p i) q x) :=
  unit_res (r p q) i x

theorem abs_res (i : W ≤ U) (q : ℕ) (x : Abs (alg p U) q) :
    ((sequence p).X₂.X (q : ℤ)).obj.map (homOfLE i).op ((absIso p hU q).hom x) =
      (absIso p hW q).hom (pullForm ((algRes p i).restrictScalars ℚ) q x) :=
  unit_res (a p q) i x

theorem ker_res (i : W ≤ U) (q : ℕ) (x : Rel (alg p U) q) :
    ((sequence p).X₁.X ((q : ℤ)+1)).obj.map (homOfLE i).op ((kerIso p hU q).hom x) =
      (kerIso p hW q).hom (pullForm (algRes p i) q x) :=
  unit_res (k p q) i x

private abbrev rd (q : ℕ) : relP p q ⟶ relP p (q+1) :=
  Functor.whiskerRight (presheafDifferential (V p) q)
    (ModuleCat.restrictScalars (algebraMap ℚ K))

private theorem rd_eq (q : ℕ) :
    (KO p).X₃.d q (q+1) = (sh (TopCat.of X)).map (rd p q) := by
  apply CochainComplex.of_d

theorem rel_d (q : ℕ) (x : Rel (alg p U) q) :
    ((sequence p).X₃.d q (q+1)).hom.app (op U) ((relIso p hU q).hom x) =
      (relIso p hU (q+1)).hom (deRhamDifferential (A := K) q x) := by
  refine unit_eq (r p q) (r p (q+1)) (rd p q) ((sequence p).X₃.d q ((q+1 : ℕ) : ℤ)) ?_ x
  change ((KO p).X₃.extend emb).d (emb.f q) (emb.f (q+1)) = _
  rw [HomologicalComplex.extend_d_eq _ _ (i := q) (j := q+1) rfl rfl, rd_eq]

theorem abs_d (q : ℕ) (x : Abs (alg p U) q) :
    ((sequence p).X₂.d q (q+1)).hom.app (op U) ((absIso p hU q).hom x) =
      (absIso p hU (q+1)).hom (deRhamDifferential (A := ℚ) q x) := by
  let m := presheafDifferential (V p ⋙ lowerAlgebras ℚ K) q
  refine unit_eq (a p q) (a p (q+1)) m ((sequence p).X₂.d q ((q+1 : ℕ) : ℤ)) ?_ x
  let B := fromAlgebraPresheaf (V p ⋙ lowerAlgebras ℚ K)
  change (B.extend emb).d (emb.f q) (emb.f (q+1)) = _
  rw [HomologicalComplex.extend_d_eq _ _ (i := q) (j := q+1) rfl rfl, fromAlgebraPresheaf_d]
  rfl

theorem ker_d (q : ℕ) (x : Rel (alg p U) q) :
    ((sequence p).X₁.d (q+1) (q+1+1)).hom.app (op U) ((kerIso p hU q).hom x) =
      (kerIso p hU (q+1)).hom (-deRhamDifferential (A := K) q x) := by
  refine unit_eq (k p q) (k p (q+1)) (-rd p q) ((sequence p).X₁.d (q+1) (((q+1 : ℕ) : ℤ)+1)) ?_ x
  let B := degreeDelay (KO p).X₃
  change (B.extend emb).d (emb.f (q+1)) (emb.f (q+2)) = _
  rw [HomologicalComplex.extend_d_eq _ _ (i := q+1) (j := q+2) rfl rfl, degreeDelay_succ_d,
    rd_eq, Functor.map_neg]
  rfl

theorem rel_scalar (c : K) (q : ℕ) (x : Rel (alg p U) q) :
    ((scalar p c).f q).hom.app (op U) ((relIso p hU q).hom x) =
      (relIso p hU q).hom (c • x) :=
  unit_eq (r p q) (r p q) (scalarRelativeP (V p) c q) ((scalar p c).f q)
    (HomologicalComplex.extendMap_f _ _ (i := q) rfl) x

theorem project (q : ℕ) (x : Abs (alg p U) q) :
    ((sequence p).g.f q).hom.app (op U) ((absIso p hU q).hom x) =
      (relIso p hU q).hom (baseProjection ℚ K (alg p U) q x) :=
  unit_eq (a p q) (r p q) (Functor.whiskerLeft (V p) (baseProjectionNat q)) ((sequence p).g.f q)
    (HomologicalComplex.extendMap_f (KO p).g emb (i := q) rfl) x

theorem insert (q : ℕ) (x : Rel (alg p U) q) :
    ((sequence p).f.f (q+1)).hom.app (op U) ((kerIso p hU q).hom x) =
      (absIso p hU (q+1)).hom (canonicalWedgeDz (A := alg p U) q x) :=
  unit_eq (k p q) (a p (q+1)) (Functor.whiskerLeft (V p) (wedgeDzNat q))
    ((sequence p).f.f ((q+1 : ℕ) : ℤ)) (HomologicalComplex.extendMap_f (KO p).f emb (i := q+1) rfl) x

theorem delay_hom (q : ℕ) (x : Rel (alg p U) q) :
    ((delay p).hom.f q).hom.app (op U) ((kerIso p hU q).hom x) =
      (relIso p hU q).hom x := by
  refine unit_eq (k p q) (r p q) (𝟙 _) ((delay p).hom.f q) ?_ x
  rw [(sh (TopCat.of X)).map_id, Category.id_comp]
  rfl

end
end BinomialPowerSums.KatzAbsolute
