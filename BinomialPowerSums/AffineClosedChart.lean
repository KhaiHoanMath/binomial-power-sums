import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Affine quotient charts of a closed intersection

The spectrum of the quotient of the ring of an affine open by the restricted
ideal is the pullback of the actual closed subscheme along that chart map.
The statement records both projections, including the quotient ring map. -/

namespace BinomialPowerSums.AffineClosedChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Scheme.IdealSheafData
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y : Scheme.{u}}

/-- The affine-open cover of a closed subscheme is cartesian over every
chosen affine chart of the ambient scheme. -/
theorem affineSquare (I : Y.IdealSheafData) (V : Y.affineOpens) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal V))))
      (I.subschemeCover.f V) V.2.fromSpec I.subschemeι := by
  have : IsOpenImmersion V.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec V.2
  apply IsOpenImmersion.isPullback
  · simpa only [glueDataObjι, Category.assoc, IsAffineOpen.isoSpec_inv_ι] using I.subschemeCover_map_subschemeι V
  · rw [V.2.opensRange_fromSpec,I.opensRange_subschemeCover_map]

private theorem comapSquare (I : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (I.comap g).subschemeι ((I.comapIso g).hom ≫ pullback.snd g I.subschemeι) g I.subschemeι := by
  apply isPullback_of_isClosedImmersion
  · rw [← comapIso_hom_fst (I:=I) (f:=g),Category.assoc,Category.assoc,pullback.condition]
  · simp only [ker_subschemeι]

/-- A quotient spectrum over the affine coordinate chart, together
with its map to the original closed subscheme and the cartesian square. -/
structure QuotientChart (I : X.IdealSheafData) (g : Y ⟶ X) (V : Y.affineOpens) (L : Ideal Γ(Y,V.1)) where
  toStratum : Spec (.of (Γ(Y,V.1) ⧸ L)) ⟶ I.subscheme
  cartesian : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L)))
    toStratum (V.2.fromSpec ≫ g) I.subschemeι

/-- For an open chart map, the affine face is itself an open subscheme of
the given global intersection. -/
instance QuotientChart.isOpenImmersion_toStratum {I : X.IdealSheafData} {g : Y ⟶ X}
    [IsOpenImmersion g] {V : Y.affineOpens} {L : Ideal Γ(Y,V.1)} (C : QuotientChart I g V L) :
    IsOpenImmersion C.toStratum := by
  have : IsOpenImmersion V.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec V.2
  rw [← C.cartesian.isoPullback_hom_snd]
  infer_instance

/-- The ideal equality for the quotient ring suffices for the scheme-theoretic
pullback statement, even when the closed intersection is empty. -/
def quotientChart (I : X.IdealSheafData) (g : Y ⟶ X) (V : Y.affineOpens) (L : Ideal Γ(Y,V.1))
    (hL : (I.comap g).ideal V = L) : QuotientChart I g V L := by
  subst L
  exact ⟨_,(affineSquare (I.comap g) V).paste_vert (comapSquare I g)⟩

end
end BinomialPowerSums.AffineClosedChart
