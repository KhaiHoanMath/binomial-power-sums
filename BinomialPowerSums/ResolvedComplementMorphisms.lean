import BinomialPowerSums.CompactificationBoundary

/-! # The open stratum inside its modified compactification

The isomorphism with the complement commutes with the original immersion.
When the stratum is affine and the compactification is separated over an
affine base, its inclusion in the modified scheme is an affine morphism.
In particular every affine open of the compactification has affine intersection
with the stratum.
-/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {U X Y : Scheme} (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ X)
variable [IsIso (p ∣_ j.opensRange)]

private lemma transport_ι {V W : Y.Opens} (h : V = W) :
    (eqToIso (congrArg (fun T : Y.Opens ↦ (T : Scheme)) h)).hom ≫ W.ι = V.ι := by
  subst W
  simp

/-- The complement isomorphism lies over the original compactification. -/
@[reassoc]
theorem complementIso_over :
    (complementIso j p).hom ≫ j = Scheme.Opens.ι (X := Y) (((boundaryIdeal j).comap p).radical.support.compl) ≫ p := by
  simp only [complementIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Scheme.Hom.isoOpensRange_inv_comp, asIso_hom, morphismRestrict_ι]
  rw [← Category.assoc, transport_ι (transformed_complement j p)]

/-- The open immersion of the original scheme into the modification. -/
def liftedOpen : U ⟶ Y :=
  (complementIso j p).inv ≫ Scheme.Opens.ι (X := Y) (((boundaryIdeal j).comap p).radical.support.compl)

instance : IsOpenImmersion (liftedOpen j p) := by
  unfold liftedOpen
  infer_instance

@[reassoc (attr := simp)]
theorem liftedOpen_over : liftedOpen j p ≫ p = j := by
  rw [liftedOpen, Category.assoc, ← complementIso_over, Iso.inv_hom_id_assoc]

/-- For an affine stratum on a separated compactification over an affine base,
the inverse image of every affine open is affine. -/
theorem liftedOpen_affine [IsAffine U] {S : Scheme} [IsAffine S]
    (g : Y ⟶ S) [IsSeparated g] : IsAffineHom (liftedOpen j p) :=
  IsAffineHom.of_comp _ g

theorem liftedOpen_affine_preimage [IsAffine U] {S : Scheme} [IsAffine S]
    (g : Y ⟶ S) [IsSeparated g] {V : Y.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (liftedOpen j p ⁻¹ᵁ V) := by
  have := liftedOpen_affine j p g
  exact hV.preimage _

end
end BinomialPowerSums.BoundaryResolution
