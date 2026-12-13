import BinomialPowerSums.IteratedDegreeDelayInsertion

/-! # A comparison to one delayed target

Residue on a single intersection is the projection of a full residue
isomorphism. The compatibility in the surviving degrees suffices to
compare the two short complexes. -/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory Limits DerivedBoundary HomologicalComplex
open scoped ZeroObject
variable {C : Type*} [Category* C] [Abelian C] {G B F A : CochainComplex C ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A comparison to the signed delay of a short complex, allowing
projection onto a single factor. -/
def delayedSequenceHom {w : ℕ}
    {i : degreeDelay F ⟶ A} {j : A ⟶ F} (hij : i ≫ j = 0)
    (f : degreeDelay G ⟶ B) (g : B ⟶ G) (hfg : iteratedDelayInsert f w ≫ iteratedDelayMap g w = 0)
    (hz : IsZero ((degreeDelay F).X (w+0)))
    (e : F ⟶ iteratedDelay G w) (a : A ⟶ iteratedDelay B w)
    (hi : ∀ q, i.f (w+q+1) ≫ a.f (w+q+1) ≫ (iteratedDelayXIso B w (q+1)).hom =
      (-1:ℤ)^w • (e.f (w+q) ≫ (iteratedDelayXIso G w q).hom ≫ f.f (q+1)))
    (hj : ∀ q, j.f (w+q) ≫ e.f (w+q) ≫ (iteratedDelayXIso G w q).hom =
      a.f (w+q) ≫ (iteratedDelayXIso B w q).hom ≫ g.f q) :
    ShortComplex.mk i j hij ⟶ ShortComplex.mk (iteratedDelayInsert f w) (iteratedDelayMap g w) hfg where
  τ₁ := delayMap e
  τ₂ := a
  τ₃ := e
  comm₁₂ := by
    change delayMap e ≫ iteratedDelayInsert f w = i ≫ a
    symm
    apply iteratedDelay_ext
    intro q
    cases q with
    | zero => exact hz.eq_of_src _ _
    | succ q =>
      rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,Category.assoc,Category.assoc]
      erw [iteratedDelayInsert_f f w q, Preadditive.comp_zsmul]
      exact hi q
  comm₂₃ := by
    change a ≫ iteratedDelayMap g w = j ≫ e
    symm
    apply iteratedDelay_ext
    intro q
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f,Category.assoc,Category.assoc,
      iteratedDelayMap_f,hj]


end
end BinomialPowerSums.UniversalExterior
