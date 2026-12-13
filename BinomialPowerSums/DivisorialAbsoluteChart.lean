import BinomialPowerSums.DivisorialAbsoluteStructure
import BinomialPowerSums.DivisorialParameterCoordinates
import BinomialPowerSums.DivisorialComponentTransition
import BinomialPowerSums.DivisorialFaceOrientation

/-! # The absolute chart of a relative normal crossing

Including the parameter as the first coordinate gives charts of the
absolute structure map. The normal directions shift by one, and their
equations, labels and punctured units agree with the relative ones.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite UniversalExterior
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} {p : X ⟶ Spec (.of K)} {U V : Opens X}
set_option backward.isDefEq.respectTransparency false

namespace Adapted
variable (C : Adapted p U V)

/-- The absolute affine coordinates include the parameter as direction zero. -/
def absolute : Adapted (absoluteStructure p ℚ) U V where
  affine := C.affine
  dim := C.dim + 1
  I := C.I
  finite := C.finite
  coords := absoluteCoords (A := (SchemeForms.regularAlgebras p).obj (op V)) C.coords
  normal := C.normal.trans (Fin.succEmb C.dim)
  etale := by
    let : Algebra ℚ ((SchemeForms.regularAlgebras p).obj (op V)) :=
      ((SchemeForms.regularAlgebras (absoluteStructure p ℚ)).obj (op V)).algebra
    exact absoluteCoords_spec (A := (SchemeForms.regularAlgebras p).obj (op V)) C.coords C.etale
  prime := C.prime
  regular := C.regular
  cut := C.cut

@[simp] theorem absolute_normal (i : C.I) :
    C.absolute.normal i = (C.normal i).succ := rfl

@[simp] theorem absolute_equation (i : C.I) : C.absolute.equation i = C.equation i := rfl

@[simp] theorem absolute_boundaryUnit (i : C.I) :
    C.absolute.boundaryUnit i = C.boundaryUnit i := by
  apply Units.ext
  exact (C.absolute.boundaryUnit_eq i).symm.trans (C.boundaryUnit_eq i)

end Adapted

/-- Passing to an order-preserving relabeling preserves the enumeration. -/
theorem Labels.enumerate_trans {J L M : Type*} [LinearOrder L] [LinearOrder M] {w : ℕ}
    (e : J ↪ L) (f : L ↪o M) (T : Labels J w) :
    enumerate (e.trans f.toEmbedding) T = enumerate e T := by
  have hm : StrictMono (fun i => (e.trans f.toEmbedding) (enumerate e T i).1) := by
    change StrictMono (fun i => f (e (enumerate e T i).1))
    simp only [enumerate_apply]
    exact f.strictMono.comp (Finset.orderEmbOfFin _ _).strictMono
  have he := Finset.orderEmbOfFin_unique ((Finset.card_map (e.trans f.toEmbedding)).trans T.2)
    (fun i => Finset.mem_map.mpr ⟨_, (enumerate e T i).2, rfl⟩) hm
  apply Equiv.ext
  intro i
  exact Subtype.ext ((e.trans f.toEmbedding).injective
    ((enumerate_apply _ _ _).trans (congrFun he i).symm))

namespace ComponentChart
variable {ι : Type} {D : ι → X.IdealSheafData} (C : ComponentChart p U V D)

/-- The global components of an absolute chart keep their original labels. -/
def absolute : ComponentChart (absoluteStructure p ℚ) U V D where
  toAdapted := C.toAdapted.absolute
  component := C.component
  equations := C.equations
  absent := C.absent

@[simp] theorem absolute_equationAt (j : ι) :
    C.absolute.equationAt j = C.equationAt j := rfl

@[simp] theorem absolute_unitAt (j : ι) :
    C.absolute.unitAt j = C.unitAt j := by
  apply Units.ext
  exact (C.absolute.equationAt_unit j).symm.trans (C.equationAt_unit j)

@[simp] theorem absolute_chartOrder {w : ℕ} (T : Labels C.I w) :
    C.absolute.chartOrder T = C.chartOrder T :=
  Labels.enumerate_trans C.normal (Fin.succOrderEmb C.dim) T

/-- Inserting the parameter coordinate does not alter the residue sign. -/
@[simp] theorem absolute_orientation [LinearOrder ι] {w : ℕ} (T : Labels C.I w) :
    C.absolute.orientation T = C.orientation T :=
  congrArg (fun e : Fin w ≃ ↥T.1 => Equiv.Perm.sign ((C.globalOrder T).trans e.symm))
    (C.absolute_chartOrder T)

end ComponentChart

/-- A covering by adapted opens works for the absolute structure map. -/
theorem absolute_adapted_cover (p : X ⟶ Spec (.of K)) (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V)) (x : X) :
    ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V) := by
  obtain ⟨V, hx, ⟨C⟩⟩ := h x
  exact ⟨V, hx, ⟨C.absolute⟩⟩

/-- A covering by relative component charts also gives absolute charts. -/
theorem absolute_component_cover (p : X ⟶ Spec (.of K)) (U : Opens X)
    {ι : Type} (D : ι → X.IdealSheafData)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (ComponentChart p U V D)) (x : X) :
    ∃ V : Opens X, x ∈ V ∧ Nonempty (ComponentChart (absoluteStructure p ℚ) U V D) := by
  obtain ⟨V, hx, ⟨C⟩⟩ := h x
  exact ⟨V, hx, ⟨C.absolute⟩⟩

end
end BinomialPowerSums.DivisorialLog
