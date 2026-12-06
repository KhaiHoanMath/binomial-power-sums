import BinomialPowerSums.RelativeWedgeBasis
import BinomialPowerSums.AffineCechSections

/-! # Čech exactness for forms vanishing on the cubical boundary

On a finite standard cover of the polar open, weighted coordinate wedges
give compatible bases on every intersection. Their generators remain regular,
so a relative cocycle can be divided by them coefficientwise. The ordinary
structure-sheaf Čech calculation then gives a primitive, whose coefficients
are multiplied by the same generators to obtain a relative primitive.
-/

namespace BinomialPowerSums.RelativeFormFaces

open AffineCech RelativeTopDeRham AlgebraicGeometry TopologicalSpace CategoryTheory Opposite

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {K ι : Type*} [Field K] {t c k n : ℕ}
variable (B : MvPolynomial (Index t c) K) (f : ι → OpenRing B)

/-- Sections of the relative wedge module on all intersections of tuple length n. -/
abbrev WedgeCochain (k n : ℕ) := (s : Fin n → ι) →
  relativeWedgeModule B ((Spec.structureSheaf (OpenRing B)).obj.obj (op (chart f s))) k

private theorem sectionD_mul_global {R : Type*} [CommRing R] (g : ι → R) (a : R)
    (u : SectionCochain g n) (s : Fin (n+1) → ι) :
    sectionD g (fun z => algebraMap R _ a * u z) s =
      algebraMap R _ a * sectionD g u s := by
  change (∑ i, _ * restrictSection g s i (_ * _)) = _ * ∑ i, _ * _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  have h : restrictSection g s i (algebraMap R _ a) = algebraMap R _ a := rfl
  rw [h]
  ring

/-- The augmented relative Čech row is exact on any finite standard affine cover,
for every exterior degree. All terms are regular sections on the actual opens
satisfying the simultaneous facet equations in their coordinate rings. -/
theorem relative_section_cocycle_is_boundary [Fintype ι]
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    (a : WedgeCochain B f k (n+1)) (ha : ∀ w, sectionD f (fun s => (a s).1 w) = 0) :
    ∃ b : WedgeCochain B f k n, ∀ w, sectionD f (fun s => (b s).1 w) = fun s => (a s).1 w := by
  let L {m : ℕ} (s : Fin m → ι) := (Spec.structureSheaf (OpenRing B)).obj.obj (op (chart f s))
  let e {m : ℕ} (s : Fin m → ι) := relativeWedgeEquiv B (Submonoid.powers (denominator f s)) (L s) k
  let u (w : Fin k ↪o Fin (t+c)) : SectionCochain f (n+1) := fun s => (e s).symm (a s) w
  have hu (w : Fin k ↪o Fin (t+c)) (s : Fin (n+1) → ι) :
      algebraMap (OpenRing B) (L s) (wedgeFactor B w) * u w s = (a s).1 w :=
    congrArg (fun v : relativeWedgeModule B (L s) k => v.1 w) ((e s).apply_symm_apply (a s))
  have hclosed (w : Fin k ↪o Fin (t+c)) : sectionD f (u w) = 0 := by
    funext s
    apply (localized_wedgeFactor_regular B (Submonoid.powers (denominator f s)) (L s) w).left
    change algebraMap (OpenRing B) (L s) (wedgeFactor B w) * sectionD f (u w) s = _ * 0
    rw [← sectionD_mul_global, mul_zero, show (fun z => algebraMap _ _ (wedgeFactor B w) * u w z) =
      (fun z => (a z).1 w) from funext (hu w), ha w]
    rfl
  obtain ⟨v,hv⟩ := framed_section_cocycle_is_boundary f cover u hclosed
  refine ⟨fun s => e s (fun w => v w s), fun w => funext fun s => ?_⟩
  change sectionD f (fun z => algebraMap _ _ (wedgeFactor B w) * v w z) s = _
  rw [sectionD_mul_global, hv w]
  exact hu w s

end

end BinomialPowerSums.RelativeFormFaces
