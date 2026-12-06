import BinomialPowerSums.AffineCechAcyclicity
import Mathlib.AlgebraicGeometry.StructureSheaf

/-! # The Čech row of the affine structure sheaf

On each ordered intersection of distinguished opens we identify algebraic
fractions with actual sections of the structure sheaf. This identification
intertwines restrictions and hence the Čech differentials. In a fixed frame
the same argument applies coefficientwise to all exterior degrees.
-/

namespace BinomialPowerSums.AffineCech

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι R : Type*} [CommRing R] (f : ι → R) {n : ℕ}

/-- The open intersection attached to an ordered tuple. -/
abbrev chart (s : Fin n → ι) : Opens (PrimeSpectrum.Top R) :=
  PrimeSpectrum.basicOpen (denominator f s)

/-- Sections on each open intersection in the actual affine structure sheaf. -/
abbrev SectionCochain (n : ℕ) := (s : Fin n → ι) → (Spec.structureSheaf R).obj.obj (op (chart f s))

theorem chart_le_delete (s : Fin (n+1) → ι) (i : Fin (n+1)) :
    chart f s ≤ chart f (i.removeNth s) := by
  unfold chart
  rw [← factor f s i, PrimeSpectrum.basicOpen_mul]
  exact inf_le_right

/-- The structure sheaf restriction for deleting an index. -/
def restrictSection (s : Fin (n+1) → ι) (i : Fin (n+1)) :=
  ((Spec.structureSheaf R).obj.map (homOfLE (chart_le_delete f s i)).op).hom

/-- The signed sum of sheaf restrictions. -/
def sectionD (c : SectionCochain f n) : SectionCochain f (n+1) := fun s =>
  ∑ i, (-1) ^ i.val * restrictSection f s i (c (i.removeNth s))

/-- Fractions and regular sections on a distinguished intersection. -/
def chartEquiv (s : Fin n → ι) :
    Localization.Away (denominator f s) ≃ₐ[R] (Spec.structureSheaf R).obj.obj (op (chart f s)) :=
  IsLocalization.algEquiv (Submonoid.powers (denominator f s)) _ _

theorem chartEquiv_restrict (s : Fin (n+1) → ι) (i : Fin (n+1))
    (v : Localization.Away (denominator f (i.removeNth s))) :
    chartEquiv f s (dropMap f s i v) = restrictSection f s i (chartEquiv f (i.removeNth s) v) := by
  apply DFunLike.congr_fun (f := (chartEquiv f s).toRingHom.comp (dropMap f s i))
    (g := (restrictSection f s i).comp (chartEquiv f (i.removeNth s)).toRingHom) _ v
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator f (i.removeNth s)))
  ext a
  change chartEquiv f s (dropMap f s i (algebraMap R _ a)) =
    restrictSection f s i (chartEquiv f (i.removeNth s) (algebraMap R _ a))
  rw [dropMap_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

/-- The affine localization identifications form an isomorphism of Čech rows. -/
def sectionsEquiv (n : ℕ) : Cochain f n ≃ SectionCochain f n :=
  Equiv.piCongrRight fun s => (chartEquiv f s).toEquiv

theorem sectionsEquiv_d (c : Cochain f n) :
    sectionsEquiv f (n+1) (differential f c) = sectionD f (sectionsEquiv f n c) := by
  funext s
  change chartEquiv f s (∑ i, _ * _) = ∑ i, _ * _
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, chartEquiv_restrict]
  rfl

/-- Exactness of the augmented structure-sheaf Čech row on a finite standard cover. -/
theorem section_cocycle_is_boundary [Fintype ι] (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    (c : SectionCochain f (n+1)) (hc : sectionD f c = 0) :
    ∃ b : SectionCochain f n, sectionD f b = c := by
  obtain ⟨a, rfl⟩ := (sectionsEquiv f (n+1)).surjective c
  have hz : differential f a = 0 := by
    apply (sectionsEquiv f (n+2)).injective
    rw [sectionsEquiv_d, hc]
    funext s
    exact (map_zero (chartEquiv f s)).symm
  obtain ⟨b, hb⟩ := cocycle_is_boundary f (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp cover) a hz
  exact ⟨sectionsEquiv f n b, by rw [← sectionsEquiv_d, hb]⟩

/-- For a sheaf presented in a fixed frame, every Čech cocycle has a primitive,
coefficient by coefficient. In exterior degree k the index type is the set of
increasing k-tuples of frame directions. -/
theorem framed_section_cocycle_is_boundary [Fintype ι]
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    {J : Type*} (c : J → SectionCochain f (n+1)) (hc : ∀ j, sectionD f (c j) = 0) :
    ∃ b : J → SectionCochain f n, ∀ j, sectionD f (b j) = c j := by
  choose b hb using fun j => section_cocycle_is_boundary f cover (c j) (hc j)
  exact ⟨b, hb⟩

/-- On a cover, a global section is determined by its restrictions.
Tuple length zero is the augmentation column. -/
theorem augmentation_injective (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤) :
    Function.Injective (sectionD f (n := 0)) := by
  intro a b hab
  funext s
  apply Subtype.ext
  funext p
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show p.1 ∈ ⨆ i, PrimeSpectrum.basicOpen (f i) by
    rw [cover]; trivial)
  let t : Fin 1 → ι := fun _ => i
  have hp : p.1 ∈ chart f t := by simpa [chart, denominator, t] using hi
  have he := congrFun hab t
  have single (x : SectionCochain f 0) : sectionD f x t =
      restrictSection f t 0 (x ((0 : Fin 1).removeNth t)) := by
    unfold sectionD
    change (∑ l : Fin 1, (-1 : (Spec.structureSheaf R).obj.obj (op (chart f t))) ^ l.val *
      restrictSection f t l (x (l.removeNth t))) = _
    rw [Fin.sum_univ_one]
    simp
  rw [single, single] at he
  have hs : (0 : Fin 1).removeNth t = s := Subsingleton.elim _ _
  obtain rfl := hs
  exact congrArg (fun z => z.1 ⟨p.1, hp⟩) he

end
end BinomialPowerSums.AffineCech
