import BinomialPowerSums.ComparisonProjectiveReduction

/-!
# Finite generation from the rows of a cochain model

Filter classes by the first nonzero row of their representatives.
A cycle has a leading cohomology class in that row. If it vanishes,
one can subtract a boundary and pass to the next row. The proof works
over a Noetherian order and allows torsion in the row cohomology.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter AffineComparison.Logarithmic
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local notation "QK" => RatFunc ℚ

namespace RowImage

variable {R Z H V : Type} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H]
  [AddCommGroup V] [Module R V]

/-- The ambient space of cycles may be arbitrarily large. Only the
leading cohomology and the next image need finite generation. -/
theorem finite_step [Module.Finite R H] (π : Z →ₗ[R] V) (a : Z →ₗ[R] H)
    (P : Submodule R V) (hp : P.FG) (hs : ∀ z, a z = 0 → π z ∈ P) :
    (LinearMap.range π).FG := by
  let T := LinearMap.range (a.prod π)
  let L := T ⊓ LinearMap.ker (LinearMap.fst R H V)
  have h (w : L) : w.val.2 ∈ P := by
    obtain ⟨⟨x,y⟩,hw⟩ := w
    obtain ⟨z,hz⟩ := hw.1
    have he : (a z, π z) = (x,y) := hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hs z hw.2
  let f : L →ₗ[R] P :=
    ((LinearMap.snd R H V).comp L.subtype).codRestrict P h
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext ((show x.val.1 = 0 from x.prop.2).trans
      (show y.val.1 = 0 from y.prop.2).symm) (congrArg Subtype.val he)
  have : Module.Finite R P := Module.Finite.of_fg hp
  have : IsNoetherian R P := isNoetherian_of_isNoetherianRing_of_finite R P
  have : IsNoetherian R H := isNoetherian_of_isNoetherianRing_of_finite R H
  have hL : L.FG := Module.Finite.iff_fg.mp (Module.Finite.of_injective f hf)
  have hT : T.FG :=
    Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst R H V) (IsNoetherian.noetherian _) hL
  have he : T.map (LinearMap.snd R H V) = LinearMap.range π := by
    rw [show T = _ from rfl,← LinearMap.range_comp]
    rfl
  exact he ▸ hT.map (LinearMap.snd R H V)

/-- A finite filtration controlled by leading cohomology in each row. -/
def Rows (P : ℕ → Submodule R V) (n : ℕ) : Prop :=
  P n = ⊥ ∧ ∀ k < n, ∃ (Z H : Type) (_ : AddCommGroup Z) (_ : Module R Z)
    (_ : AddCommGroup H) (_ : Module R H) (_ : Module.Finite R H)
    (π : Z →ₗ[R] V) (a : Z →ₗ[R] H),
      LinearMap.range π = P k ∧ ∀ z, a z = 0 → π z ∈ P (k+1)

theorem Rows.finite {P : ℕ → Submodule R V} {n : ℕ} (h : Rows P n) :
    (P 0).FG := by
  have hi (k : ℕ) (hk : k ≤ n) : (P k).FG := by
    induction hk using Nat.decreasingInduction with
    | self => rw [h.1]; exact Submodule.fg_bot
    | of_succ k hk ih =>
      obtain ⟨Z,H,_,_,_,_,_,π,a,he,hs⟩ := h.2 k hk
      rw [← he]
      exact finite_step π a _ ih hs
  exact hi 0 (Nat.zero_le _)

end RowImage

namespace Cochains
attribute [local instance] Cochains.add

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type}
    {D : Connection QK V} {B : Module.Basis ι QK V} (M : Cochains D B)

theorem finiteImage_of_rows (s : Finset QK) (n : ℕ)
    (P : ℕ → Submodule (Algebra.adjoin ℤ (s : Set QK)) V)
    (hr : RowImage.Rows P n) (hp : ∀ x, M.d x = 0 → M.project x ∈ P 0) :
    M.FiniteImage := by
  let R := Algebra.adjoin ℤ (s : Set QK)
  have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨u,hu⟩ := hr.finite
  refine ⟨s,u,?_⟩
  intro x hx
  obtain ⟨a,_,ha⟩ := Submodule.mem_span_finset.mp (hu.symm ▸ hp x hx)
  exact ⟨fun v => (a v).val,fun v _ => (a v).prop,ha.symm⟩

end Cochains
end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
