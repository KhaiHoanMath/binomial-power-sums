import BinomialPowerSums.CartierLogLocalization
import BinomialPowerSums.LogBoundaryFrameLattice

/-! # The actual logarithmic coframe of a simple normal crossing

Let a closed ambient Kähler coframe contain drᵢ for distinct boundary
coordinates. On the joint principal open, localize that same coframe
and replace drᵢ by dlog rᵢ. Its dual normal fields are precisely rᵢ times
the ambient normal derivatives on chart functions. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A) (u : J → Sˣ)
variable (hr : ∀ i, algebraMap A S (r i) = (u i:S)) (hdt : ∀ i, b (normal i) = D K A (r i))

private def extend {X : Type*} (v : J → X) (e : X) (i : Fin d) : X :=
  if h : ∃ j, normal j=i then v h.choose else e

private theorem extend_at {X : Type*} (v : J → X) (e : X) (j : J) :
    extend normal v e (normal j) = v j := by
  unfold extend
  split_ifs with h
  · rw [normal.injective h.choose_spec]
  · exact (h ⟨j,rfl⟩).elim

private theorem extend_off {X : Type*} (v : J → X) (e : X) (i : Fin d) (h : ¬∃ j, normal j=i) :
    extend normal v e i = e := by simp [extend,h]

/-- Localize the ambient coframe and replace each specified dr by dr/r. -/
def logBasis : Module.Basis (Fin d) S Ω[S⁄K] :=
  (b.ofIsLocalizedModule S (Submonoid.powers p) (KaehlerDifferential.map K K A S)).unitsSMul
    (extend normal (fun j => (u j)⁻¹) 1)

include hr hdt in
theorem logBasis_normal (i : J) : logBasis p normal b u (normal i) = dlog (K:=K) (u i) := by
  simp [logBasis,Module.Basis.unitsSMul_apply,extend_at,hdt,KaehlerDifferential.map_D,hr,dlog,Units.smul_def]

theorem logBasis_other (i : Fin d) (h : ¬∃ j, normal j=i) :
    logBasis p normal b u i = KaehlerDifferential.map K K A S (b i) := by
  simp [logBasis,Module.Basis.unitsSMul_apply,extend_off _ _ _ _ h]

include hr in
private theorem derivative_regular (i : Fin d) (a : A) :
    frameDerivative (logBasis p normal b u) i (algebraMap A S a) =
      algebraMap A S (extend normal r 1 i * frameDerivative b i a) := by
  change (logBasis p normal b u).repr (D K S (algebraMap A S a)) i = _
  rw [← KaehlerDifferential.map_D K K A S,logBasis,Module.Basis.repr_unitsSMul,Module.Basis.ofIsLocalizedModule_repr_apply]
  by_cases h : ∃ j, normal j=i
  · obtain ⟨j,rfl⟩ := h
    simp [extend_at,Units.smul_def,smul_eq_mul,frameDerivative,Module.Basis.coord_apply,map_mul,hr]
  · simp [extend_off normal _ _ _ h,frameDerivative,Module.Basis.coord_apply]

include hr in
/-- The dual field to dlog rᵢ is rᵢ times the localized ambient normal field. -/
theorem normal_field (i : J) (a : A) :
    frameDerivative (logBasis p normal b u) (normal i) (algebraMap A S a) =
      (u i:S) * algebraMap A S (frameDerivative b (normal i) a) := by
  rw [derivative_regular p normal b r u hr,extend_at,map_mul,hr]

include hdt in
private theorem derivative_factor {i j : Fin d} (hne : i≠j) :
    frameDerivative b i (extend normal r 1 j) = 0 := by
  by_cases h : ∃ a, normal a=j
  · obtain ⟨a,rfl⟩ := h
    rw [extend_at]
    change b.coord i (D K A (r a)) = 0
    rw [← hdt a]
    simp [Module.Basis.coord_apply,hne.symm]
  · rw [extend_off _ _ _ _ h]
    exact (frameDerivative b i).map_one_eq_zero

include hr hdt in
/-- Closed ambient dual fields give commuting dual fields to the actual
logarithmic basis, also on nonproduct intersections. -/
theorem logBasis_closed (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (i j : Fin d) : Function.Commute (frameDerivative (logBasis p normal b u) i)
      (frameDerivative (logBasis p normal b u) j) := by
  let : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers p)
  let δ := frameDerivative (logBasis p normal b u)
  by_cases e : i=j
  · subst j
    exact fun _ => rfl
  have h (a : A) : δ i (δ j (algebraMap A S a)) = δ j (δ i (algebraMap A S a)) := by
    change frameDerivative _ i (frameDerivative _ j _) = frameDerivative _ j (frameDerivative _ i _)
    simp only [derivative_regular p normal b r u hr,Derivation.leibniz,derivative_factor normal b r hdt e,
      derivative_factor normal b r hdt (Ne.symm e),smul_eq_mul,mul_zero,add_zero,hc i j a]
    congr 1
    ring
  have he : ⁅δ i,δ j⁆ = 0 := by
    apply RelativePeriodAlgebra.etale_derivation_ext (A:=A) S
    intro a
    simp only [Derivation.commutator_apply,h a,sub_self,Derivation.zero_apply]
  exact fun a => sub_eq_zero.mp (Derivation.congr_fun he a)

include hr hdt in
/-- In every degree, the full intrinsic logarithmic lattice consists
of the forms whose coefficients in the localized ambient log basis
belong to the chart ring. -/
theorem weight_iff_regular (n : ℕ) (x : ⋀[S]^n Ω[S⁄K]) :
    x ∈ weight (A:=A) u n d ↔ ∀ s, ∃ a:A, algebraMap A S a = formCoordinates (logBasis p normal b u) n x s := by
  apply fullWeight_iff_coefficients
  · exact fun i a => ⟨_,(derivative_regular p normal b r u hr i a).symm⟩
  · intro i j
    rw [← logBasis_normal p normal b r u hr hdt j,Module.Basis.coord_apply,Module.Basis.repr_self]
    by_cases h : normal j=i
    · subst i
      exact ⟨1,by simp⟩
    · exact ⟨0,by simp [h]⟩
  · intro i
    by_cases h : ∃ j, normal j=i
    · obtain ⟨j,rfl⟩ := h
      rw [logBasis_normal p normal b r u hr hdt]
      exact (le_sup_right : _ ≤ logOne (K:=K) (A:=A) u) (Submodule.subset_span ⟨j,rfl⟩)
    · rw [logBasis_other p normal b u i h]
      exact (le_sup_left : regularOne (K:=K) (A:=A) (S:=S) ≤ logOne (A:=A) u)
        (CartierLogLocalization.map_form_regular _)

/-- The chart factor is the boundary equation in a normal direction
and 1 in every other direction. -/
def chartFactor (normal : J ↪ Fin d) (r : J → A) : Fin d → A := extend normal r 1

theorem chartFactor_normal (i : J) : chartFactor normal r (normal i)=r i :=
  extend_at normal r 1 i

theorem chartFactor_other (i : Fin d) (hi : ¬∃ j, normal j=i) : chartFactor normal r i=1 :=
  extend_off normal r 1 i hi

include hr in
theorem frameDerivative_chart (i : Fin d) (a : A) :
    frameDerivative (logBasis p normal b u) i (algebraMap A S a) =
      algebraMap A S (chartFactor normal r i * frameDerivative b i a) :=
  derivative_regular p normal b r u hr i a

end
end BinomialPowerSums.CartierCrossing
