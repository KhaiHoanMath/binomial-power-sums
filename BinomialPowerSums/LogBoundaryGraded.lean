import BinomialPowerSums.LogBoundaryDifferential

/-! # The differential on the associated graded for pole weight

The exterior differential on the complement respects W_w. Its restriction
to W_{w+1} therefore descends modulo W_w. We construct the differential
on these quotients and prove that its square vanishes in every degree.
-/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra

section Quotients
variable {F V U W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- Quotient of one filtered term by its intersection with the preceding term. -/
def gradedQuotient (P Q : Submodule F V) := P ⧸ Q.comap P.subtype

instance (P Q : Submodule F V) : AddCommGroup (gradedQuotient P Q) :=
  inferInstanceAs (AddCommGroup (P ⧸ Q.comap P.subtype))

instance (P Q : Submodule F V) : Module F (gradedQuotient P Q) :=
  inferInstanceAs (Module F (P ⧸ Q.comap P.subtype))

private def induced {P Q : Submodule F V} {P' Q' : Submodule F U}
    (f : V →ₗ[F] U) (hp : ∀ x ∈ P, f x ∈ P') (hq : ∀ x ∈ Q, f x ∈ Q') :
    gradedQuotient P Q →ₗ[F] gradedQuotient P' Q' :=
  (Q.comap P.subtype).mapQ (Q'.comap P'.subtype) ((f.comp P.subtype).codRestrict P' (fun x => hp _ x.property))
    (fun x hx => hq x.val hx)

private theorem induced_comp_zero {P Q : Submodule F V} {P' Q' : Submodule F U} {P'' Q'' : Submodule F W}
    (f : V →ₗ[F] U) (hp : ∀ x ∈ P, f x ∈ P') (hq : ∀ x ∈ Q, f x ∈ Q') (g : U →ₗ[F] W)
    (hp' : ∀ x ∈ P', g x ∈ P'') (hq' : ∀ x ∈ Q', g x ∈ Q'') (h : ∀ x, g (f x) = 0) (x : gradedQuotient P Q) :
    induced g hp' hq' (induced f hp hq x) = 0 := by
  obtain ⟨x⟩ := x
  change (Q''.comap P''.subtype).mkQ _ = 0
  rw [← (Q''.comap P''.subtype).mkQ.map_zero]
  exact congrArg (Q''.comap P''.subtype).mkQ (Subtype.ext (h x.val))

/-- An explicit residue functional with the right kernel induces a quotient isomorphism. -/
def gradedQuotientEquiv {P Q : Submodule F V} (f : P →ₗ[F] U) (hk : f.ker = Q.comap P.subtype)
    (hs : Function.Surjective f) : gradedQuotient P Q ≃ₗ[F] U :=
  (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)
end Quotients

variable {K A S I : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
variable {d : ℕ}

/-- The positive-weight associated graded term W_{w+1}/W_w. -/
abbrev weightGraded (u : I → Sˣ) (n w : ℕ) := gradedQuotient
  (weightSpace (K:=K) (A:=A) u n (w+1)) (weightSpace (K:=K) (A:=A) u n w)

/-- The differential induced on the positive pole-weight quotients. -/
def weightGradedD (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : I → Sˣ) (n w : ℕ) :
    weightGraded (K:=K) (A:=A) u n w →ₗ[K] weightGraded (K:=K) (A:=A) u (n+1) w :=
  induced (frameExteriorD b n) (fun _ => exteriorD_weight b hb u n (w+1)) (fun _ => exteriorD_weight b hb u n w)

/-- Two successive induced exterior differentials have zero composite. -/
theorem weightGradedD_squared (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : I → Sˣ) (n w : ℕ) (x : weightGraded (K:=K) (A:=A) u n w) :
    weightGradedD b hb u (n+1) w (weightGradedD b hb u n w x) = 0 :=
  induced_comp_zero _ _ _ _ _ _ (torusExteriorD_squared b hb 0 n) x

end
end BinomialPowerSums.LogBoundary
