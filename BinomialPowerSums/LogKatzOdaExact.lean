import BinomialPowerSums.DivisorialKatzOda
import BinomialPowerSums.LogParameterLift

/-! # Strict exactness of the Katz–Oda sequence on a crossing

Projection is onto on each weight, and a form of weight at most w in
its kernel is dz wedged with a relative form of weight at most w.
The proof uses the local lift only to test membership in the lattice.
The maps themselves are canonical, so this calculation works on any
adapted basis.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open KaehlerDifferential LogBoundary ParameterCotangent
open scoped ExteriorAlgebra
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
variable {A S I : Type} [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S] [Algebra ℚ A] [Algebra ℚ S] [IsScalarTower ℚ K S]
  {d : ℕ} (f : A →ₐ[K] S) (x : Fin d → A)
  (he : @Algebra.FormallyEtale _ _ _ _ (MvPolynomial.aeval (R:=K) x).toRingHom.toAlgebra)
  (ν : I → Fin d) (ht : ∀ i, Prime (x (ν i)) ∨ IsUnit (x (ν i)))
  (hr : ∀ i, IsLeftRegular (x (ν i))) (b : Module.Basis (Fin d) A Ω[A⁄K])
  (ids : List I) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
  [Algebra A S] [IsScalarTower K A S] [IsLocalization.Away (ids.map (x ∘ ν)).prod S]
  (hf : ∀ a, algebraMap A S a = f a)


include he ht hr b hn hf all in
theorem ringWeight_exact (n w : ℕ) :
    Function.Injective (canonicalWedgeDz (A:=S) n) ∧
    ∀ y ∈ ringWeight (f.restrictScalars ℚ) (n+1) w, projection (n+1) y = 0 →
      ∃ z ∈ ringWeight f n w, canonicalWedgeDz n z = y := by
  let t := x ∘ ν
  let : IsScalarTower ℚ A S := IsScalarTower.of_algebraMap_eq fun a =>
    ((f.restrictScalars ℚ).commutes a).symm.trans (hf _).symm
  obtain ⟨P,hP,hT⟩ := tangent_parameter_lift (S:=S) x he ν ids all
  let b' := b.ofIsLocalizedModule S (Submonoid.powers (ids.map t).prod) (KaehlerDifferential.map K K A S)
  have H := cotangent_short_exact P hP b' n
  rw [← canonicalWedgeDz_eq_lift] at H
  refine ⟨H.1, ?_⟩
  intro y hy hzero
  obtain ⟨z,rfl⟩ := (H.2.1 y).mp hzero
  refine ⟨z,?_,rfl⟩
  have hw := ringWeight_eq_componentWeight (f.restrictScalars ℚ) t ht hr ids hn all hf
  rw [hw] at hy
  have hc := contraction_weight (parameterQ S P) _ hT n w hy
  have hu : contraction (parameterQ S P) n (canonicalWedgeDz n z) ∈
      ringWeight (f.restrictScalars ℚ) n w := by
    rw [hw]
    exact hc
  have hp := projection_ringWeight f n w hu
  rwa [projection_contraction_wedgeDz P hP] at hp


section Scheme

private instance (priority := 50) lowerAlg (A : CommAlgCat.{0} K) : Algebra ℚ A :=
  ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra

private instance (priority := 50) lowerTower (A : CommAlgCat.{0} K) : IsScalarTower ℚ K A :=
  by
    constructor
    intro q r a
    rw [RatFunc.smul_eq_C_mul]
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
    rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

variable {X : Scheme.{0}} {p : X ⟶ Spec (.of K)} {U V : Opens X} (C : Adapted p U V)
include C in
/-- In each positive degree and each weight, the actual kernel on an
adapted open is the image of the canonical insertion of dz. -/
theorem Adapted.ringWeight_exact (n w : ℕ) :
    let ρ := toPuncturedRing p U (op V)
    Function.Injective (canonicalWedgeDz
      (A:=(SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))) n) ∧
    ∀ y ∈ ringWeight (ρ.restrictScalars ℚ) (n+1) w, projection (n+1) y = 0 →
      ∃ z ∈ ringWeight ρ n w, canonicalWedgeDz n z = y := by
  classical
  let ids := (Finset.univ : Finset C.I).toList
  have hn : ids.Nodup := Finset.nodup_toList _
  have all (i : C.I) : i ∈ ids := by simp [ids]
  let ρ := toPuncturedRing p U (op V)
  let := ρ.toRingHom.toAlgebra
  have : IsScalarTower K ((SchemeForms.regularAlgebras p).obj (op V))
      ((SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))) :=
    IsScalarTower.of_algebraMap_eq fun k => (ρ.commutes k).symm
  have := chartLocalization p U V (C.coords ∘ C.normal) C.affine C.cut ids hn all
  obtain ⟨b,_⟩ := C.exactCoframe
  exact DivisorialLog.ringWeight_exact ρ C.coords C.etale.1 C.normal C.prime C.regular
    b ids hn all (fun _ => rfl) n w

end Scheme
end
end BinomialPowerSums.DivisorialLog
