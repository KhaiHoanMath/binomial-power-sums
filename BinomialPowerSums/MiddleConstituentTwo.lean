import BinomialPowerSums.MiddleConstituentEtale

/-! # Projective degree zero for the common exponent-two seed

Every finite extension of ℚ(z), with the lifted parameter derivative,
is realized by degree-zero relative de Rham cohomology of its spectrum.
The model is smooth projective. The least operator of the central binomial
series therefore occurs in the least possible degree with the Katz–Oda
connection, including the two exponent-two families.
-/

namespace BinomialPowerSums.PeriodSubquotient
open AlgebraicGeometry CategoryTheory ParameterCotangent RelativePeriodAlgebra
open RelativeTopDeRham ProjectivePolynomialChart EtaleFieldGaussManin
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem ProjectiveDegree.subquotient {q : ℕ} {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {D : Connection K M} {E : Connection K N}
    (h : ProjectiveDegree q D) (hE : E.IsSubquotientOf D) : ProjectiveDegree q E := by
  obtain ⟨X, p, hs, n, ι, hι, hp, hD⟩ := h
  exact ⟨X, p, hs, n, ι, hι, hp, hE.trans hD⟩

theorem ProjectiveDegree.zero_minimal {M : Type} [AddCommGroup M] [Module K M]
    {D : Connection K M} (h : ProjectiveDegree 0 D) : IsLeast {j | SmoothDegree j D} 0 :=
  ⟨h.smooth, fun _ _ => Nat.zero_le _⟩

section Field

variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]

abbrev fieldStructureMap := Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The spectrum of a finite extension of the parameter field is smooth
and embeds in projective space over the parameter field. -/
theorem finite_field_projective :
    Smooth (fieldStructureMap L) ∧ ∃ (n : ℕ) (ι : Spec (.of L) ⟶ ambient (Fin n) K), IsClosedImmersion ι ∧
      ι ≫ structureMap (Option (Fin n)) K = fieldStructureMap L := by
  have : Algebra.Etale K L :=
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have hfin : (algebraMap K L).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have het : (algebraMap K L).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have : IsFinite (fieldStructureMap L) := (IsFinite.SpecMap_iff _).mpr hfin
  have : Etale (fieldStructureMap L) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  refine ⟨inferInstance, ?_⟩
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial''
    (R := K) (S := L)).mp inferInstance
  let e := Spec.map (CommRingCat.ofHom f.toRingHom)
  have he : IsClosedImmersion e := IsClosedImmersion.spec_of_surjective _ hf
  let ι := e ≫ affineInclusion (Fin n) K
  have hι : ι ≫ structureMap (Option (Fin n)) K = fieldStructureMap L := by
    rw [show ι = e ≫ affineInclusion (Fin n) K from rfl, Category.assoc, affineInclusion_over]
    unfold e
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext f.commutes
  have hproper : IsProper (ι ≫ structureMap (Option (Fin n)) K) := by rw [hι]; infer_instance
  have hp : IsProper ι := IsProper.of_comp ι (structureMap (Option (Fin n)) K)
  have himm : IsImmersion ι := by unfold ι; infer_instance
  exact ⟨n, ι, IsClosedImmersion.of_isPreimmersion _ ι.isClosedMap.isClosed_range, hι⟩

/-- The actual degree-zero Katz–Oda connection on the spectrum. -/
abbrev fieldH0 :=
  @gaussManinConnection _ (fieldStructureMap L) (finite_field_projective L).1 0

theorem fieldH0_projective : ProjectiveDegree 0 (fieldH0 L) := by
  obtain ⟨n, ι, hι, hπ⟩ := (finite_field_projective L).2
  exact ⟨_, fieldStructureMap L, (finite_field_projective L).1, n, ι, hι, hπ,
    Connection.IsSubquotientOf.refl _⟩

set_option maxRecDepth 4096 in
/-- The connection on a finite extension given by a derivation is
a horizontal image of its degree-zero Gauss–Manin connection. -/
theorem finite_field_subquotient (D : Connection K L) (P : Derivation ℤ L L)
    (hp : ∀ a, D.deriv a = P a) : D.IsSubquotientOf (fieldH0 L) := by
  have : Smooth (fieldStructureMap L) := (finite_field_projective L).1
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  have hP (r : K) : P (algebraMap K L r) = algebraMap K L (rationalParameter.deriv r) := by
    have h := D.leibniz r 1
    rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_one, hp, hp, Derivation.map_one_eq_zero,
      smul_zero, add_zero] at h
    exact h
  refine Connection.IsSubquotientOf.of_surjective
    (fieldEquiv L).toLinearMap ?_ (fieldEquiv L).surjective
  intro x
  change fieldEquiv L ((gaussManinConnection (fieldStructureMap L) 0).deriv x) =
    D.deriv (fieldEquiv L x)
  rw [hp]
  exact fieldEquiv_deriv L P hP x

theorem finite_field_degree (D : Connection K L) (P : Derivation ℤ L L)
    (hp : ∀ a, D.deriv a = P a) : ProjectiveDegree 0 D :=
  (fieldH0_projective L).subquotient (finite_field_subquotient L D P hp)

end Field
end
end BinomialPowerSums.PeriodSubquotient

namespace BinomialPowerSums.CentralBinomialGeometry
open ParameterCotangent RelativePeriodAlgebra PeriodSubquotient DifferentialBound
open AlgebraicGeometry CategoryTheory DivisorialLog UniversalExterior EtaleFieldGaussManin
noncomputable section
attribute [local instance 2500] algBaseCover algBaseExpansion algRatCover modRatCover
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The lifted connection on the central branch field occurs on the
actual degree-zero cohomology of its own projective spectrum. -/
theorem cover_subquotient : coverConnection.IsSubquotientOf (fieldH0 cover) :=
  finite_field_subquotient cover coverConnection (coverDerivative.restrictScalars ℤ) (fun _ => rfl)

theorem cover_degree : ProjectiveDegree 0 coverConnection :=
  (fieldH0_projective cover).subquotient cover_subquotient

/-- The affine kernel model maps horizontally into the field connection. -/
theorem kernel_subquotient : deRhamH0Connection.IsSubquotientOf coverConnection :=
  ⟨affineDeRhamH0 Base cover, fun _ _ => cover_relative_differential _,
    LinearMap.id, fun _ => rfl, Function.surjective_id⟩

theorem kernel_degree : ProjectiveDegree 0 deRhamH0Connection :=
  cover_degree.subquotient kernel_subquotient

/-- The branch connection also occurs on the spectrum of every finite
extension of its function field. Extend the derivation through the étale
tower, then take the invariant subspace of functions from the lower field. -/
theorem cover_subquotient_extension (L : Type) [Field L] [Algebra Base L] [Algebra cover L]
    [IsScalarTower Base cover L] [FiniteDimensional cover L] [FiniteDimensional Base L] :
    coverConnection.IsSubquotientOf (fieldH0 L) := by
  have : Algebra.FormallyEtale cover L := Algebra.FormallyEtale.of_isSeparable _ _
  let P := liftEtale L (coverDerivative.restrictScalars ℤ)
  have hP (r : Base) : P (algebraMap Base L r) = algebraMap Base L (rationalParameter.deriv r) := by
    unfold P
    rw [IsScalarTower.algebraMap_apply Base cover L, IsScalarTower.algebraMap_apply Base cover L,
      liftEtale_algebraMap]
    change algebraMap cover L (coverDerivative (algebraMap Base cover r)) =
      algebraMap cover L (algebraMap Base cover (baseDerivative r))
    rw [coverDerivative, liftEtale_algebraMap]
  let E : Connection Base L := {
    deriv := P.toLinearMap.toAddMonoidHom
    leibniz := by
      intro r x
      change P (r • x) = rationalParameter.deriv r • x + r • P x
      rw [Algebra.smul_def, Derivation.leibniz, hP, Algebra.smul_def, Algebra.smul_def]
      simp [Algebra.smul_def, mul_comm, add_comm] }
  have hE := finite_field_subquotient L E P (fun _ => rfl)
  let φ := IsScalarTower.toAlgHom Base cover L
  have hh : coverConnection.Horizontal E φ.toLinearMap :=
    fun x => (liftEtale_algebraMap L (coverDerivative.restrictScalars ℤ) x).symm
  apply Connection.IsSubquotientOf.trans _ hE
  exact Connection.IsSubquotientOf.of_factor φ.toLinearMap LinearMap.id hh (fun _ => rfl)
    (by rw [LinearMap.ker_eq_bot.mpr φ.injective]; exact bot_le) Function.surjective_id

/-- Projective realization in minimal cohomological degree for the least
scalar module of every rational recurrence representative on the cover. -/
theorem Realized.projective_minimal {u : ℕ → ℚ} (hu : Realized u) {μ : ℕ}
    (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    let D := scalarOperatorConnection (differentialCoefficients M)
    ProjectiveDegree 0 D ∧ IsLeast {j | SmoothDegree j D} 0 := by
  have h := kernel_degree.subquotient (hu.minimal_module hμ hM hl)
  exact ⟨h,h.zero_minimal⟩

/-- At exponent two the same simple scalar module of order one works
for both signs. Its projective degree is zero, the least smooth degree. -/
theorem two_projective_minimal :
    ∃ M : Fin (1+1) → Base, M (Fin.last 1) = 1 ∧
      (∀ f ∈ ({PowerSeries.mk (fun i => (ordinary 2 i : ℚ)),
          PowerSeries.mk (fun i => (alternating 2 i : ℚ))} : Set (PowerSeries ℚ)),
        IsLeast {n | HasRationalOrderAtMost n f} 1 ∧ RationalOperatorAnnihilates M f) ∧
      let D := scalarOperatorConnection (differentialCoefficients M)
      D.Simple ∧ ProjectiveDegree 0 D ∧ IsLeast {j | SmoothDegree j D} 0 := by
  obtain ⟨M,hl,hM,hs,h⟩ := two_minimal_operator_realization
  have hproj := kernel_degree.subquotient h
  exact ⟨M, hl, hM, hs, hproj, hproj.zero_minimal⟩

end
end BinomialPowerSums.CentralBinomialGeometry
