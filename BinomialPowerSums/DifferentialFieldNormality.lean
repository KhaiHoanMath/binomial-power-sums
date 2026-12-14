import BinomialPowerSums.DifferentialMatrixField

/-!
# Normality and pointed embeddings of fundamental solution fields

Two differential embeddings of a generated fundamental field into a
field with the same constants have identical ranges. Their difference
is therefore an actual differential automorphism. A comparison of
solution rings also supplies a differential embedding into any ambient
field carrying a full fundamental system.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {C K S T n : Type*} [Field C] [Field K] [Field S] [Field T]
  [Algebra C K] [Algebra K S] [Algebra K T]
  [Algebra C S] [Algebra C T] [IsScalarTower C K S] [IsScalarTower C K T]
  [Fintype n] [DecidableEq n]

theorem fieldRange_of_fundamental (Y : (Matrix n n S)ˣ)
    (hgen : fundamentalField (K := K) Y = ⊤) (f : S →ₐ[K] T) :
    f.fieldRange = fundamentalField (K := K) (mapUnit f.toRingHom Y) := by
  rw [AlgHom.fieldRange_eq_map,← hgen,fundamentalField,IntermediateField.adjoin_map,
    ← Set.range_comp]
  congr 2
  funext i
  exact (coordinates_mapUnit f.toRingHom Y i).symm

theorem fundamentalField_mul_constant (Y M : (Matrix n n S)ˣ)
    (hM : ∀ i, ∃ a : K, coordinates M i = algebraMap K S a) :
    fundamentalField (K := K) (Y*M) = fundamentalField (K := K) Y := by
  have hle (N P : (Matrix n n S)ˣ)
      (hP : ∀ i, ∃ a : K, coordinates P i = algebraMap K S a) :
      fundamentalField (K := K) (N*P) ≤ fundamentalField (K := K) N := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply coordinates_mul_mem (fundamentalField (K := K) N).toSubalgebra N P
      (coordinate_mem_fundamentalField N) _ i
    intro j
    obtain ⟨a,ha⟩ := hP j
    rw [ha]
    exact (fundamentalField (K := K) N).algebraMap_mem a
  have hMi : ∀ i, ∃ a : K, coordinates M⁻¹ i = algebraMap K S a := by
    intro i
    rcases i with ⟨i,j⟩ | ⟨i,j⟩
    · exact hM (.inr (i,j))
    · simpa only [coordinates,inv_inv] using hM (.inl (i,j))
  refine le_antisymm (hle Y M hM) ?_
  simpa only [mul_inv_cancel_right] using hle (Y*M) M⁻¹ hMi

variable [Differential K] [Differential S] [Differential T]
  [DifferentialAlgebra K S] [DifferentialAlgebra K T]

omit [Differential K] [DifferentialAlgebra K S] [DifferentialAlgebra K T]
  [Algebra C S] [IsScalarTower C K S] in
/-- Any two differential embeddings of a fundamental field have the same range. -/
theorem differential_embeddings_range_eq
    (hc : ∀ a : T, a′ = 0 → ∃ c : C, a = algebraMap C T c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) = A.map (algebraMap K S)*Y)
    (hgen : fundamentalField (K := K) Y = ⊤)
    (f g : S →ₐ[K] T) (hf : ∀ a, f a′ = (f a)′) (hg : ∀ a, g a′ = (g a)′) :
    f.fieldRange = g.fieldRange := by
  let U := mapUnit f.toRingHom Y
  let V := mapUnit g.toRingHom Y
  let M := U⁻¹*V
  have hmapped (k : S →ₐ[K] T) (hk : ∀ a, k a′ = (k a)′) :
      derivative (mapUnit k.toRingHom Y : Matrix n n T) =
        A.map (algebraMap K T)*mapUnit k.toRingHom Y := by
    rw [mapUnit_val,derivative_map k.toRingHom (fun a => (hk a).symm),hY]
    change k.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact k.commutes (A i j)
  have hM : derivative (M : Matrix n n T) = 0 :=
    transition_horizontal U V _ (hmapped f hf) (hmapped g hg)
  have hcM : ∀ i, ∃ a : K, coordinates M i = algebraMap K T a := by
    intro i
    obtain ⟨c,hc⟩ := hc (coordinates M i) (coordinates_horizontal M hM i)
    exact ⟨algebraMap C K c,hc.trans (IsScalarTower.algebraMap_apply C K T c)⟩
  have he : V = U*M := by dsimp [M]; group
  rw [fieldRange_of_fundamental Y hgen f,fieldRange_of_fundamental Y hgen g]
  change fundamentalField (K := K) U = fundamentalField (K := K) V
  rw [he,fundamentalField_mul_constant U M hcM]

omit [Differential K] [DifferentialAlgebra K S] [DifferentialAlgebra K T]
  [Algebra C S] [IsScalarTower C K S] in
/-- Comparing two differential embeddings gives a genuine differential
automorphism of the generated source field. -/
theorem exists_automorphism_of_differential_embeddings
    (hc : ∀ a : T, a′ = 0 → ∃ c : C, a = algebraMap C T c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) = A.map (algebraMap K S)*Y)
    (hgen : fundamentalField (K := K) Y = ⊤)
    (f g : S →ₐ[K] T) (hf : ∀ a, f a′ = (f a)′) (hg : ∀ a, g a′ = (g a)′) :
    ∃ σ : S ≃ₐ[K] S, (∀ a, σ a′ = (σ a)′) ∧ ∀ a, f (σ a) = g a := by
  have hr := differential_embeddings_range_eq hc A Y hY hgen g f hg hf
  let e := (IntermediateField.equivOfEq hr).trans f.equivFieldRange.symm
  let σ := g.equivFieldRange.trans e
  have hσ (a : S) : f (σ a) = g a := by
    have h := congrArg (fun x : f.fieldRange => (x : T))
      (f.equivFieldRange.apply_symm_apply (IntermediateField.equivOfEq hr (g.equivFieldRange a)))
    exact h
  refine ⟨σ,?_,hσ⟩
  intro a
  apply f.injective
  change f (σ a′) = f ((σ a)′)
  rw [hσ,hf,hσ,hg]

/-- A generated fundamental field embeds differentially into any
ambient field carrying a fundamental matrix for the same system. -/
theorem exists_solutionField_embedding [IsAlgClosed C]
    (hcS : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (hcS0 : ∀ c : C, (algebraMap C S c)′ = 0)
    (hcT : ∀ a : T, a′ = 0 → ∃ c : C, a = algebraMap C T c)
    (hcT0 : ∀ c : C, (algebraMap C T c)′ = 0)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ) (Z : (Matrix n n T)ˣ)
    (hY : derivative (Y : Matrix n n S) = A.map (algebraMap K S)*Y)
    (hZ : derivative (Z : Matrix n n T) = A.map (algebraMap K T)*Z)
    [IsFractionRing (solutionRing (K := K) Y) S] :
    ∃ f : S →ₐ[K] T, ∀ a, f a′ = (f a)′ := by
  let := ringDifferential A Y hY
  let := ringDifferential A Z hZ
  have := ringDifferentialAlgebra A Y hY
  have := ringDifferentialAlgebra A Z hZ
  have : DifferentialAlgebra (solutionRing (K := K) Y) S := ⟨fun _ => rfl⟩
  obtain ⟨e,he⟩ := exists_solutionRing_equiv hcS hcS0 hcT hcT0 A Y Z hY hZ
  let g := (solutionRing (K := K) Z).val.comp e.toAlgHom
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let f : S →ₐ[K] T := IsFractionRing.liftAlgHom hg
  have hf (a : solutionRing (K := K) Y) : f (algebraMap _ S a) = g a :=
    IsFractionRing.lift_algebraMap (g := g.toRingHom) hg a
  have hdg (a : solutionRing (K := K) Y) : g a′ = (g a)′ := by
    change (e a′ : T) = (e a : T)′
    rw [he]
    rfl
  refine ⟨f,?_⟩
  intro a
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (solutionRing (K := K) Y) a
  simp only [Derivation.leibniz_div,smul_eq_mul,deriv_algebraMap,map_div₀,
    map_mul,map_sub,map_inv₀,map_pow,hf,hdg]

end
end BinomialPowerSums.DifferentialMatrix
