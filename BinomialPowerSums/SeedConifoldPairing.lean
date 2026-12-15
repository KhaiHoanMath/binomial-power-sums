import BinomialPowerSums.SeedConifoldCriterion
import BinomialPowerSums.SeedConifoldExtension

/-!
# Descent of the concomitant to a nonzero invariant form

A horizontal evaluation of the Taylor span at each column yields a
constant Gram matrix. Nonvanishing follows from nonsingularity of the
frame, since every functional on the span is a combination of these
columns. In the signed case it suffices to act on coefficients on the
two-sheeted cover and then descend through the half-turn.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan FifthComplex
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000


open ComplexSeed QuarticJet.Frobenius GaloisProperties
local instance pairCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance pairDiffL : Differential L := ⟨CompanionJets.laurentD⟩
section
local instance pairDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
attribute [local instance 2300] graphModule
attribute [local instance 2301] graphSMul

variable {n : ℕ} {s : Fin n → L} {B : LinearMap.BilinForm E (L →ₗ[K] E)}
  {M : Matrix (Fin n) (Fin n) E} {G : Matrix (Fin n) (Fin n) ℂ}
  {φ : Fin n → L →ₗ[K] E}

private theorem represented (hM : IsUnit M) (hφ : ∀ i j, φ i (s j) = M j i)
    (f : L →ₗ[K] E) :
    ∃ a : Fin n → E, ∀ x ∈ Submodule.span K (Set.range s),
      f x = (∑ i, a i • φ i : L →ₗ[K] E) x := by
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM (f ∘ s)
  refine ⟨a,?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    simpa only [Function.comp_apply,Matrix.mulVec,dotProduct,LinearMap.sum_apply,
      LinearMap.smul_apply,hφ,smul_eq_mul,mul_comm] using (congrFun ha j).symm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

private theorem gram_nonzero (hB : PairingCriterion n s B)
    (hM : IsUnit M) (hφ : ∀ i j, φ i (s j) = M j i)
    (hG : ∀ i j, B (φ i) (φ j) = algebraMap ℂ E (G i j)) :
    G.toBilin' ≠ 0 := by
  intro hz
  have hz' : G = 0 := (map_eq_zero_iff _ Matrix.toBilin'.injective).mp hz
  obtain ⟨f,g,hfg⟩ := hB.nonzero
  obtain ⟨a,ha⟩ := represented hM hφ f
  obtain ⟨b,hb⟩ := represented hM hφ g
  have he := hB.natural Eq (fun _ => rfl) (fun _ _ _ _ => congrArg₂ (· + ·))
    (fun _ _ _ _ => congrArg₂ (· * ·)) f g _ _ ha hb
  apply hfg
  rw [he]
  simp [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,hG,hz']

private def Respects (M : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ R : E → E → Prop,
    (∀ a : K, R (algebraMap K E a) (algebraMap K E a)) ∧
    (∀ x y u v, R x y → R u v → R (x+u) (y+v)) ∧
    (∀ x y u v, R x y → R u v → R (x*u) (y*v)) ∧
    (∀ x y z, R x y → R x z → y = z) ∧
    ∀ i j, R (M j i) (∑ k, algebraMap ℂ E (A k i) * M j k)

private theorem invariant_gram (hB : PairingCriterion n s B)
    (hφ : ∀ i j, φ i (s j) = M j i)
    (hG : ∀ i j, B (φ i) (φ j) = algebraMap ℂ E (G i j))
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : Respects M A)
    (x y : Fin n → ℂ) : G.toBilin' (A.mulVec x) (A.mulVec y) = G.toBilin' x y := by
  obtain ⟨R,hK,ha,hm,he,hR⟩ := hA
  let ψ (i : Fin n) := ∑ k, algebraMap ℂ E (A k i) • φ k
  have hp (i : Fin n) : ∀ z ∈ Submodule.span K (Set.range s), R (φ i z) (ψ i z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      simpa only [ψ,LinearMap.sum_apply,LinearMap.smul_apply,hφ,smul_eq_mul] using hR i j
    | zero => simpa only [map_zero] using hK 0
    | add x y _ _ hx hy => rw [map_add,map_add]; exact ha _ _ _ _ hx hy
    | smul a x _ hx =>
      rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
      exact hm _ _ _ _ (hK a) hx
  have hcongr : A.transpose * G * A = G := by
    ext i j
    apply (algebraMap ℂ E).injective
    have hp' := hB.natural R hK ha hm (φ i) (φ j) _ _ (hp i) (hp j)
    have hC : R (algebraMap ℂ E (G i j)) (algebraMap ℂ E (G i j)) := by
      rw [IsScalarTower.algebraMap_apply ℂ K E]
      exact hK _
    rw [hG] at hp'
    have heq := he _ _ _ hp' hC
    rw [← heq]
    simp only [ψ,Matrix.mul_apply,Matrix.transpose_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,
      LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hG]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  change G.toBilin'.comp A.toLin' A.toLin' x y = _
  rw [Matrix.toBilin'_comp,hcongr]

private theorem criterion_form (hB : PairingCriterion n s B)
    (hM : IsUnit M) (hφ : ∀ i j, φ i (s j) = M j i)
    (hd : ∀ i, ∀ x ∈ Submodule.span K (Set.range s),
      φ i (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (φ i x)) :
    ∃ b : LinearMap.BilinForm ℂ (Fin n → ℂ), b ≠ 0 ∧
      ∀ A, Respects M A → ∀ x y, b (A.mulVec x) (A.mulVec y) = b x y := by
  choose G hG using fun i j => hB.constant (φ i) (φ j) (hd i) (hd j)
  exact ⟨Matrix.toBilin' G,gram_nonzero hB hM hφ hG,invariant_gram hB hφ hG⟩

private theorem respects_subfield {A : Matrix (Fin n) (Fin n) ℂ}
    (S : Subfield E) (f : S →+* E)
    (hK : ∀ a : K, coefficient (algebraMap K L a) ∈ S)
    (hf : ∀ (a : K) (ha : coefficient (algebraMap K L a) ∈ S),
      f ⟨coefficient (algebraMap K L a),ha⟩ = coefficient (algebraMap K L a))
    (he : ∀ i j, ∃ h : M j i ∈ S,
      f ⟨M j i,h⟩ = ∑ k, algebraMap ℂ E (A k i) * M j k) :
    Respects M A := by
  refine ⟨fun x y => ∃ h : x ∈ S, f ⟨x,h⟩ = y,fun a => ⟨hK a,hf a _⟩,?_,?_,?_,he⟩
  · rintro x _ u _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨S.add_mem h k,map_add f ⟨x,h⟩ ⟨u,k⟩⟩
  · rintro x _ u _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨S.mul_mem h k,map_mul f ⟨x,h⟩ ⟨u,k⟩⟩
  · rintro x _ _ ⟨h,rfl⟩ ⟨k,rfl⟩
    rfl

end

private theorem action_val {n : ℕ} {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [Differential F] [DifferentialAlgebra K F] [IsScalarTower ℂ K F]
    (C : Frame n F) (σ : automorphisms C.Extension) (i j : Fin n) :
    (σ.val (C.closed.matrix j i)).val =
      ∑ k, algebraMap ℂ F (C.closed.actionMatrix σ k i) * C.matrix j k := by
  rw [Frame.matrix,Frame.action_formula]
  change C.field.val (∑ k, _ * _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  congr 1
  exact (IsScalarTower.algebraMap_apply ℂ K F _).symm

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

/-- A notation for preservation over the base while computing on the cover. -/
def coverPreserves (r : ℕ) (hr : 2 ≤ r) (b : LinearMap.BilinForm ℂ (Fin (r^2/4) → ℂ)) :
    Prop := Preserves (alternatingFrame r hr) b

private theorem coverPreserves_of_respects (r : ℕ) (hr : 2 ≤ r)
    (b : LinearMap.BilinForm ℂ (Fin (r^2/4) → ℂ))
    (hb : ∀ A, Respects (coverMatrix r hr) A → ∀ x y, b (A.mulVec x) (A.mulVec y) = b x y) :
    coverPreserves r hr b := by
  apply coverGroup_descent
  intro σ hσ
  apply hb
  obtain ⟨S,hs,hK,f,hf,hk⟩ := coverGroup_extension r hr hσ
  apply respects_subfield S f hK hk
  intro i j
  let C := alternatingFrame r hr
  exact ⟨hs (C.closed.matrix j i),
    (hf (C.closed.matrix j i) _).trans (action_val C σ i j)⟩

end

local instance pairBaseDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
attribute [local instance 2300] graphModule
attribute [local instance 2301] graphSMul

theorem ordinary_pairing (r : ℕ) (hr : 2 ≤ r) (B : LinearMap.BilinForm E (L →ₗ[K] E))
    (hB : PairingCriterion _ (fun i : Fin ((r+1)^2/8) => jet (ordinarySeries r) i.val) B) :
    ∃ b : LinearMap.BilinForm ℂ (Fin ((r+1)^2/8) → ℂ), b ≠ 0 ∧ Preserves (ordinaryFrame r hr) b := by
  let C := ordinaryFrame r hr
  obtain ⟨_,φ,hφ,hd⟩ := ordinary_horizontal r hr
  obtain ⟨b,hb,hb'⟩ := criterion_form hB C.matrix_isUnit hφ hd
  refine ⟨b,hb,?_⟩
  intro σ
  apply hb'
  let f : C.field.toSubfield →+* E := C.field.val.toRingHom.comp σ.val.toRingHom
  have hk (a : K) : coefficient (algebraMap K L a) ∈ C.field.toSubfield := C.field.algebraMap_mem a
  refine respects_subfield C.field.toSubfield f hk ?_ ?_
  · intro a ha
    exact congrArg Subtype.val (σ.val.commutes a)
  · intro i j
    exact ⟨(C.closed.matrix j i).prop,action_val C σ i j⟩

theorem alternating_pairing (r : ℕ) (hr : 2 ≤ r) (B : LinearMap.BilinForm E (L →ₗ[K] E))
    (hB : PairingCriterion _
      (fun i : Fin (r^2/4) => signedPull (jet (alternatingSeries r) i.val)) B) :
    ∃ b : LinearMap.BilinForm ℂ (Fin (r^2/4) → ℂ), b ≠ 0 ∧ coverPreserves r hr b := by
  obtain ⟨_,φ,hφ,hd⟩ := alternating_horizontal r hr
  obtain ⟨b,hb,hb'⟩ := criterion_form hB (coverMatrix_isUnit r hr) hφ hd
  exact ⟨b,hb,coverPreserves_of_respects r hr b hb'⟩

end
end BinomialPowerSums.SeedGalois
