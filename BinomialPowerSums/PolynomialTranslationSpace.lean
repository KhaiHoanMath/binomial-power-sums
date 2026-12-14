import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharP.Algebra

/-!
# Translation spaces of polynomial relations

For a tuple in a field extension of characteristic zero, the translations
with coordinates in the base field that preserve every polynomial relation
form a vector subspace. Scalar closure is proved directly: repeated
translation gives every nonnegative integer multiple, and polynomial
interpolation gives every scalar multiple.

No algebraic-group closedness theorem is assumed. Actual base-field
automorphisms whose differences belong to the base give elements of this
subspace. If every translation direction occurs, the tuple is algebraically
independent.
-/

namespace BinomialPowerSums.PolynomialTranslation

open MvPolynomial
noncomputable section

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Translation by `v` respects all relations of `u` over the base field. -/
def Preserves (u : ι → L) (v : ι → K) : Prop :=
  ∀ P : MvPolynomial ι K, aeval u P = 0 →
    aeval (fun i => u i + algebraMap K L (v i)) P = 0

/-- Translation on the source polynomial algebra. -/
def shift (v : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => X i + C (v i))

@[simp] theorem aeval_shift (u : ι → L) (v : ι → K) (P : MvPolynomial ι K) :
    aeval u (shift v P) = aeval (fun i => u i + algebraMap K L (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,map_mul,hP]
    simp [shift]

@[simp] theorem preserves_zero (u : ι → L) : Preserves u (0 : ι → K) := by
  intro P hP
  simpa using hP

theorem Preserves.add {u : ι → L} {v w : ι → K}
    (hv : Preserves u v) (hw : Preserves u w) : Preserves u (v+w) := by
  intro P hP
  have h : aeval u (shift v P) = 0 := by rw [aeval_shift]; exact hv P hP
  have h' := hw (shift v P) h
  rw [← aeval_shift] at h'
  rw [aeval_shift,aeval_shift] at h'
  convert h' using 1
  congr 2
  funext i
  simp only [Pi.add_apply,map_add]
  ring

theorem Preserves.nsmul {u : ι → L} {v : ι → K}
    (hv : Preserves u v) (n : ℕ) : Preserves u (n • v) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [succ_nsmul] using ih.add hv

/-- The polynomial obtained by moving the tuple in one fixed direction. -/
def flow (u : ι → L) (v : ι → K) (P : MvPolynomial ι K) : Polynomial L :=
  eval₂Hom (Polynomial.C.comp (algebraMap K L))
    (fun i => Polynomial.C (u i) + Polynomial.C (algebraMap K L (v i))*Polynomial.X) P

@[simp] theorem flow_eval (u : ι → L) (v : ι → K) (P : MvPolynomial ι K) (t : L) :
    (flow u v P).eval t =
      aeval (fun i => u i + algebraMap K L (v i)*t) P := by
  unfold flow
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add,Polynomial.eval_add,hP,hQ]
  | mul_X P i hP => simp only [map_mul,Polynomial.eval_mul,aeval_X,eval₂Hom_X',
      Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,hP]

/-- Integer powers of one relation-preserving translation give its
entire scalar line in characteristic zero. -/
theorem Preserves.smul [CharZero K] {u : ι → L} {v : ι → K}
    (hv : Preserves u v) (c : K) : Preserves u (c • v) := by
  intro P hP
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hz (n : ℕ) : (flow u v P).eval (n : L) = 0 := by
    rw [flow_eval]
    have h := hv.nsmul n P hP
    convert h using 1
    congr 2
    funext i
    simp only [Pi.smul_apply,nsmul_eq_mul,map_mul,map_natCast]
    ring
  have hp : flow u v P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := L))).mono
    rintro _ ⟨n,rfl⟩
    exact hz n
  have h := congrArg (fun Q : Polynomial L => Q.eval (algebraMap K L c)) hp
  rw [flow_eval,Polynomial.eval_zero] at h
  convert h using 1
  congr 2
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

/-- The vector space of all relation-preserving translation directions. -/
def space [CharZero K] (u : ι → L) : Submodule K (ι → K) where
  carrier := {v | Preserves u v}
  zero_mem' := preserves_zero (K := K) u
  add_mem' := fun hv hw => hv.add hw
  smul_mem' := fun c _ hv => hv.smul c

@[simp] theorem mem_space [CharZero K] (u : ι → L) (v : ι → K) :
    v ∈ space u ↔ Preserves u v := Iff.rfl

/-- A base-field automorphism acting by translation supplies an actual
element of the relation-preserving translation space. -/
theorem automorphism_preserves (u : ι → L) (v : ι → K) (σ : L ≃ₐ[K] L)
    (hσ : ∀ i, σ (u i) = u i + algebraMap K L (v i)) : Preserves u v := by
  intro P hP
  have h := MvPolynomial.comp_aeval_apply (f := u) σ.toAlgHom P
  rw [hP,map_zero] at h
  change 0 = aeval (fun i => σ (u i)) P at h
  simpa only [hσ] using h.symm

/-- If every base-field translation preserves the tuple's relations,
there are no nonzero relations. -/
theorem independent_of_space_eq_top [CharZero K] (u : ι → L)
    (h : space (K := K) u = ⊤) : AlgebraicIndependent K u := by
  classical
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply algebraicIndependent_iff.mpr
  intro P hP
  let Q : MvPolynomial ι L :=
    eval₂Hom (MvPolynomial.C.comp (algebraMap K L)) (fun i => C (u i)+X i) P
  have he (x : ι → L) : eval x Q = aeval (fun i => u i+x i) P := by
    change eval x (eval₂ (MvPolynomial.C.comp (algebraMap K L))
      (fun i => C (u i)+X i) P) = _
    rw [eval_eval₂]
    have hc : (eval x).comp (MvPolynomial.C.comp (algebraMap K L)) = algebraMap K L := by
      ext a
      simp
    rw [hc]
    simp only [map_add,eval_C,eval_X,aeval_def]
  have hQ : Q = 0 := by
    let s : Set L := Set.range (algebraMap K L)
    have hs : s.Infinite := Set.infinite_range_of_injective (algebraMap K L).injective
    apply MvPolynomial.funext_set (fun _ : ι => s) (fun _ => hs)
    intro x hx
    have hx' : ∀ i, ∃ c : K, algebraMap K L c = x i := fun i => hx i (Set.mem_univ i)
    choose c hc using hx'
    have hm : c ∈ space (K := K) u := by rw [h]; trivial
    have ht := hm P hP
    simpa only [he,hc,map_zero] using ht
  have hz (x : ι → L) : aeval x P = 0 := by
    have ht := he (fun i => x i-u i)
    rw [hQ,map_zero] at ht
    have hx : (fun i => u i + (x i-u i)) = x := by
      funext i
      ring
    rw [hx] at ht
    exact ht.symm
  apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [map_zero]
  let : Infinite L := Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
  apply MvPolynomial.funext
  intro x
  simpa only [eval_map,aeval_def,map_zero] using hz x

/-- Algebraically independent tuples admit every translation direction. -/
theorem space_eq_top_of_independent [CharZero K] {u : ι → L}
    (h : AlgebraicIndependent K u) : space (K := K) u = ⊤ := by
  apply top_unique
  intro v _ P hP
  rw [(algebraicIndependent_iff.mp h) P hP,map_zero]

/-- Relation-preserving translations detect algebraic independence
exactly, in characteristic zero. -/
theorem space_eq_top_iff [CharZero K] (u : ι → L) :
    space (K := K) u = ⊤ ↔ AlgebraicIndependent K u :=
  ⟨independent_of_space_eq_top u,space_eq_top_of_independent⟩

/-- It suffices to exhibit relation-preserving translations spanning the
coordinate space. The individual translations need not exhaust it. -/
theorem independent_of_spanning_directions [CharZero K] {J : Type*}
    (u : ι → L) (v : J → ι → K)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hv : ∀ j, Preserves u (v j)) : AlgebraicIndependent K u := by
  apply independent_of_space_eq_top u
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact hv j

/-- A spanning collection of actual automorphism translations forces
algebraic independence. Scalar interpolation supplies all missing
translations automatically. -/
theorem independent_of_spanning_automorphisms [CharZero K] {J : Type*}
    (u : ι → L) (v : J → ι → K) (σ : J → L ≃ₐ[K] L)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hσ : ∀ j i, σ j (u i) = u i + algebraMap K L (v j i)) :
    AlgebraicIndependent K u :=
  independent_of_spanning_directions u v hspan
    (fun j => automorphism_preserves u (v j) (σ j) (hσ j))

end
end BinomialPowerSums.PolynomialTranslation
