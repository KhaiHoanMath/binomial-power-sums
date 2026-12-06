import BinomialPowerSums.LogBoundaryDifferential
import BinomialPowerSums.SplitExteriorPullback
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! # Cartan homotopy for a vertical vector field tangent to the boundary

A relative derivation acts on the Kähler exterior powers by contraction.
If it preserves chart functions and sends each boundary equation to a
chart multiple of itself, contraction preserves each intrinsic logarithmic
weight. In a commuting cotangent frame Cartan's operator has the Lie
derivative formula on all generators a₀ da₁ ∧ ⋯ ∧ daₙ.
-/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
variable {K A S I : Type*} [Field K] [CommRing S] [Algebra K S]
variable {d n : ℕ}

/-- Interior multiplication by a relative vector field on actual Kähler
exterior powers. The alternating formula contracts one slot at a time. -/
def contraction (V : Derivation K S S) (n : ℕ) :
    (⋀[S]^(n+1) Ω[S⁄K]) →ₗ[S] (⋀[S]^n Ω[S⁄K]) :=
  exteriorPower.alternatingMapLinearEquiv <| AlternatingMap.alternatizeUncurryFin <|
    (LinearMap.toSpanSingleton S _ (exteriorPower.ιMulti S n)).comp V.liftKaehlerDifferential

theorem contraction_wedge (V : Derivation K S S) (a : Fin (n+1) → Ω[S⁄K]) :
    contraction V n (exteriorPower.ιMulti S (n+1) a) =
      ∑ i, (-1:ℤ)^i.val • (V.liftKaehlerDifferential (a i) • exteriorPower.ιMulti S n (i.removeNth a)) := by
  rw [contraction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.alternatizeUncurryFin_apply]
  rfl

section Tangency

variable [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]

/-- Tangency asks for chart-regular derivatives of chart functions and
chart-regular logarithmic derivatives of the boundary equations. -/
structure TangentToBoundary (V : Derivation K S S) (u : I → Sˣ) : Prop where
  regular : ∀ a : A, ∃ c : A, algebraMap A S c = V (algebraMap A S a)
  logarithmic : ∀ i, ∃ c : A, V (u i : S) = algebraMap A S c * (u i : S)

private theorem tangent_log_evaluation (V : Derivation K S S) (u : I → Sˣ)
    (hV : TangentToBoundary (A:=A) V u) {a : Ω[S⁄K]} (ha : a ∈ logOne (A:=A) u) :
    V.liftKaehlerDifferential a ∈ (Algebra.linearMap A S).range := by
  let P := (Algebra.linearMap A S).range.comap (V.liftKaehlerDifferential.restrictScalars A)
  have h : logOne (K:=K) (A:=A) u ≤ P := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change ∃ c : A, algebraMap A S c = V.liftKaehlerDifferential (D K S (algebraMap A S a))
      rw [V.liftKaehlerDifferential_comp_D]
      exact hV.regular a
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨c,hc⟩ := hV.logarithmic i
      refine ⟨c,?_⟩
      change algebraMap A S c = V.liftKaehlerDifferential (dlog (u i))
      rw [dlog, map_smul, V.liftKaehlerDifferential_comp_D, hc, smul_eq_mul, mul_left_comm]
      simp
  exact h ha

/-- A tangent vertical field contracts the logarithmic complex without
raising its weight, even when normal equations are not independent coordinates. -/
theorem contraction_weight (V : Derivation K S S) (u : I → Sˣ) (hV : TangentToBoundary (A:=A) V u)
    (n w : ℕ) {x : ⋀[S]^(n+1) Ω[S⁄K]} (hx : x ∈ weight (A:=A) u (n+1) w) :
    contraction V n x ∈ weight (A:=A) u n w := by
  let P := weight (A:=A) (K:=K) u n w
  have h : weight (A:=A) (K:=K) u (n+1) w ≤ P.comap ((contraction V n).restrictScalars A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
    change contraction V n (exteriorPower.ιMulti S (n+1) a) ∈ P
    rw [contraction_wedge]
    apply P.sum_mem
    intro i _
    apply P.toAddSubgroup.zsmul_mem
    have hL : a i ∈ logOne (A:=A) u := by
      by_cases hi : i ∈ J
      · exact hl i hi
      · exact (le_sup_left : regularOne (K:=K) (A:=A) (S:=S) ≤ logOne u) (hr i hi)
    obtain ⟨r,her⟩ := tangent_log_evaluation V u hV hL
    rw [← her]
    change algebraMap A S r • exteriorPower.ιMulti S n (i.removeNth a) ∈ P
    rw [IsScalarTower.algebraMap_smul]
    apply P.smul_mem
    apply Submodule.subset_span
    refine ⟨_,J.preimage i.succAbove (Fin.succAbove_right_injective (p:=i)).injOn,?_,?_,?_,rfl⟩
    · rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hJ
    · intro j hj
      exact hl _ (Finset.mem_preimage.mp hj)
    · intro j hj
      exact hr _ (fun h => hj (Finset.mem_preimage.mpr h))
  exact h hx

end Tangency

section Lifts

variable {R : Type*} [CommRing R] [Algebra R S]

/-- Two absolute lifts with the same derivative on the base differ by a
relative vector field. -/
def verticalDifference (P Q : Derivation R S S)
    (h : ∀ k : K, P (algebraMap K S k) = Q (algebraMap K S k)) : Derivation K S S where
  toFun x := (P - Q) x
  map_add' := (P - Q).map_add
  map_smul' k x := by
    change (P - Q) (k • x) = k • ((P - Q) x)
    rw [Algebra.smul_def, (P-Q).leibniz]
    have hz : (P-Q) (algebraMap K S k) = 0 := sub_eq_zero.mpr (h k)
    rw [hz, smul_zero, add_zero, IsScalarTower.algebraMap_smul]
  map_one_eq_zero' := (P - Q).map_one_eq_zero
  leibniz' := (P - Q).leibniz

/-- Regular lifts tangent to each boundary equation have tangent vertical
difference. Both logarithmic coefficients are subtracted on the chart. -/
theorem verticalDifference_tangent [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]
    (P Q : Derivation R S S) (h : ∀ k : K, P (algebraMap K S k) = Q (algebraMap K S k)) (u : I → Sˣ)
    (hPr : ∀ a : A, ∃ c : A, algebraMap A S c = P (algebraMap A S a))
    (hQr : ∀ a : A, ∃ c : A, algebraMap A S c = Q (algebraMap A S a))
    (hPl : ∀ i, ∃ c : A, P (u i : S) = algebraMap A S c * (u i : S))
    (hQl : ∀ i, ∃ c : A, Q (u i : S) = algebraMap A S c * (u i : S)) :
    TangentToBoundary (A:=A) (verticalDifference P Q h) u := by
  constructor
  · intro a
    obtain ⟨c,hc⟩ := hPr a
    obtain ⟨e,he⟩ := hQr a
    exact ⟨c-e, by change algebraMap A S (c-e) = P _ - Q _; rw [map_sub,hc,he]⟩
  · intro i
    obtain ⟨c,hc⟩ := hPl i
    obtain ⟨e,he⟩ := hQl i
    exact ⟨c-e, by change P _ - Q _ = algebraMap A S (c-e) * _; rw [map_sub,sub_mul,hc,he]⟩

end Lifts


/-- Cartan's relative degree-zero operator on positive-degree forms. -/
def cartanOperator (b : Module.Basis (Fin d) S Ω[S⁄K]) (V : Derivation K S S) (n : ℕ) :
    (⋀[S]^(n+1) Ω[S⁄K]) →ₗ[K] (⋀[S]^(n+1) Ω[S⁄K]) :=
  (frameExteriorD b n).comp ((contraction V n).restrictScalars K) +
    ((contraction V (n+1)).restrictScalars K).comp (frameExteriorD b (n+1))

/-- On a function the contraction of its universal differential is its
directional derivative, using the canonical identification of degree zero. -/
theorem contraction_function (V : Derivation K S S) (f : S) :
    exteriorPower.zeroEquiv S Ω[S⁄K] (contraction V 0 (exteriorPower.ιMulti S 1 (fun _ => D K S f))) = V f := by
  rw [contraction_wedge, Fin.sum_univ_one]
  simp

/-- Cartan's operator and the differential commute, as follows from d²=0. -/
theorem cartan_commutes_d (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (n : ℕ) (x : ⋀[S]^(n+1) Ω[S⁄K]) :
    frameExteriorD b (n+1) (cartanOperator b V n x) = cartanOperator b V (n+1) (frameExteriorD b (n+1) x) := by
  change frameExteriorD b (n+1) (frameExteriorD b n (contraction V n x) + contraction V (n+1) (frameExteriorD b (n+1) x)) =
    frameExteriorD b (n+1) (contraction V (n+1) (frameExteriorD b (n+1) x)) +
    contraction V (n+2) (frameExteriorD b (n+2) (frameExteriorD b (n+1) x))
  have hsq (k : ℕ) (y : ⋀[S]^k Ω[S⁄K]) : frameExteriorD b (k+1) (frameExteriorD b k y) = 0 :=
    torusExteriorD_squared b hb 0 k y
  rw [map_add, hsq n, hsq (n+1), map_zero, zero_add, add_zero]

private def front (v : Fin n → Ω[S⁄K]) : Ω[S⁄K] →ₗ[S] (⋀[S]^(n+1) Ω[S⁄K]) where
  toFun a := exteriorPower.ιMulti S (n+1) (Fin.cons a v)
  map_add' a b := by
    let p := Fin.cons (α := fun _ : Fin (n+1) => Ω[S⁄K]) 0 v
    have h (x : Ω[S⁄K]) : Fin.cons x v = Function.update p 0 x := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [p]
    rw [h, AlternatingMap.map_update_add, ← h, ← h]
  map_smul' c a := by
    let p := Fin.cons (α := fun _ : Fin (n+1) => Ω[S⁄K]) 0 v
    have h (x : Ω[S⁄K]) : Fin.cons x v = Function.update p 0 x := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [p]
    rw [h, AlternatingMap.map_update_smul, ← h]
    rfl

private theorem contraction_cons (V : Derivation K S S) (a : Ω[S⁄K]) (v : Fin (n+1) → Ω[S⁄K]) :
    contraction V (n+1) (exteriorPower.ιMulti S (n+2) (Fin.cons a v)) =
      V.liftKaehlerDifferential a • exteriorPower.ιMulti S (n+1) v -
      ∑ i : Fin (n+1), (-1:ℤ)^i.val • (V.liftKaehlerDifferential (v i) • front (i.removeNth v) a) := by
  rw [contraction_wedge, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons,
    Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, sub_eq_add_neg, Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change _ • (_ • exteriorPower.ιMulti S (n+1) (Fin.cons a v ∘ i.succ.succAbove)) = _
  rw [Fin.cons_comp_succ_succAbove]
  rfl

private theorem d_contraction_exact (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (V : Derivation K S S)
    (a : S) (f : Fin (n+1) → S) :
    frameExteriorD b n (contraction V n (a • exteriorPower.ιMulti S (n+1) (fun i => D K S (f i)))) =
      ∑ i : Fin (n+1), (-1:ℤ)^i.val •
        (a • front (fun j => D K S (i.removeNth f j)) (D K S (V (f i))) +
         V (f i) • front (fun j => D K S (i.removeNth f j)) (D K S a)) := by
  rw [map_smul, contraction_wedge, Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [V.liftKaehlerDifferential_comp_D]
  rw [smul_comm a ((-1:ℤ)^i.val), smul_smul, map_zsmul]
  change _ • frameExteriorD b n ((a * V (f i)) • exteriorPower.ιMulti S n (fun j => D K S (i.removeNth f j))) = _
  rw [frameExteriorD_exact_generator b hb]
  change _ • (front (fun j => D K S (i.removeNth f j))) (D K S (a * V (f i))) = _
  rw [Derivation.leibniz, map_add, map_smul, map_smul]

/-- Cartan's operator differentiates the coefficient and each one-form
factor by V. The signed expression writes the differentiated factor first.
This is the Lie derivative formula on Kähler generators in every positive degree. -/
theorem cartan_exact_generator (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (V : Derivation K S S)
    (a : S) (f : Fin (n+1) → S) :
    cartanOperator b V n (a • exteriorPower.ιMulti S (n+1) (fun i => D K S (f i))) =
      V a • exteriorPower.ιMulti S (n+1) (fun i => D K S (f i)) +
      ∑ i : Fin (n+1), (-1:ℤ)^i.val • (a • exteriorPower.ιMulti S (n+1)
        (Fin.cons (D K S (V (f i))) (fun j => D K S (i.removeNth f j)))) := by
  change frameExteriorD b n (contraction V n _) + contraction V (n+1) (frameExteriorD b (n+1) _) = _
  rw [d_contraction_exact b hb, frameExteriorD_exact_generator b hb, contraction_cons]
  simp only [V.liftKaehlerDifferential_comp_D, smul_add, Finset.sum_add_distrib]
  let E := ∑ i, (-1 : ℤ)^i.val • (a • front (fun j => D K S (i.removeNth f j)) (D K S (V (f i))))
  let F := ∑ i, (-1 : ℤ)^i.val • (V (f i) • front (fun j => D K S (i.removeNth f j)) (D K S a))
  let G := V a • exteriorPower.ιMulti S (n+1) (fun i => D K S (f i))
  change (E + F) + (G - F) = G + E
  abel

/-- Cartan's operator preserves each intrinsic weight on all forms. -/
theorem cartan_weight [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : I → Sˣ) (hV : TangentToBoundary (A:=A) V u)
    (n w : ℕ) {x : ⋀[S]^(n+1) Ω[S⁄K]} (hx : x ∈ weight (A:=A) u (n+1) w) :
    cartanOperator b V n x ∈ weight (A:=A) u (n+1) w :=
  (weight u _ _).add_mem (exteriorD_weight b hb u n w (contraction_weight V u hV n w hx))
    (contraction_weight V u hV (n+1) w (exteriorD_weight b hb u (n+1) w hx))

/-- On a closed form, the Cartan operator is the differential of its
contracted primitive. The primitive remains in the same logarithmic weight. -/
theorem cartan_closed_weight [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (V : Derivation K S S) (u : I → Sˣ)
    (hV : TangentToBoundary (A:=A) V u) (n w : ℕ) (x : ⋀[S]^(n+1) Ω[S⁄K])
    (hx : x ∈ weight (A:=A) u (n+1) w) (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y ∈ weight (A:=A) u n w, frameExteriorD b n y = cartanOperator b V n x := by
  exact ⟨contraction V n x, contraction_weight V u hV n w hx, by
    change frameExteriorD b n _ = frameExteriorD b n _ + contraction V (n+1) (frameExteriorD b (n+1) x)
    rw [hc, map_zero, add_zero]; rfl⟩

end
end BinomialPowerSums.LogBoundary
