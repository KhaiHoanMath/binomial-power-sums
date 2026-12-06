import BinomialPowerSums.LogBoundaryCartan

/-! # Parameter lifts on relative Kähler forms

An additive action extending a lift on functions, satisfying the scalar
Leibniz rule and commuting with the relative differential, is unique.
Changing the lift adds Cartan's operator for the relative difference. -/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
variable {K S R A I : Type*} [Field K] [CommRing S] [Algebra K S] [CommRing R] [Algebra R S]
variable {d k : ℕ}

/-- Degree-k exterior power of the relative Kähler module. -/
abbrev form (k : ℕ) := ⋀[S]^k Ω[S⁄K]

/-- The wedge of the universal differentials of a finite tuple of functions. -/
def exactWedge {k : ℕ} (f : Fin k → S) : form (K:=K) (S:=S) k :=
  exteriorPower.ιMulti S k (fun i => D K S (f i))

private theorem exactWedge_succ (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (f : Fin (k+1) → S) : exactWedge (K:=K) f =
      frameExteriorD b k (f 0 • exactWedge (fun j => f j.succ)) := by
  rw [exactWedge, exactWedge, frameExteriorD_exact_generator b hb]
  apply congrArg (exteriorPower.ιMulti S _)
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The Lie derivative of an absolute parameter lift on the relative
de Rham complex. Its three rules characterize the action on all forms. -/
structure LiftAction (b : Module.Basis (Fin d) S Ω[S⁄K]) (P : Derivation R S S) where
  act (k : ℕ) : form (K:=K) (S:=S) k →+ form (K:=K) (S:=S) k
  leibniz (k : ℕ) (a : S) (x : form (K:=K) (S:=S) k) : act k (a • x) = P a • x + a • act k x
  closed (k : ℕ) (x : form (K:=K) (S:=S) k) : act (k+1) (frameExteriorD b k x) = frameExteriorD b k (act k x)
  empty (f : Fin 0 → S) : act 0 (exactWedge (K:=K) f) = 0

/-- Action on functions and compatibility with d determine the action on
a₀ da₁ ∧ ⋯ ∧ daₖ and hence on every Kähler form. -/
theorem LiftAction.unique {b : Module.Basis (Fin d) S Ω[S⁄K]}
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    {P : Derivation R S S} (L M : LiftAction b P) (k : ℕ) : L.act k = M.act k := by
  induction k with
  | zero =>
    apply ext_on_exact_generators
    intro a f
    change L.act 0 (a • exactWedge f) = M.act 0 (a • exactWedge f)
    rw [L.leibniz, M.leibniz, L.empty, M.empty]
  | succ k ih =>
    apply ext_on_exact_generators
    intro a f
    change L.act _ (a • exactWedge f) = M.act _ (a • exactWedge f)
    rw [L.leibniz, M.leibniz, exactWedge_succ b hb f, L.closed, M.closed, ih]

/-- Cartan's operator in every nonnegative degree. In degree zero its
only summand is the contraction of the relative differential. -/
def cartanAll (b : Module.Basis (Fin d) S Ω[S⁄K]) (V : Derivation K S S) :
    (k : ℕ) → (form (K:=K) (S:=S) k →ₗ[K] form (K:=K) (S:=S) k)
  | 0 => ((contraction V 0).restrictScalars K).comp (frameExteriorD b 0)
  | n+1 => cartanOperator b V n

private theorem cartanAll_zero (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (a : S) (f : Fin 0 → S) :
    cartanAll b V 0 (a • exactWedge f) = V a • exactWedge f := by
  change contraction V 0 (frameExteriorD b 0 (a • exteriorPower.ιMulti S 0 _)) = _
  rw [frameExteriorD_exact_generator b hb]
  apply (exteriorPower.zeroEquiv S Ω[S⁄K]).injective
  rw [map_smul, exactWedge, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  convert contraction_function V a using 3
  apply congrArg (exteriorPower.ιMulti S 1)
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  rfl

private theorem cartanAll_leibniz_wedge (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (k : ℕ) (a : S) (f : Fin k → S) :
    cartanAll b V k (a • exactWedge f) = V a • exactWedge f + a • cartanAll b V k (exactWedge f) := by
  cases k with
  | zero =>
    have he := cartanAll_zero b hb V (1:S) f
    simp only [one_smul, Derivation.map_one_eq_zero, zero_smul] at he
    rw [cartanAll_zero b hb, he, smul_zero, add_zero]
  | succ n =>
    have he := cartan_exact_generator b hb V (1:S) f
    simp only [one_smul, Derivation.map_one_eq_zero, zero_smul, zero_add] at he
    change cartanOperator b V n (a • exteriorPower.ιMulti S (n+1) _) =
      V a • exteriorPower.ιMulti S (n+1) _ + a • cartanOperator b V n (exteriorPower.ιMulti S (n+1) _)
    rw [cartan_exact_generator b hb, he, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]

theorem cartanAll_leibniz (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (k : ℕ) (a : S) (x : form (K:=K) (S:=S) k) :
    cartanAll b V k (a • x) = V a • x + a • cartanAll b V k x := by
  have hs := exteriorPower.ιMulti_span_of_span S k Ω[S⁄K] (span_range_derivation K S)
  have hx := hs.ge (show x ∈ ⊤ from trivial)
  induction hx using Submodule.span_induction generalizing a with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨f,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hv
    exact cartanAll_leibniz_wedge b hb V k a f
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [smul_add,map_add,hx a,hy a]
    abel
  | smul c x _ hx =>
    rw [smul_smul,hx,hx c,V.leibniz,add_smul,smul_add,smul_smul,smul_smul,smul_smul,smul_eq_mul,smul_eq_mul]
    rw [mul_comm c (V a)]
    abel

theorem cartanAll_closed (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (k : ℕ) (x : form (K:=K) (S:=S) k) :
    cartanAll b V (k+1) (frameExteriorD b k x) = frameExteriorD b k (cartanAll b V k x) := by
  cases k with
  | succ n => exact (cartan_commutes_d b hb V n x).symm
  | zero =>
    change frameExteriorD b 0 (contraction V 0 (frameExteriorD b 0 x)) +
      contraction V 1 (frameExteriorD b 1 (frameExteriorD b 0 x)) = _
    have hs : frameExteriorD b 1 (frameExteriorD b 0 x) = 0 := torusExteriorD_squared b hb 0 0 x
    rw [hs, map_zero, add_zero]
    rfl

/-- In a frame whose relative derivatives commute with the lift, apply
the lift to each coefficient. -/
def frameLie (b : Module.Basis (Fin d) S Ω[S⁄K]) (P : Derivation R S S) (k : ℕ) :
    form (K:=K) (S:=S) k →+ form (K:=K) (S:=S) k where
  toFun x := (formCoordinates b k).symm (fun i => P (formCoordinates b k x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    apply (formCoordinates b k).injective
    ext i
    simp

private theorem frameLie_coeff (b : Module.Basis (Fin d) S Ω[S⁄K]) (P : Derivation R S S)
    (k : ℕ) (x : form (K:=K) (S:=S) k) (s : Fin k ↪o Fin d) :
    formCoordinates b k (frameLie b P k x) s = P (formCoordinates b k x s) :=
  congrFun ((formCoordinates b k).apply_symm_apply _) s

private theorem differential_coeff (b : Module.Basis (Fin d) S Ω[S⁄K])
    (k : ℕ) (x : form (K:=K) (S:=S) k) (s : Fin (k+1) ↪o Fin d) :
    formCoordinates b (k+1) (frameExteriorD b k x) s =
       ∑ i, (-1:ℤ)^i.val • frameDerivative b (s i) (formCoordinates b k x (RelativeTopDeRham.omitDirection s i)) :=
  congrFun ((formCoordinates b (k+1)).apply_symm_apply _) s

/-- Coefficientwise differentiation provides an actual Lie action when a
lift commutes with the spatial derivatives of the chosen frame. -/
def LiftAction.ofCommuting (b : Module.Basis (Fin d) S Ω[S⁄K]) (P : Derivation R S S)
    (hp : ∀ i, Function.Commute P (frameDerivative b i)) : LiftAction b P where
  act := frameLie b P
  leibniz k a x := by
    apply (formCoordinates b k).injective
    funext s
    simp only [frameLie_coeff,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  closed k x := by
    apply (formCoordinates b (k+1)).injective
    funext s
    rw [frameLie_coeff,differential_coeff,differential_coeff,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, hp (s i), frameLie_coeff]
  empty f := by
    apply (formCoordinates b 0).injective
    funext s
    rw [frameLie_coeff,map_zero]
    have h : formCoordinates b 0 (exactWedge (K:=K) f) s = 1 := by
      simp only [exactWedge,formCoordinates,Module.Basis.equivFun_apply,Module.Basis.repr_reindex_apply,
        Equiv.symm_symm,exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,
        Matrix.det_isEmpty]
    rw [h, P.map_one_eq_zero]
    rfl

/-- Transport an actual lifted action along a change of parameter lift. -/
def LiftAction.change {b : Module.Basis (Fin d) S Ω[S⁄K]}
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    {P Q : Derivation R S S} (L : LiftAction b Q)
    (h : ∀ k : K, P (algebraMap K S k) = Q (algebraMap K S k)) : LiftAction b P where
  act k := L.act k + (cartanAll b (verticalDifference P Q h) k).toAddMonoidHom
  leibniz k a x := by
    change L.act k (a • x) + cartanAll b _ k (a • x) = P a • x + a • (L.act k x + cartanAll b _ k x)
    rw [L.leibniz,cartanAll_leibniz b hb,smul_add]
    change _ + ((P a-Q a) • x + _) = _
    rw [sub_smul (P a) (Q a) x]
    abel
  closed k x := by
    change _ + _ = frameExteriorD b k (_ + _)
    rw [map_add,L.closed]
    exact congrArg (_ + ·) (cartanAll_closed b hb _ k x)
  empty f := by
    change L.act 0 _ + cartanAll b _ 0 _ = 0
    have he := cartanAll_zero b hb (verticalDifference P Q h) 1 f
    simp only [one_smul, Derivation.map_one_eq_zero, zero_smul] at he
    rw [L.empty,he,add_zero]

/-- Any two actual Lie actions on a commuting chart differ by Cartan's
operator for the vertical difference, including on nondecomposable forms. -/
theorem lift_difference {b : Module.Basis (Fin d) S Ω[S⁄K]}
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    {P Q : Derivation R S S} (L : LiftAction b P) (M : LiftAction b Q)
    (h : ∀ k : K, P (algebraMap K S k) = Q (algebraMap K S k))
    (k : ℕ) (x : form (K:=K) (S:=S) k) :
    L.act k x - M.act k x = cartanAll b (verticalDifference P Q h) k x := by
  have e := DFunLike.congr_fun (L.unique hb (M.change hb h) k) x
  change L.act k x = M.act k x + cartanAll b _ k x at e
  rw [e]
  abel

/-- The primitive for the difference of the two local lifts is tangent
contraction, and so remains in the same logarithmic weight. -/
theorem lifts_agree_on_filtered_cohomology [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]
    {b : Module.Basis (Fin d) S Ω[S⁄K]}
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    {P Q : Derivation R S S} (L : LiftAction b P) (M : LiftAction b Q)
    (h : ∀ k : K, P (algebraMap K S k) = Q (algebraMap K S k)) (u : I → Sˣ)
    (hv : TangentToBoundary (A:=A) (verticalDifference P Q h) u)
    (n w : ℕ) (x : ⋀[S]^(n+1) Ω[S⁄K]) (hx : x ∈ weight (A:=A) u (n+1) w)
    (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y ∈ weight (A:=A) u n w, frameExteriorD b n y = L.act (n+1) x - M.act (n+1) x := by
  rw [lift_difference hb L M h]
  exact cartan_closed_weight b _ u hv n w x hx hc


section Polar
attribute [local instance 2000] Ring.toIntAlgebra
open RelativeTopDeRham RelativePeriodAlgebra
variable [Differential K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- The parameter connection on the actual affine polar exterior forms. -/
def polarLiftAction : LiftAction ((cotangentBasis B).reindex finSumFinEquiv)
    (parameterDerivative (polarPolynomial B)) :=
  LiftAction.ofCommuting _ _ fun i => by
    have h : frameDerivative ((cotangentBasis B).reindex finSumFinEquiv) i =
        fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i) := by
      apply Derivation.ext
      intro a
      change ((cotangentBasis B).reindex finSumFinEquiv).repr (D K (OpenRing B) a) i = _
      simpa only [Module.Basis.repr_reindex_apply, Module.Basis.coord_apply] using
        cotangent_coord_D B (finSumFinEquiv.symm i) a
    rw [h]
    exact parameter_fiber_commute _ _

end Polar

end
end BinomialPowerSums.LogBoundary
