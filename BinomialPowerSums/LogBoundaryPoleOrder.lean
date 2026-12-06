import BinomialPowerSums.LogBoundaryLiftActions

/-! # Removing higher poles using a transverse logarithmic vector field

Let u be a boundary equation, invertible on the complement. Local
logarithmic numerators form an intrinsic lattice W. If V(u)=u and V
acts trivially on W/uW, Cartan's formula removes one pole at a time.
The construction takes place on the actual Kähler powers and does not
require the ring of the complement to be a Laurent polynomial algebra. -/

namespace BinomialPowerSums.LogBoundary.PoleOrder
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
variable {K A S I : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
variable {d : ℕ}

/-- Pole order at most m with respect to a chosen lattice of numerators. -/
def lattice (u : Sˣ) (m : ℕ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n)) :
    Submodule K (form (K:=K) (S:=S) n) :=
  W.map ((LinearMap.lsmul S _ ((↑u⁻¹ : S)^m)).restrictScalars K)

theorem mem_lattice (u : Sˣ) (m : ℕ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n)) (x) :
    x ∈ lattice u m W ↔ ∃ a ∈ W, (↑u⁻¹ : S)^m • a = x := Iff.rfl

theorem lattice_zero (u : Sˣ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n)) : lattice u 0 W = W := by
  ext x
  simp [mem_lattice]

private theorem derivative_inverse (V : Derivation K S S) (u : Sˣ) (hu : V (u:S) = u) :
    V (↑u⁻¹ : S) = -(↑u⁻¹ : S) := by
  rw [V.leibniz_of_mul_eq_one u.inv_mul,hu,smul_eq_mul,neg_mul,pow_two,mul_assoc,u.inv_mul,mul_one]

private theorem derivative_inverse_pow (V : Derivation K S S) (u : Sˣ) (hu : V (u:S) = u) (m : ℕ) :
    V ((↑u⁻¹ : S)^m) = -(m • (↑u⁻¹ : S)^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,V.leibniz,ih,derivative_inverse V u hu,smul_eq_mul,smul_eq_mul,
      nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ]
    ring

/-- On the m+1 pole-order quotient, the Lie derivative has eigenvalue
−(m+1). The only numerator hypothesis is divisibility of the Lie
derivative by u inside the same lattice. -/
theorem cartan_eigen_mod_lower (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : Sˣ) (hu : V (u:S) = u) (n m : ℕ)
    (W : Submodule K (form (K:=K) (S:=S) n))
    (hW : ∀ a ∈ W, ∃ z ∈ W, cartanAll b V n a = (u:S) • z)
    (x : form (K:=K) (S:=S) n) (hx : x ∈ lattice u (m+1) W) :
    cartanAll b V n x + (m+1) • x ∈ lattice u m W := by
  obtain ⟨a,ha,rfl⟩ := (mem_lattice ..).mp hx
  obtain ⟨z,hz,he⟩ := hW a ha
  apply (mem_lattice ..).mpr
  refine ⟨z,hz,?_⟩
  have hcancel : (↑u⁻¹:S)^(m+1) • ((u:S) • z) = (↑u⁻¹:S)^m • z := by
    rw [← mul_smul,pow_succ,mul_assoc,u.inv_mul,mul_one]
  have hneg : (-((m+1) • (↑u⁻¹:S)^(m+1))) • a = -((m+1) • ((↑u⁻¹:S)^(m+1) • a)) := by
    exact (neg_smul (((m+1) • (↑u⁻¹:S)^(m+1)):S) a).trans
      (congrArg Neg.neg (smul_assoc (m+1) ((↑u⁻¹:S)^(m+1)) a))
  rw [cartanAll_leibniz b hb,he,derivative_inverse_pow V u hu,hneg,hcancel]
  abel

/-- Tangent contraction preserves pole order because it is linear over S
and preserves the logarithmic numerator lattice. -/
theorem contraction_lattice (V : Derivation K S S) (v : I → Sˣ)
    (hv : TangentToBoundary (A:=A) V v) (u : Sˣ) (n w m : ℕ)
    (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ lattice u m (weightSpace (A:=A) v (n+1) w)) :
    contraction V n x ∈ lattice u m (weightSpace (A:=A) v n w) := by
  obtain ⟨a,ha,rfl⟩ := (mem_lattice ..).mp hx
  exact (mem_lattice ..).mpr ⟨contraction V n a,contraction_weight V v hv n w ha,(map_smul _ _ _).symm⟩

/-- An actual cocycle modulo order m admits a representative with one
less pole. The allowed pole order of the homotopy is m+1. -/
theorem lower_pole [CharZero K] (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v)
    (u : Sˣ) (hu : V (u:S) = u) (n w m : ℕ)
    (hW : ∀ a ∈ weight (A:=A) v (n+1) w, ∃ z ∈ weight (A:=A) v (n+1) w, cartanAll b V (n+1) a = (u:S) • z)
    (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ lattice u (m+1) (weightSpace (A:=A) v (n+1) w))
    (hc : frameExteriorD b (n+1) x ∈ lattice u m (weightSpace (A:=A) v (n+2) w)) :
    ∃ y ∈ lattice u (m+1) (weightSpace (A:=A) v n w),
      x - frameExteriorD b n y ∈ lattice u m (weightSpace (A:=A) v (n+1) w) := by
  let P := lattice u m (weightSpace (A:=A) (K:=K) v (n+1) w)
  let j := ((m+1 : ℕ):K)
  have hj : j ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h := cartan_eigen_mod_lower b hb V u hu (n+1) m _ hW x hx
  have ht := P.sub_mem h (contraction_lattice V v hv u (n+1) w m _ hc)
  change (frameExteriorD b n (contraction V n x) + contraction V (n+1) (frameExteriorD b (n+1) x) +
    (m+1) • x) - _ ∈ P at ht
  have hq : frameExteriorD b n (contraction V n x) + (m+1) • x ∈ P := by
    convert ht using 1
    abel
  have hs := P.smul_mem j⁻¹ hq
  have hcast : (m+1) • x = j • x := (Nat.cast_smul_eq_nsmul K (m+1) x).symm
  rw [smul_add,hcast,smul_smul,inv_mul_cancel₀ hj,one_smul] at hs
  refine ⟨-(j⁻¹ • contraction V n x),Submodule.neg_mem _ (Submodule.smul_mem _ _ (contraction_lattice V v hv u n w (m+1) x hx)),?_⟩
  rw [map_neg,map_smul,sub_neg_eq_add,add_comm x]
  exact hs

/-- In characteristic zero every closed form of finite pole order is
cohomologous to a form in the logarithmic numerator lattice. -/
theorem logarithmic_representative [CharZero K] (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v)
    (u : Sˣ) (hu : V (u:S) = u) (n w : ℕ)
    (hW : ∀ a ∈ weight (A:=A) v (n+1) w, ∃ z ∈ weight (A:=A) v (n+1) w, cartanAll b V (n+1) a = (u:S) • z)
    (m : ℕ) (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ lattice u m (weightSpace (A:=A) v (n+1) w))
    (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y ∈ weight (A:=A) v (n+1) w, frameExteriorD b (n+1) y = 0 ∧ ∃ z, frameExteriorD b n z = x-y := by
  induction m generalizing x with
  | zero =>
    rw [lattice_zero] at hx
    exact ⟨x,hx,hc,0,by simp⟩
  | succ m ih =>
    obtain ⟨z,_,hz⟩ := lower_pole b hb V v hv u hu n w m hW x hx (by rw [hc]; exact Submodule.zero_mem _)
    have hc' : frameExteriorD b (n+1) (x - frameExteriorD b n z) = 0 := by
      have hsq : frameExteriorD b (n+1) (frameExteriorD b n z) = 0 := torusExteriorD_squared b hb 0 n z
      rw [map_sub,hc,hsq,sub_zero]
    obtain ⟨y,hy,hdy,t,ht⟩ := ih (x-frameExteriorD b n z) hz hc'
    refine ⟨y,hy,hdy,t+z,?_⟩
    rw [map_add,ht]
    abel

private theorem cartan_eq_frameLie (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (hV : ∀ i, Function.Commute V (frameDerivative b i))
    (n : ℕ) (x : form (K:=K) (S:=S) n) : cartanAll b V n x = frameLie b V n x := by
  let F := LiftAction.ofCommuting b V hV
  let Z := LiftAction.ofCommuting b (0:Derivation K S S) (fun i x => (map_zero _).symm)
  have h : ∀ z : K, V (algebraMap K S z) = (0:Derivation K S S) (algebraMap K S z) := V.map_algebraMap
  have hv : verticalDifference V (0:Derivation K S S) h = V := by
    apply Derivation.ext
    intro a
    change V a - 0 = V a
    exact sub_zero _
  have hz : frameLie b (0:Derivation K S S) n x = 0 := by
    apply (formCoordinates b n).injective
    funext s
    rw [frameLie_coeff,map_zero]
    rfl
  have he := lift_difference hb F Z h n x
  change frameLie b V n x - frameLie b (0:Derivation K S S) n x = cartanAll b _ n x at he
  rw [hv,hz,sub_zero] at he
  exact he.symm

omit [Algebra K A] [IsScalarTower K A S] in
/-- In a commuting logarithmic coframe the numerator condition follows
from divisibility of V(a) for regular functions a on the chart. The
coframe need not arise from a product decomposition of either ring. -/
theorem numerator_divisible_of_coframe (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (hV : ∀ i, Function.Commute V (frameDerivative b i))
    (u : Sˣ) (hA : ∀ a : A, ∃ c : A, V (algebraMap A S a) = (u:S) * algebraMap A S c)
    (n : ℕ) (W : Submodule K (form (K:=K) (S:=S) n))
    (hW : ∀ x, x ∈ W ↔ ∀ s, ∃ a : A, algebraMap A S a = formCoordinates b n x s)
    (x : form (K:=K) (S:=S) n) (hx : x ∈ W) :
    ∃ z ∈ W, cartanAll b V n x = (u:S) • z := by
  choose a ha using (hW x).mp hx
  choose c hc using fun s => hA (a s)
  let z := (formCoordinates b n).symm (fun s => algebraMap A S (c s))
  have hz (s) : formCoordinates b n z s = algebraMap A S (c s) := congrFun ((formCoordinates b n).apply_symm_apply _) s
  refine ⟨z,(hW z).mpr (fun s => ⟨c s,(hz s).symm⟩),?_⟩
  apply (formCoordinates b n).injective
  funext s
  rw [cartan_eq_frameLie b hb V hV,frameLie_coeff,← ha s,hc s,map_smul,Pi.smul_apply,hz,smul_eq_mul]

/-- A logarithmic form satisfies every larger pole bound, as the
boundary equation is a regular function on the chart. -/
theorem logarithmic_mem_lattice (v : I → Sˣ) (u : Sˣ) (p : A) (hp : algebraMap A S p = (u:S))
    (n w m : ℕ) (x : form (K:=K) (S:=S) n) (hx : x ∈ weight (A:=A) v n w) :
    x ∈ lattice u m (weightSpace (K:=K) (A:=A) v n w) := by
  apply (mem_lattice ..).mpr
  refine ⟨p^m • x,(weight (A:=A) v n w).smul_mem (p^m) hx,?_⟩
  rw [← IsScalarTower.algebraMap_smul S (p^m),map_pow,hp,← mul_smul,← mul_pow,u.inv_mul,one_pow,one_smul]

/-- If a logarithmic form is exact in the meromorphic complex, its
positive-degree primitive can be made logarithmic while preserving its
exterior derivative. -/
theorem logarithmic_primitive [CharZero K] (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v)
    (u : Sˣ) (hu : V (u:S) = u) (p : A) (hp : algebraMap A S p = (u:S)) (n w : ℕ)
    (hW : ∀ a ∈ weight (A:=A) v (n+1) w, ∃ z ∈ weight (A:=A) v (n+1) w, cartanAll b V (n+1) a = (u:S) • z)
    (m : ℕ) (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ lattice u m (weightSpace (A:=A) v (n+1) w))
    (hc : frameExteriorD b (n+1) x ∈ weight (A:=A) v (n+2) w) :
    ∃ y ∈ weight (A:=A) v (n+1) w, frameExteriorD b (n+1) y = frameExteriorD b (n+1) x := by
  induction m generalizing x with
  | zero => rw [lattice_zero] at hx; exact ⟨x,hx,rfl⟩
  | succ m ih =>
    obtain ⟨z,_,hz⟩ := lower_pole b hb V v hv u hu n w m hW x hx (logarithmic_mem_lattice v u p hp _ _ _ _ hc)
    have hd : frameExteriorD b (n+1) (x-frameExteriorD b n z) = frameExteriorD b (n+1) x := by
      have hsq : frameExteriorD b (n+1) (frameExteriorD b n z) = 0 := torusExteriorD_squared b hb 0 n z
      rw [map_sub,hsq,sub_zero]
    obtain ⟨t,ht,he⟩ := ih _ hz (hd ▸ hc)
    exact ⟨t,ht,he.trans hd⟩

omit [Algebra K A] [IsScalarTower K A S] in
/-- A principal open has finite pole order on every exterior form in a
finite logarithmic coframe, by a common denominator for its coordinates. -/
theorem finite_pole_order (p : A) [IsLocalization.Away p S]
    (u : Sˣ) (hp : algebraMap A S p = (u:S))
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (n : ℕ) (W : Submodule K (form (K:=K) (S:=S) n))
    (hW : ∀ x, (∀ s, ∃ a : A, algebraMap A S a = formCoordinates b n x s) → x ∈ W)
    (x : form (K:=K) (S:=S) n) : ∃ m : ℕ, x ∈ lattice u m W := by
  let _ := Fintype.ofFinite (Fin n ↪o Fin d)
  let f := formCoordinates b n x
  choose k a ha using fun s => IsLocalization.Away.surj p (f s)
  let m := ∑ s, k s
  have h (s) : k s ≤ m := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ s)
  refine ⟨m,(mem_lattice ..).mpr ⟨(u:S)^m • x,hW _ ?_,?_⟩⟩
  · intro s
    refine ⟨a s * p^(m-k s),?_⟩
    calc
      algebraMap A S (a s * p^(m-k s)) = f s * (u:S)^(k s) * (u:S)^(m-k s) := by rw [map_mul,map_pow,← ha s,hp]
      _ = ((u:S)^(m-k s)*(u:S)^(k s)) * f s := by ring
      _ = (u:S)^m * f s := by rw [← pow_add,Nat.sub_add_cancel (h s)]
      _ = formCoordinates b n ((u:S)^m • x) s := by rw [map_smul]; rfl
  · rw [← mul_smul,← mul_pow,u.inv_mul,one_pow,one_smul]

/-- The pole comparison on the complement of a principal divisor,
expressed without a product presentation for the ambient algebra.
The assumptions specify a closed logarithmic coframe and its transverse
Euler vector field. -/
theorem chart_logarithmic_representative [CharZero K] (p : A) [IsLocalization.Away p S]
    (u : Sˣ) (hp : algebraMap A S p = (u:S))
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (hV : ∀ i, Function.Commute V (frameDerivative b i)) (hu : V (u:S) = u)
    (hA : ∀ a : A, ∃ c : A, V (algebraMap A S a) = (u:S) * algebraMap A S c)
    (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v) (n w : ℕ)
    (hW : ∀ x, x ∈ weight (A:=A) v (n+1) w ↔ ∀ s, ∃ a : A, algebraMap A S a = formCoordinates b (n+1) x s)
    (x : form (K:=K) (S:=S) (n+1)) (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y ∈ weight (A:=A) v (n+1) w, frameExteriorD b (n+1) y = 0 ∧ ∃ z, frameExteriorD b n z = x-y := by
  obtain ⟨m,hm⟩ := finite_pole_order p u hp b (n+1) (weightSpace (A:=A) v (n+1) w) (fun z => (hW z).mpr) x
  exact logarithmic_representative b hb V v hv u hu n w (fun a ha =>
    numerator_divisible_of_coframe b hb V hV u hA (n+1) (weightSpace (K:=K) (A:=A) v (n+1) w) hW a ha) m x hm hc

/-- With the same chart data, a primitive of positive degree on the
complement may be replaced by a logarithmic primitive if its exterior
derivative is logarithmic. -/
theorem chart_logarithmic_primitive [CharZero K] (p : A) [IsLocalization.Away p S]
    (u : Sˣ) (hp : algebraMap A S p = (u:S))
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (hV : ∀ i, Function.Commute V (frameDerivative b i)) (hu : V (u:S) = u)
    (hA : ∀ a : A, ∃ c : A, V (algebraMap A S a) = (u:S) * algebraMap A S c)
    (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v) (n w : ℕ)
    (hW : ∀ x, x ∈ weight (A:=A) v (n+1) w ↔ ∀ s, ∃ a : A, algebraMap A S a = formCoordinates b (n+1) x s)
    (x : form (K:=K) (S:=S) (n+1)) (hc : frameExteriorD b (n+1) x ∈ weight (A:=A) v (n+2) w) :
    ∃ y ∈ weight (A:=A) v (n+1) w, frameExteriorD b (n+1) y = frameExteriorD b (n+1) x := by
  obtain ⟨m,hm⟩ := finite_pole_order p u hp b (n+1) (weightSpace (A:=A) v (n+1) w) (fun z => (hW z).mpr) x
  exact logarithmic_primitive b hb V v hv u hu p hp n w (fun a ha =>
    numerator_divisible_of_coframe b hb V hV u hA (n+1) (weightSpace (K:=K) (A:=A) v (n+1) w) hW a ha) m x hm hc

/-- A function whose differential already has order at most m cannot
have a genuine pole of order m+1. This is the bottom-degree Cartan formula. -/
theorem lower_pole_function [CharZero K] (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v)
    (u : Sˣ) (hu : V (u:S) = u) (w m : ℕ)
    (hW : ∀ a ∈ weight (A:=A) v 0 w, ∃ z ∈ weight (A:=A) v 0 w, cartanAll b V 0 a = (u:S) • z)
    (x : form (K:=K) (S:=S) 0) (hx : x ∈ lattice u (m+1) (weightSpace (A:=A) v 0 w))
    (hc : frameExteriorD b 0 x ∈ lattice u m (weightSpace (A:=A) v 1 w)) :
    x ∈ lattice u m (weightSpace (A:=A) v 0 w) := by
  let P := lattice u m (weightSpace (A:=A) (K:=K) v 0 w)
  let j := ((m+1 : ℕ):K)
  have hj : j ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h := cartan_eigen_mod_lower b hb V u hu 0 m _ hW x hx
  have ht := P.sub_mem h (contraction_lattice V v hv u 0 w m _ hc)
  change (contraction V 0 (frameExteriorD b 0 x) + (m+1) • x) - contraction V 0 (frameExteriorD b 0 x) ∈ P at ht
  rw [add_sub_cancel_left] at ht
  have hs := P.smul_mem j⁻¹ ht
  have hcast : (m+1) • x = j • x := (Nat.cast_smul_eq_nsmul K (m+1) x).symm
  rw [hcast,smul_smul,inv_mul_cancel₀ hj,one_smul] at hs
  exact hs

/-- A function on the principal open whose differential is logarithmic is
itself in the degree-zero logarithmic lattice. In particular closed
functions and primitives of exact logarithmic one-forms extend. -/
theorem chart_logarithmic_function [CharZero K] (p : A) [IsLocalization.Away p S]
    (u : Sˣ) (hp : algebraMap A S p = (u:S))
    (b : Module.Basis (Fin d) S Ω[S⁄K]) (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (hV : ∀ i, Function.Commute V (frameDerivative b i)) (hu : V (u:S) = u)
    (hA : ∀ a : A, ∃ c : A, V (algebraMap A S a) = (u:S) * algebraMap A S c)
    (v : I → Sˣ) (hv : TangentToBoundary (A:=A) V v) (w : ℕ)
    (hW : ∀ x, x ∈ weight (A:=A) v 0 w ↔ ∀ s, ∃ a : A, algebraMap A S a = formCoordinates b 0 x s)
    (x : form (K:=K) (S:=S) 0) (hc : frameExteriorD b 0 x ∈ weight (A:=A) v 1 w) :
    x ∈ weight (A:=A) v 0 w := by
  obtain ⟨m,hm⟩ := finite_pole_order p u hp b 0 (weightSpace (A:=A) v 0 w) (fun z => (hW z).mpr) x
  induction m with
  | zero => rw [lattice_zero] at hm; exact hm
  | succ m ih =>
    apply ih
    exact lower_pole_function b hb V v hv u hu w m (fun a ha =>
      numerator_divisible_of_coframe b hb V hV u hA 0 (weightSpace (K:=K) (A:=A) v 0 w) hW a ha) x hm
      (logarithmic_mem_lattice v u p hp _ _ _ _ hc)

end
end BinomialPowerSums.LogBoundary.PoleOrder
