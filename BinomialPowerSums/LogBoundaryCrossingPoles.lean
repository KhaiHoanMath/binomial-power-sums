import BinomialPowerSums.LogBoundaryPoleOrder
import BinomialPowerSums.LogBoundaryCohomology

/-! # Removing poles in successive normal directions

Commuting transverse logarithmic coordinates are handled one at a time.
The other Laurent denominators are units on the complement and are
annihilated by the normal field used for the current reduction. Thus
each Cartan correction preserves every previously imposed pole bound. -/

namespace BinomialPowerSums.LogBoundary.PoleOrder
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
variable {K S J : Type*} [Field K] [CommRing S] [Algebra K S] {d : ℕ}

/-- Multiply every member of a numerator lattice by the same denominator factor. -/
def scaled (g : Sˣ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n)) :
    Submodule K (form (K:=K) (S:=S) n) :=
  W.map ((LinearMap.lsmul S _ (g:S)).restrictScalars K)

private theorem scaled_mem (g : Sˣ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n)) (x) :
    x ∈ scaled g W ↔ ∃ a ∈ W, (g:S) • a = x := Iff.rfl

private theorem scaled_one {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n)) : scaled 1 W = W := by
  ext x
  simp [scaled_mem]

private theorem scaled_lattice (u g : Sˣ) (m : ℕ) {n : ℕ}
    (W : Submodule K (form (K:=K) (S:=S) n)) :
    scaled (u⁻¹^m*g) W = lattice u m (scaled g W) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (mem_lattice ..).mpr ⟨(g:S) • a,(scaled_mem ..).mpr ⟨a,ha,rfl⟩,by
      change _ = ((↑(u⁻¹^m*g):S)) • a
      rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_smul]⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact (scaled_mem ..).mpr ⟨a,ha,by
      change (↑(u⁻¹^m*g):S) • a = (↑u⁻¹:S)^m • ((g:S) • a)
      rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_smul]⟩

/-- The product of the prescribed inverse coordinate powers. -/
def denominator (u : J → Sˣ) (m : J → ℕ) : List J → Sˣ
  | [] => 1
  | j::js => (u j)⁻¹^(m j) * denominator u m js

private theorem field_denominator (V : Derivation K S S) (u : J → Sˣ) (m : J → ℕ)
    (js : List J) (hV : ∀ j∈js, V (u j:S) = 0) : V (denominator u m js:S) = 0 := by
  induction js with
  | nil => exact V.map_one_eq_zero
  | cons j js ih =>
    have h : V (↑(u j)⁻¹:S) = 0 := by
      rw [V.leibniz_of_mul_eq_one (u j).inv_mul,hV j (by simp),smul_zero]
    change V (↑((u j)⁻¹^(m j) * denominator u m js):S) = 0
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,V.leibniz,V.leibniz_pow,h,
      ih (fun i hi => hV i (by simp [hi])),smul_zero,add_zero]

private theorem scaled_divisible (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u g : Sˣ) (hg : V (g:S) = 0) (n : ℕ)
    (W : Submodule K (form (K:=K) (S:=S) n))
    (hw : ∀ a∈W, ∃ z∈W, cartanAll b V n a = (u:S) • z) :
    ∀ a ∈ scaled g W, ∃ z ∈ scaled g W, cartanAll b V n a = (u:S) • z := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨z,hz,he⟩ := hw a ha
  refine ⟨(g:S) • z,(scaled_mem ..).mpr ⟨z,hz,rfl⟩,?_⟩
  change cartanAll b V n ((g:S) • a) = _
  rw [cartanAll_leibniz b hb,hg,zero_smul,zero_add,he,smul_comm (g:S) (u:S)]

variable [CharZero K]

private theorem raw_representative (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : Sˣ) (hu : V (u:S) = u) (n : ℕ)
    (W : Submodule K (form (K:=K) (S:=S) (n+1)))
    (hw : ∀ a∈W, ∃ z∈W, cartanAll b V (n+1) a = (u:S) • z)
    (m : ℕ) (x : form (K:=K) (S:=S) (n+1)) (hx : x ∈ lattice u m W) (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y∈W, frameExteriorD b (n+1) y = 0 ∧ ∃ z, frameExteriorD b n z = x-y := by
  induction m generalizing x with
  | zero => rw [lattice_zero] at hx; exact ⟨x,hx,hc,0,by simp⟩
  | succ m ih =>
    let j := ((m+1 : ℕ):K)
    have hj : j ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h := cartan_eigen_mod_lower b hb V u hu (n+1) m W hw x hx
    change (frameExteriorD b n (contraction V n x) + contraction V (n+1) (frameExteriorD b (n+1) x) +
      (m+1) • x) ∈ _ at h
    rw [hc,map_zero,add_zero] at h
    have hs := (lattice u m W).smul_mem j⁻¹ h
    have hcast : (m+1) • x = j • x := (Nat.cast_smul_eq_nsmul K (m+1) x).symm
    rw [smul_add,hcast,smul_smul,inv_mul_cancel₀ hj,one_smul] at hs
    let a := j⁻¹ • contraction V n x
    have ha : frameExteriorD b n a + x ∈ lattice u m W := by
      change frameExteriorD b n (j⁻¹ • contraction V n x) + x ∈ _
      rwa [map_smul]
    have hda : frameExteriorD b (n+1) (frameExteriorD b n a + x) = 0 := by
      rw [map_add,show frameExteriorD b (n+1) (frameExteriorD b n a) = 0 from torusExteriorD_squared b hb 0 n a,hc,add_zero]
    obtain ⟨y,hy,hdy,z,hz⟩ := ih _ ha hda
    refine ⟨y,hy,hdy,z-a,?_⟩
    rw [map_sub,hz]
    abel

/-- On a possibly nonsplit crossing, a closed form with finitely many
specified poles is cohomologous to a logarithmic numerator. Each
transverse normal field may be chosen separately. -/
theorem crossing_representative (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : J → Sˣ) (V : J → Derivation K S S)
    (hdiag : ∀ i, V i (u i:S) = u i) (hoff : ∀ i j, i≠j → V i (u j:S) = 0)
    (n : ℕ) (W : Submodule K (form (K:=K) (S:=S) (n+1)))
    (hw : ∀ i a, a∈W → ∃ z∈W, cartanAll b (V i) (n+1) a = (u i:S) • z)
    (m : J → ℕ) (ids : List J) (hn : ids.Nodup) (x : form (K:=K) (S:=S) (n+1))
    (hx : x∈scaled (denominator u m ids) W) (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y∈W, frameExteriorD b (n+1) y = 0 ∧ ∃ z, frameExteriorD b n z = x-y := by
  induction ids generalizing x with
  | nil =>
    change x ∈ scaled 1 W at hx
    rw [scaled_one] at hx
    exact ⟨x,hx,hc,0,by simp⟩
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    let g := denominator u m is
    have hg : V i (g:S) = 0 := field_denominator (V i) u m is (fun j hj => hoff i j (fun e => hi (e ▸ hj)))
    change x∈scaled ((u i)⁻¹^(m i)*g) W at hx
    rw [scaled_lattice] at hx
    obtain ⟨y,hy,hd,a,ha⟩ := raw_representative b hb (V i) (u i) (hdiag i) n (scaled g W)
      (scaled_divisible b hb (V i) (u i) g hg (n+1) W (hw i)) (m i) x hx hc
    obtain ⟨z,hz,hc',v,hv⟩ := ih ht y hy hd
    refine ⟨z,hz,hc',a+v,?_⟩
    rw [map_add,ha,hv]
    abel

/-- Product equation defining the joint open. -/
def productEquation (u : J → Sˣ) : List J → Sˣ
  | [] => 1
  | j::js => u j * productEquation u js

private theorem denominator_constant (u : J → Sˣ) (k : ℕ) (ids : List J) :
    denominator u (fun _ => k) ids = (productEquation u ids)⁻¹^k := by
  induction ids with
  | nil => simp [denominator,productEquation]
  | cons i is ih => simp [denominator,productEquation,ih,mul_pow,mul_comm]

omit [CharZero K] in
private theorem scaled_pow (u : Sˣ) (m : ℕ) {n : ℕ}
    (W : Submodule K (form (K:=K) (S:=S) n)) : scaled (u⁻¹^m) W = lattice u m W := by
  ext x
  rw [scaled_mem,mem_lattice,Units.val_pow_eq_pow_val]

/-- On a principal open defined by the product of the boundary
equations, regularity of logarithmic-frame coefficients supplies the
initial common pole bound. No factorization of the ring as a product
of Laurent polynomial algebras is required. -/
theorem affine_crossing_representative {A : Type*} [CommRing A] [Algebra K A]
    [Algebra A S] [IsScalarTower K A S] (p : A) [IsLocalization.Away p S]
    (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : J → Sˣ) (V : J → Derivation K S S) (ids : List J) (hn : ids.Nodup)
    (hp : algebraMap A S p = (productEquation u ids:S))
    (hdiag : ∀ i, V i (u i:S) = u i) (hoff : ∀ i j, i≠j → V i (u j:S) = 0)
    (hcomm : ∀ i a, Function.Commute (V i) (frameDerivative b a))
    (hA : ∀ i (a : A), ∃ c : A, V i (algebraMap A S a)=(u i:S)*algebraMap A S c)
    (n w : ℕ) (hW : ∀ x, x ∈ weight (A:=A) u (n+1) w ↔
      ∀ s, ∃ a:A, algebraMap A S a = formCoordinates b (n+1) x s)
    (x : form (K:=K) (S:=S) (n+1)) (hc : frameExteriorD b (n+1) x = 0) :
    ∃ y∈weight (A:=A) u (n+1) w, frameExteriorD b (n+1) y = 0 ∧ ∃ z, frameExteriorD b n z = x-y := by
  let W := weightSpace (K:=K) (A:=A) u (n+1) w
  obtain ⟨m,hm⟩ := finite_pole_order p (productEquation u ids) hp b (n+1) W (fun a => (hW a).mpr) x
  have hx : x∈scaled (denominator u (fun _ => m) ids) W := by
    rwa [denominator_constant,scaled_pow]
  exact crossing_representative b hb u V hdiag hoff n W (fun i =>
    numerator_divisible_of_coframe b hb (V i) (hcomm i) (u i) (hA i) (n+1) W hW)
    (fun _ => m) ids hn x hx hc


omit [CharZero K] in
private theorem scaled_stable (q g : Sˣ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n))
    (h : ∀ x∈W, (q:S) • x∈W) (x) (hx : x∈scaled g W) : (q:S) • x∈scaled g W := by
  obtain ⟨a,ha,rfl⟩ := (scaled_mem ..).mp hx
  exact (scaled_mem ..).mpr ⟨(q:S) • a,h a ha,smul_comm _ _ _⟩

omit [CharZero K] in
private theorem stable_lattice (u : Sˣ) {n : ℕ} (W : Submodule K (form (K:=K) (S:=S) n))
    (h : ∀ x∈W, (u:S) • x∈W) (m : ℕ) : W ≤ lattice u m W := by
  intro x hx
  have hw : (u:S)^m • x∈W := by
    induction m with
    | zero => simpa only [pow_zero,one_smul] using hx
    | succ m ih => simpa only [pow_succ',mul_smul] using h _ ih
  exact (mem_lattice ..).mpr ⟨(u:S)^m • x,hw,by rw [← mul_smul,← mul_pow,u.inv_mul,one_pow,one_smul]⟩

omit [CharZero K] in
private theorem scaled_contains (u : J → Sˣ) (m : J → ℕ) (js : List J) {n : ℕ}
    (W : Submodule K (form (K:=K) (S:=S) n)) (h : ∀ i x, x∈W → (u i:S) • x∈W) :
    W ≤ scaled (denominator u m js) W := by
  induction js with
  | nil => change W ≤ scaled 1 W; rw [scaled_one]
  | cons i is ih =>
    change W ≤ scaled ((u i)⁻¹^(m i)*denominator u m is) W
    rw [scaled_lattice]
    exact ih.trans (stable_lattice _ _ (scaled_stable _ _ _ (h i)) _)

omit [CharZero K] in
private theorem contraction_scaled (V : Derivation K S S) (g : Sˣ) (n : ℕ)
    (P : Submodule K (form (K:=K) (S:=S) n)) (Q : Submodule K (form (K:=K) (S:=S) (n+1)))
    (h : ∀ a∈Q, contraction V n a∈P) (x) (hx : x∈scaled g Q) : contraction V n x∈scaled g P := by
  obtain ⟨a,ha,rfl⟩ := (scaled_mem ..).mp hx
  exact (scaled_mem ..).mpr ⟨_,h a ha,(map_smul _ _ _).symm⟩

omit [CharZero K] in
private theorem contraction_bounded (V : Derivation K S S) (u : Sˣ) (k n : ℕ)
    (P : Submodule K (form (K:=K) (S:=S) n)) (Q : Submodule K (form (K:=K) (S:=S) (n+1)))
    (h : ∀ a∈Q, contraction V n a∈P) (x) (hx : x∈lattice u k Q) : contraction V n x∈lattice u k P := by
  obtain ⟨a,ha,rfl⟩ := (mem_lattice ..).mp hx
  exact (mem_lattice ..).mpr ⟨_,h a ha,(map_smul _ _ _).symm⟩

private theorem raw_primitive (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : Sˣ) (hu : V (u:S) = u) (n : ℕ)
    (P : Submodule K (form (K:=K) (S:=S) (n+1))) (Q : Submodule K (form (K:=K) (S:=S) (n+2)))
    (hw : ∀ a∈P, ∃ z∈P, cartanAll b V (n+1) a = (u:S) • z)
    (hcon : ∀ a∈Q, contraction V (n+1) a∈P)
    (m : ℕ) (x : form (K:=K) (S:=S) (n+1)) (hx : x∈lattice u m P)
    (hc : ∀ k, frameExteriorD b (n+1) x∈lattice u k Q) :
    ∃ y∈P, frameExteriorD b (n+1) y = frameExteriorD b (n+1) x := by
  induction m generalizing x with
  | zero => rw [lattice_zero] at hx; exact ⟨x,hx,rfl⟩
  | succ m ih =>
    let j := ((m+1 : ℕ):K)
    have hj : j ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h := cartan_eigen_mod_lower b hb V u hu (n+1) m P hw x hx
    have ht := (lattice u m P).sub_mem h (contraction_bounded V u m (n+1) P Q hcon _ (hc m))
    change (frameExteriorD b n (contraction V n x) + contraction V (n+1) (frameExteriorD b (n+1) x) +
      (m+1) • x) - _ ∈ _ at ht
    have hq : frameExteriorD b n (contraction V n x)+(m+1) • x ∈ lattice u m P := by
      convert ht using 1
      abel
    have hs := (lattice u m P).smul_mem j⁻¹ hq
    have hcast : (m+1) • x = j • x := (Nat.cast_smul_eq_nsmul K (m+1) x).symm
    rw [smul_add,hcast,smul_smul,inv_mul_cancel₀ hj,one_smul] at hs
    let a := j⁻¹ • contraction V n x
    have ha : frameExteriorD b n a + x ∈ lattice u m P := by
      change frameExteriorD b n (j⁻¹ • contraction V n x) + x ∈ _
      rwa [map_smul]
    have hd : frameExteriorD b (n+1) (frameExteriorD b n a + x) = frameExteriorD b (n+1) x := by
      rw [map_add,show frameExteriorD b (n+1) (frameExteriorD b n a) = 0 from torusExteriorD_squared b hb 0 n a,zero_add]
    have hq' (k : ℕ) : frameExteriorD b (n+1) (frameExteriorD b n a + x)∈lattice u k Q := by
      rw [hd]
      exact hc k
    obtain ⟨y,hy,he⟩ := ih (frameExteriorD b n a + x) ha hq'
    exact ⟨y,hy,he.trans hd⟩

/-- If a differential has logarithmic numerators, any meromorphic
primitive of positive degree with a finite vector of pole bounds may
be replaced by a logarithmic primitive. -/
theorem crossing_primitive (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : J → Sˣ) (V : J → Derivation K S S)
    (hdiag : ∀ i, V i (u i:S) = u i) (hoff : ∀ i j, i≠j → V i (u j:S) = 0)
    (n : ℕ) (P : Submodule K (form (K:=K) (S:=S) (n+1))) (Q : Submodule K (form (K:=K) (S:=S) (n+2)))
    (hw : ∀ i a, a∈P → ∃ z∈P, cartanAll b (V i) (n+1) a = (u i:S) • z)
    (hcon : ∀ i a, a∈Q → contraction (V i) (n+1) a∈P)
    (hreg : ∀ i a, a∈Q → (u i:S) • a∈Q)
    (m : J → ℕ) (ids : List J) (hn : ids.Nodup) (x : form (K:=K) (S:=S) (n+1))
    (hx : x∈scaled (denominator u m ids) P) (hc : frameExteriorD b (n+1) x∈Q) :
    ∃ y∈P, frameExteriorD b (n+1) y = frameExteriorD b (n+1) x := by
  induction ids generalizing x with
  | nil =>
    change x∈scaled 1 P at hx
    rw [scaled_one] at hx
    exact ⟨x,hx,rfl⟩
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    let g := denominator u m is
    have hg : V i (g:S) = 0 := field_denominator (V i) u m is (fun j hj => hoff i j (fun e => hi (e ▸ hj)))
    change x∈scaled ((u i)⁻¹^(m i)*g) P at hx
    rw [scaled_lattice] at hx
    have hd (k : ℕ) : frameExteriorD b (n+1) x∈lattice (u i) k (scaled g Q) :=
      stable_lattice _ _ (scaled_stable _ _ _ (hreg i)) k (scaled_contains u m is Q hreg hc)
    obtain ⟨y,hy,he⟩ := raw_primitive b hb (V i) (u i) (hdiag i) n (scaled g P) (scaled g Q)
      (scaled_divisible b hb (V i) (u i) g hg (n+1) P (hw i))
      (contraction_scaled (V i) g (n+1) P Q (hcon i)) (m i) x hx hd
    obtain ⟨z,hz,hz'⟩ := ih ht y hy (he ▸ hc)
    exact ⟨z,hz,hz'.trans he⟩


private theorem raw_function (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (V : Derivation K S S) (u : Sˣ) (hu : V (u:S) = u)
    (P : Submodule K (form (K:=K) (S:=S) 0)) (Q : Submodule K (form (K:=K) (S:=S) 1))
    (hw : ∀ a∈P, ∃ z∈P, cartanAll b V 0 a = (u:S) • z)
    (hcon : ∀ a∈Q, contraction V 0 a∈P) (m : ℕ) (x : form (K:=K) (S:=S) 0) (hx : x∈lattice u m P)
    (hc : ∀ k, frameExteriorD b 0 x∈lattice u k Q) : x∈P := by
  induction m with
  | zero => rw [lattice_zero] at hx; exact hx
  | succ m ih =>
    apply ih
    let j := ((m+1 : ℕ):K)
    have hj : j ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h := cartan_eigen_mod_lower b hb V u hu 0 m P hw x hx
    have ht := (lattice u m P).sub_mem h (contraction_bounded V u m 0 P Q hcon _ (hc m))
    change (contraction V 0 (frameExteriorD b 0 x) + (m+1) • x)-contraction V 0 (frameExteriorD b 0 x)∈_ at ht
    rw [add_sub_cancel_left] at ht
    have hs := (lattice u m P).smul_mem j⁻¹ ht
    have hcast : (m+1) • x = j • x := (Nat.cast_smul_eq_nsmul K (m+1) x).symm
    rwa [hcast,smul_smul,inv_mul_cancel₀ hj,one_smul] at hs

/-- On a crossing, a function of finite pole order whose differential
is logarithmic already lies in the logarithmic numerator lattice. -/
theorem crossing_function (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : J → Sˣ) (V : J → Derivation K S S)
    (hdiag : ∀ i, V i (u i:S) = u i) (hoff : ∀ i j, i≠j → V i (u j:S) = 0)
    (P : Submodule K (form (K:=K) (S:=S) 0)) (Q : Submodule K (form (K:=K) (S:=S) 1))
    (hw : ∀ i a, a∈P → ∃ z∈P, cartanAll b (V i) 0 a = (u i:S) • z)
    (hcon : ∀ i a, a∈Q → contraction (V i) 0 a∈P)
    (hreg : ∀ i a, a∈Q → (u i:S) • a∈Q) (m : J → ℕ) (ids : List J) (hn : ids.Nodup)
    (x : form (K:=K) (S:=S) 0) (hx : x∈scaled (denominator u m ids) P) (hc : frameExteriorD b 0 x∈Q) : x∈P := by
  induction ids with
  | nil => change x∈scaled 1 P at hx; rw [scaled_one] at hx; exact hx
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    let g := denominator u m is
    have hg : V i (g:S) = 0 := field_denominator (V i) u m is (fun j hj => hoff i j (fun e => hi (e ▸ hj)))
    change x∈scaled ((u i)⁻¹^(m i)*g) P at hx
    rw [scaled_lattice] at hx
    apply ih ht
    apply raw_function b hb (V i) (u i) (hdiag i) (scaled g P) (scaled g Q)
      (scaled_divisible b hb (V i) (u i) g hg 0 P (hw i))
      (contraction_scaled (V i) g 0 P Q (hcon i)) (m i) x hx
    exact fun k => stable_lattice _ _ (scaled_stable _ _ _ (hreg i)) k (scaled_contains u m is Q hreg hc)

section Affine
variable {A : Type*} [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]
variable (u : J → Sˣ) (regular : J → A) (hregular : ∀ i, algebraMap A S (regular i) = (u i:S))
include hregular
omit [CharZero K] in
private theorem regular_smul_weight (i : J) (n w : ℕ) (a : form (K:=K) (S:=S) n) (ha : a∈weight (A:=A) u n w) :
    (u i:S) • a∈weight (A:=A) u n w := by
  rw [← hregular,IsScalarTower.algebraMap_smul]
  exact (weight (A:=A) u n w).smul_mem _ ha

variable (p : A) [IsLocalization.Away p S] (b : Module.Basis (Fin d) S Ω[S⁄K])
variable (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
variable (V : J → Derivation K S S) (ids : List J) (hn : ids.Nodup) (hp : algebraMap A S p = (productEquation u ids:S))
variable (hdiag : ∀ i, V i (u i:S) = u i) (hoff : ∀ i j, i≠j → V i (u j:S) = 0)
variable (hcomm : ∀ i a, Function.Commute (V i) (frameDerivative b a))
variable (hA : ∀ i (a : A), ∃ c : A, V i (algebraMap A S a) = (u i:S)*algebraMap A S c)
variable (hv : ∀ i, TangentToBoundary (A:=A) (V i) u) (w : ℕ)
variable (hW : ∀ n x, x ∈ weight (A:=A) u n w ↔ ∀ s, ∃ a:A, algebraMap A S a = formCoordinates b n x s)
include hb hn hp hdiag hoff hcomm hA hv hW hregular

/-- Over the principal open cut out by the product of the equations,
every primitive of positive degree of a logarithmic form may be
replaced by a logarithmic primitive. -/
theorem affine_crossing_primitive (n : ℕ) (x : form (K:=K) (S:=S) (n+1))
    (hc : frameExteriorD b (n+1) x ∈ weight (A:=A) u (n+2) w) :
    ∃ y∈weight (A:=A) u (n+1) w, frameExteriorD b (n+1) y = frameExteriorD b (n+1) x := by
  let W := weightSpace (K:=K) (A:=A) u (n+1) w
  obtain ⟨m,hm⟩ := finite_pole_order p (productEquation u ids) hp b (n+1) W (fun a => (hW _ a).mpr) x
  have hx : x∈scaled (denominator u (fun _ => m) ids) W := by rwa [denominator_constant,scaled_pow]
  exact crossing_primitive b hb u V hdiag hoff n W (weightSpace (K:=K) (A:=A) u (n+2) w) (fun i =>
    numerator_divisible_of_coframe b hb (V i) (hcomm i) (u i) (hA i) (n+1) W (hW _))
    (fun i _ ha => contraction_weight (V i) u (hv i) (n+1) w ha)
    (fun i a ha => regular_smul_weight u regular hregular i _ _ a ha) _ ids hn x hx hc

/-- Regularity of degree-zero primitives on the entire joint open. -/
theorem affine_crossing_function (x : form (K:=K) (S:=S) 0) (hc : frameExteriorD b 0 x ∈ weight (A:=A) u 1 w) :
    x∈weight (A:=A) u 0 w := by
  let W := weightSpace (K:=K) (A:=A) u 0 w
  obtain ⟨m,hm⟩ := finite_pole_order p (productEquation u ids) hp b 0 W (fun a => (hW _ a).mpr) x
  have hx : x∈scaled (denominator u (fun _ => m) ids) W := by rwa [denominator_constant,scaled_pow]
  exact crossing_function b hb u V hdiag hoff W (weightSpace (K:=K) (A:=A) u 1 w) (fun i =>
    numerator_divisible_of_coframe b hb (V i) (hcomm i) (u i) (hA i) 0 W (hW _))
    (fun i _ ha => contraction_weight (V i) u (hv i) 0 w ha)
    (fun i a ha => regular_smul_weight u regular hregular i _ _ a ha) _ ids hn x hx hc


/-- Inclusion of the intrinsic logarithmic lattice induces de Rham
comparison in every positive degree on a joint principal open with
commuting transverse normal fields. -/
def affine_crossing_comparison (n : ℕ) :
    subcomplexCohom (frameExteriorD b n) (frameExteriorD b (n+1))
      (weightSpace (A:=A) u n w) (weightSpace (A:=A) u (n+1) w) ≃ₗ[K]
      FaceStratumCech.LinearCohom (frameExteriorD b n) (frameExteriorD b (n+1)) := by
  apply inclusionCohomEquiv
  · exact affine_crossing_representative p b hb u V ids hn hp hdiag hoff hcomm hA n w (hW _)
  · intro x hx _ z hz
    cases n with
    | zero =>
      exact ⟨z,affine_crossing_function u regular hregular p b hb V ids hn hp hdiag hoff hcomm hA hv w hW z
        (hz.symm ▸ hx),hz⟩
    | succ n =>
      obtain ⟨a,ha,he⟩ := affine_crossing_primitive u regular hregular p b hb V ids hn hp hdiag hoff hcomm hA hv w hW n z
        (hz.symm ▸ hx)
      exact ⟨a,ha,he.trans hz⟩

end Affine

end
end BinomialPowerSums.LogBoundary.PoleOrder
