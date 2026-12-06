import BinomialPowerSums.FaceCohomologyConnection
import BinomialPowerSums.FilteredCohomologyDevissage

/-! # Filtering the relative de Rham complex by face codimension

Keeping the columns of face degree at most p gives a quotient complex. Its
highest column is a subcomplex with the signed exterior derivative. Forgetting
this column is a projection onto the preceding truncation.
-/

namespace BinomialPowerSums.FaceStratumCech
open RelativeTopDeRham PeriodSubquotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- Truncation discards the first component of the outgoing total differential. -/
def truncatedD (p q : ℕ) : FaceDiag B p q →ₗ[K] FaceDiag B p (q+1) :=
  (LinearMap.snd K _ _).comp (faceLinearD B p q)

variable [Differential K] in
private theorem truncatedD_horizontal (p q : ℕ) : (faceDiagConnection B p q).Horizontal
    (faceDiagConnection B p (q+1)) (truncatedD B p q) :=
  fun x => congrArg Prod.snd (faceLinearD_horizontal B p q x)

private theorem truncatedD_inl (p q : ℕ) (x : Cochain B (p+1) q) :
    truncatedD B (p+1) q (x,0) = (faceV B (p+1) q x,0) := by
  change CechTotal.top _ (p+1) _ _ + faceD B p (q+1) 0 = _
  rw [map_zero, add_zero]
  rfl

private theorem truncatedD_snd (p q : ℕ) (x : FaceDiag B (p+1) q) :
    (truncatedD B (p+1) q x).2 = truncatedD B p (q+1) x.2 := by
  change (0 : FaceDiag B p (q+2)) + _ = _
  rw [zero_add]
  rfl

private theorem sign_twice (p : ℕ) (x : Cochain B p q) :
    (-1 : ℤ)^p • ((-1 : ℤ)^p • x) = x := by
  rw [← mul_smul, ← mul_pow]
  simp

private theorem signed_zero (p q : ℕ) (x : Cochain B p q) :
    faceV B p q x = 0 ↔ vert B p q x = 0 := by
  change ((-1 : ℤ)^p) • (vert B p q x) = 0 ↔ _
  constructor
  · intro h
    rw [← sign_twice B p (vert B p q x), h, smul_zero]
  · intro h
    rw [h, smul_zero]

private theorem full_squared (p q : ℕ) (x : FaceDiag B p q) :
    faceLinearD B (p+1) q (faceLinearD B p q x) = 0 := by
  refine CechTotal.d_squared (Cochain B) (fun i j => (δ B i j).toAddMonoidHom)
    (faceV B) (δ_squared B) ?_ ?_ p q x
  · intro i j a
    simp only [faceV, AddMonoidHom.zsmul_apply, map_zsmul]
    change (-1 : ℤ)^i • ((-1 : ℤ)^i • vert B i (j+1) (vert B i j a)) = 0
    rw [vert_squared, smul_zero, smul_zero]
  · intro i j a
    change (-1 : ℤ)^(i+1) • vert B (i+1) j (δ B i j a) + δ B i (j+1) ((-1 : ℤ)^i • vert B i j a) = 0
    rw [map_zsmul, δ_vert, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

private theorem truncatedD_full (p q : ℕ) (x : FaceDiag B p q) :
    truncatedD B (p+1) q (faceLinearD B p q x) = 0 :=
  congrArg Prod.snd (full_squared B p q x)

private theorem truncatedD_squared (p q : ℕ) (x : FaceDiag B p q) :
    truncatedD B p (q+1) (truncatedD B p q x) = 0 := by
  have h := congrArg Prod.snd (truncatedD_full B p q x)
  rw [truncatedD_snd] at h
  exact h

/-- Boundaries on the diagonal of the column truncation. In exterior
degree zero the preceding diagonal has one fewer column. -/
def truncatedBound : (p q : ℕ) → Submodule K (FaceDiag B p q)
  | p, q+1 => LinearMap.range (truncatedD B p q)
  | 0, 0 => ⊥
  | p+1, 0 => LinearMap.range (faceLinearD B p 0)

variable [Differential K] in
private theorem truncatedBound_stable : ∀ p q, (faceDiagConnection B p q).Stable (truncatedBound B p q)
  | 0, 0 => by intro x hx; rw [show x = 0 from hx, map_zero]; exact Submodule.zero_mem _
  | p+1, 0 => (faceLinearD_horizontal B p 0).range_stable
  | p, q+1 => (truncatedD_horizontal B p q).range_stable

private theorem truncatedBound_cycles : ∀ p q, truncatedBound B p q ≤ LinearMap.ker (truncatedD B p q)
  | 0, 0 => bot_le
  | p+1, 0 => by rintro _ ⟨x,rfl⟩; exact truncatedD_full B p 0 x
  | p, q+1 => by rintro _ ⟨x,rfl⟩; exact truncatedD_squared B p q x

variable [Differential K] in
/-- Cohomology connection on the quotient retaining columns zero through p. -/
def truncatedConnection (p q : ℕ) := CycleQuotient.connection (faceDiagConnection B p q)
  (LinearMap.ker (truncatedD B p q)) (truncatedBound B p q)
  (truncatedD_horizontal B p q).ker_stable (truncatedBound_stable B p q)

private def verticalBound (p : ℕ) : (q : ℕ) → Submodule K (Cochain B p q)
  | 0 => ⊥
  | q+1 => LinearMap.range (vert B p q)

variable [Differential K] in
private theorem verticalBound_stable (p : ℕ) :
    ∀ q, (cochainConnection B p q).Stable (verticalBound B p q)
  | 0 => by intro x hx; rw [show x = 0 from hx, map_zero]; exact Submodule.zero_mem _
  | q+1 => (vert_horizontal B p q).range_stable

variable [Differential K] in
/-- Cohomology in exterior degree q on a column of open face intersections. -/
def verticalConnection (p q : ℕ) := CycleQuotient.connection (cochainConnection B p q)
  (LinearMap.ker (vert B p q)) (verticalBound B p q) (vert_horizontal B p q).ker_stable
  (verticalBound_stable B p q)


private theorem truncatedBound_inl (p q : ℕ) (a : Cochain B (p+1) q) (ha : a ∈ verticalBound B (p+1) q) :
    (a, (0 : FaceDiag B p (q+1))) ∈ truncatedBound B (p+1) q := by
  cases q with
  | zero =>
    have he : a = 0 := ha
    rw [he]
    exact (truncatedBound B (p+1) 0).zero_mem
  | succ q =>
    obtain ⟨u,rfl⟩ := ha
    refine ⟨(((-1 : ℤ)^(p+1)) • u, 0), ?_⟩
    rw [truncatedD_inl]
    congr 1
    change ((-1 : ℤ)^(p+1)) • vert B (p+1) q (((-1 : ℤ)^(p+1)) • u) = _
    rw [map_zsmul, sign_twice]

private theorem truncatedBound_snd (p q : ℕ) :
    (truncatedBound B (p+1) q).map (LinearMap.snd K _ _) = truncatedBound B p (q+1) := by
  cases q with
  | zero =>
    change (faceLinearD B p 0).range.map _ = (truncatedD B p 0).range
    rw [← LinearMap.range_comp]
    rfl
  | succ q =>
    ext a
    constructor
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨b.2,(truncatedD_snd B p q b).symm⟩
    · rintro ⟨b,rfl⟩
      exact ⟨_,⟨((0 : Cochain B (p+1) q),b),rfl⟩,truncatedD_snd B p q (0,b)⟩

private theorem truncatedD_zero (q : ℕ) : truncatedD B 0 q = vert B 0 q := by
  ext x : 1
  change ((-1 : ℤ)^0) • vert B 0 q x = vert B 0 q x
  rw [pow_zero, one_smul]

variable [Differential K]
variable (P : DifferentialProperty K) (hP : SerreClosed P)
include hP

/-- Removing one column expresses the middle cohomology as an extension
of subquotients of the highest column and of the preceding truncation. -/
theorem truncatedConnection_step (p q : ℕ)
    (hcol : P (verticalConnection B (p+1) q)) (hprev : P (truncatedConnection B p (q+1))) :
    P (truncatedConnection B (p+1) q) := by
  apply CycleQuotient.serre_of_components (cochainConnection B (p+1) q) (faceDiagConnection B p (q+1))
    (LinearMap.ker (truncatedD B (p+1) q)) (truncatedBound B (p+1) q)
    (LinearMap.ker (vert B (p+1) q)) (verticalBound B (p+1) q)
    (LinearMap.ker (truncatedD B p (q+1))) (truncatedBound B p (q+1))
    (truncatedBound_cycles B (p+1) q) _ _ _ _ _ _ ?_ (truncatedBound_inl B p q)
    ?_ (truncatedBound_snd B p q) P hP hcol hprev
  · intro a
    change truncatedD B (p+1) q (a,0) = 0 ↔ vert B (p+1) q a = 0
    rw [truncatedD_inl]
    exact (show (faceV B (p+1) q a, (0 : FaceDiag B p (q+2))) = 0 ↔ faceV B (p+1) q a = 0 from
      ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h rfl⟩).trans (signed_zero B (p+1) q a)
  · intro a ha
    change truncatedD B p (q+1) a.2 = 0
    exact (truncatedD_snd B p q a).symm.trans (congrArg Prod.snd (show truncatedD B (p+1) q a = 0 from ha))

/-- Only the vertical cohomologies on the diagonal p+q=N are required
for a Serre property of the total cohomology in degree N. -/
theorem truncatedConnection_mem (p q : ℕ)
    (hc : ∀ i j, i+j = p+q → i ≤ p → P (verticalConnection B i j)) :
    P (truncatedConnection B p q) := by
  induction p generalizing q with
  | zero =>
    apply CycleQuotient.serre_of_le (cochainConnection B 0 q)
      (LinearMap.ker (truncatedD B 0 q)) (LinearMap.ker (vert B 0 q))
      (truncatedBound B 0 q) (verticalBound B 0 q) _ _ _ _ ?_ ?_ P hP (hc 0 q rfl le_rfl)
    · rw [truncatedD_zero]
    · cases q with
      | zero => rfl
      | succ q =>
        change (truncatedD B 0 q).range = (vert B 0 q).range
        rw [truncatedD_zero]
  | succ p ih =>
    apply truncatedConnection_step B P hP p q (hc _ _ rfl le_rfl)
    exact ih (q+1) (fun i j e hi => hc i j (by omega) (by omega))

/-- In the last diagonal the full total still has an outgoing horizontal
face differential. Its cohomology injects into that of the truncation. -/
theorem faceHConnection_mem_of_columns (n : ℕ)
    (hc : ∀ i j, i+j=n+1 → P (verticalConnection B i j)) : P (faceHConnection B n 0) := by
  apply CycleQuotient.serre_of_le (faceDiagConnection B (n+1) 0)
    (LinearMap.ker (faceLinearD B (n+1) 0)) (LinearMap.ker (truncatedD B (n+1) 0))
    (LinearMap.range (faceLinearD B n 0)) (truncatedBound B (n+1) 0)
    (faceLinearD_horizontal B (n+1) 0).ker_stable (truncatedD_horizontal B (n+1) 0).ker_stable
    (faceLinearD_horizontal B n 0).range_stable (truncatedBound_stable B (n+1) 0)
    ?_ rfl P hP (truncatedConnection_mem B P hP (n+1) 0 (fun i j h _ => hc i j h))
  intro a ha
  exact congrArg Prod.snd (show faceLinearD B (n+1) 0 a = 0 from ha)

end
end BinomialPowerSums.FaceStratumCech
