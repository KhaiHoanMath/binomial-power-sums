import BinomialPowerSums.FaceComparisonTotal

/-! # Cohomology of the closed-face Čech total

The augmented diagonal consists of an ordinary face-total cochain and a
shifted relative form. In these coordinates its differential is the ordinary
mapping-cone differential. This decomposition turns exactness of the
augmented total into the comparison on cohomology.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

abbrev FaceDiag (n q : ℕ) := CechTotal.Diagonal (Cochain B) n q
/-- The vertically signed de Rham differential on an ordinary face column. -/
abbrev faceV (p q : ℕ) : Cochain B p q →+ Cochain B p (q+1) :=
  ((-1 : ℤ)^p) • (vert B p q).toAddMonoidHom

/-- The ordinary differential on finite diagonals of the closed-face bicomplex. -/
def faceD (n q : ℕ) : FaceDiag B n q →+ FaceDiag B (n+1) q :=
  CechTotal.d (Cochain B) (fun p q => (δ B p q).toAddMonoidHom) (faceV B) n q

private abbrev cmpD := CechTotal.d (AugColumn B) (augH B) (signedAugV B)

/-- The relative exterior degree at the end of a finite diagonal. -/
def lastDegree : ℕ → ℕ → ℕ
  | 0,q => q
  | n+1,q => lastDegree n (q+1)

theorem lastDegree_eq (n q : ℕ) : lastDegree n q = q+n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [lastDegree,ih]; omega

private abbrev Last (n q : ℕ) := AffineRelativeForms B (lastDegree n q)

/-- The relative exterior differential at the end of the diagonal. -/
def lastD : (n q : ℕ) → Last B n q →ₗ[K] Last B (n+1) q
  | 0,q => affineRelativeD B q
  | n+1,q => lastD n (q+1)

/-- Include the relative form in the ambient summand of the ordinary closed-face total. -/
def includeLast : (n q : ℕ) → Last B n q →+ FaceDiag B n q
  | 0,q => (relativeToZero B q).toAddMonoidHom
  | n+1,q => (0 : Last B n (q+1) →+ Cochain B (n+1) q).prod (includeLast n (q+1))

/-- Split off the relative component at the end of the augmented diagonal. -/
def splitAug : (n q : ℕ) → CechTotal.Diagonal (AugColumn B) (n+1) q ≃+
    FaceDiag B n q × Last B (n+1) q
  | 0,_ => AddEquiv.refl _
  | n+1,q => ((AddEquiv.refl (Cochain B (n+1) q)).prodCongr (splitAug n (q+1))).trans
      AddEquiv.prodAssoc.symm

private theorem split_top (n q : ℕ) (a : Cochain B n q) :
    splitAug B n q (CechTotal.top (AugColumn B) (n+1) q a) =
      (CechTotal.top (Cochain B) n q a,0) := by
  cases n with
  | zero => rfl
  | succ n =>
    change ((a,(splitAug B n (q+1) 0).1),(splitAug B n (q+1) 0).2) = ((a,0),0)
    rw [map_zero]
    rfl

private theorem signedAugV_relative (q : ℕ) (a : AffineRelativeForms B q) :
    signedAugV B 0 q a = -(affineRelativeD B q a) := by
  change ((-1 : ℤ)^(0+1)) • affineRelativeD B q a = _
  simp

private theorem signedAugV_face (p q : ℕ) (a : Cochain B p q) :
    signedAugV B (p+1) q a = faceV B p q a := by
  change ((-1 : ℤ)^(p+1+1)) • vert B p q a = ((-1 : ℤ)^p) • vert B p q a
  simp only [pow_succ,mul_neg_one,neg_neg]

/-- In split coordinates the cross term of the augmented differential is
inclusion of the relative form into the face total. -/
theorem splitAug_d (n q : ℕ) (x : CechTotal.Diagonal (AugColumn B) (n+1) q) :
    splitAug B (n+1) q (cmpD B (n+1) q x) =
      (faceD B n q (splitAug B n q x).1 + includeLast B (n+1) q (splitAug B n q x).2,
        -(lastD B (n+1) q (splitAug B n q x).2)) := by
  induction n generalizing q with
  | zero =>
    obtain ⟨a,b⟩ := x
    apply Prod.ext
    · apply Prod.ext
      · exact (add_zero _).symm
      · exact congrArg (fun y : Cochain B 0 (q+1) => y + relativeToZero B (q+1) b)
          (signedAugV_face B 0 q a)
    · exact (zero_add _).trans (signedAugV_relative B (q+1) b)
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    let y := CechTotal.top (AugColumn B) (n+2) (q+1) (signedAugV B (n+2) q a) +
      cmpD B (n+1) (q+1) x
    change ((δ B (n+1) q a,(splitAug B (n+1) (q+1) y).1),
      (splitAug B (n+1) (q+1) y).2) = _
    have hy : splitAug B (n+1) (q+1) y =
        (CechTotal.top (Cochain B) (n+1) (q+1) (faceV B (n+1) q a),0) +
        (faceD B n (q+1) (splitAug B n (q+1) x).1 +
          includeLast B (n+1) (q+1) (splitAug B n (q+1) x).2,
            -(lastD B (n+1) (q+1) (splitAug B n (q+1) x).2)) := by
      rw [show y = _ from rfl,map_add,split_top,ih,signedAugV_face]
    rw [hy]
    exact Prod.ext (Prod.ext (add_zero _).symm (add_assoc _ _ _).symm) (zero_add _)

theorem faceD_includeLast (n q : ℕ) (a : Last B n q) :
    faceD B n q (includeLast B n q a) = includeLast B (n+1) q (lastD B n q a) := by
  induction n generalizing q with
  | zero =>
    apply Prod.ext
    · exact (mem_relative_iff_δ_ambient_eq_zero B a.val).mp a.property
    · change ((-1 : ℤ)^0) • vert B 0 q (relativeToZero B q a) = _
      rw [pow_zero,one_smul]
      exact vert_relativeToZero B q a
  | succ n ih =>
    change (δ B (n+1) q 0,CechTotal.top _ (n+1) (q+1) (faceV B (n+1) q 0) +
      faceD B n (q+1) (includeLast B n (q+1) a)) = (0,_)
    rw [map_zero,map_zero,map_zero,zero_add,ih (q+1) a]
    rfl

private def augLast : (n q : ℕ) → CechTotal.Diagonal (AugColumn B) n q →+ Last B n q
  | 0,_ => AddMonoidHom.id _
  | n+1,q => (AddMonoidHom.snd ..).comp (splitAug B n q).toAddMonoidHom

private theorem augLast_d (n q : ℕ) (x : CechTotal.Diagonal (AugColumn B) n q) :
    augLast B (n+1) q (cmpD B n q x) = -(lastD B n q (augLast B n q x)) := by
  cases n with
  | zero => exact signedAugV_relative B q x
  | succ n => exact congrArg Prod.snd (splitAug_d B n q x)

/-- A total cocycle has a cohomologous relative representative, with explicit
coboundary and relative cocycle witnesses. -/
theorem faceD_relative_representative (n q : ℕ) (z : FaceDiag B (n+1) q)
    (hz : faceD B (n+1) q z = 0) :
    ∃ a : Last B (n+1) q, lastD B (n+1) q a = 0 ∧
      ∃ b : FaceDiag B n q, faceD B n q b + includeLast B (n+1) q a = z := by
  let x := (splitAug B (n+1) q).symm (z,0)
  have hclosed : cmpD B (n+2) q x = 0 := by
    apply (splitAug B (n+2) q).injective
    rw [splitAug_d]
    simp [x,hz]
  obtain ⟨y,hy⟩ := closedFace_augmented_total_exact B (n+1) q x hclosed
  have e := congrArg (splitAug B (n+1) q) hy
  rw [splitAug_d] at e
  change (_,_) = (splitAug B (n+1) q) ((splitAug B (n+1) q).symm (z,0)) at e
  rw [AddEquiv.apply_symm_apply] at e
  exact ⟨_,neg_eq_zero.mp (congrArg Prod.snd e),_,congrArg Prod.fst e⟩

/-- If a relative cocycle is a coboundary in the closed-face total, it has
a primitive in the relative complex itself. -/
theorem faceD_reflects_boundary (n q : ℕ) (a : Last B (n+1) q) (ha : lastD B (n+1) q a = 0)
    (b : FaceDiag B n q) (hb : faceD B n q b = includeLast B (n+1) q a) :
    ∃ u : Last B n q, lastD B n q u = a := by
  let x := (splitAug B n q).symm (-b,a)
  have hclosed : cmpD B (n+1) q x = 0 := by
    apply (splitAug B (n+1) q).injective
    rw [splitAug_d]
    simp [x,hb,ha]
  obtain ⟨y,hy⟩ := closedFace_augmented_total_exact B n q x hclosed
  have e := congrArg (augLast B (n+1) q) hy
  rw [augLast_d] at e
  change _ = ((splitAug B n q) ((splitAug B n q).symm (-b,a))).2 at e
  rw [AddEquiv.apply_symm_apply] at e
  exact ⟨-(augLast B n q y), by rw [map_neg]; exact e⟩

@[instance_reducible] private def faceDiagModule : (n q : ℕ) → Module K (FaceDiag B n q)
  | 0,q => inferInstanceAs (Module K (Cochain B 0 q))
  | n+1,q => by
    letI := faceDiagModule n (q+1)
    exact inferInstanceAs (Module K (Cochain B (n+1) q × FaceDiag B n (q+1)))

scoped instance (n q : ℕ) : Module K (FaceDiag B n q) := faceDiagModule B n q

private theorem iso_top_smul (n q : ℕ) (z : K) (a : Cochain B n q) :
    CechTotal.top (Cochain B) n q (z • a) = z • CechTotal.top (Cochain B) n q a := by
  cases n with
  | zero => rfl
  | succ n =>
    change (z • a, (0 : FaceDiag B n (q+1))) = (z • a, z • 0)
    exact congrArg (fun y : FaceDiag B n (q+1) => (z • a,y)) ((faceDiagModule B n (q+1)).smul_zero z).symm

private theorem faceV_smul (n q : ℕ) (z : K) (a : Cochain B n q) :
    faceV B n q (z • a) = z • faceV B n q a := by
  change ((-1 : ℤ)^n) • vert B n q (z • a) = z • (((-1 : ℤ)^n) • vert B n q a)
  rw [map_smul,smul_comm]

private theorem faceD_smul (n q : ℕ) (z : K) (a : FaceDiag B n q) :
    faceD B n q (z • a) = z • faceD B n q a := by
  induction n generalizing q with
  | zero => exact Prod.ext ((δ B 0 q).map_smul z a) (faceV_smul B 0 q z a)
  | succ n ih =>
    obtain ⟨v,y⟩ := a
    apply Prod.ext ((δ B (n+1) q).map_smul z v)
    change CechTotal.top _ _ _ (faceV B (n+1) q (z • v)) + faceD B n (q+1) (z • y) =
      z • (CechTotal.top _ _ _ (faceV B (n+1) q v) + faceD B n (q+1) y)
    rw [faceV_smul,iso_top_smul,ih,smul_add]

def faceLinearD (n q : ℕ) : FaceDiag B n q →ₗ[K] FaceDiag B (n+1) q :=
  { faceD B n q with map_smul' := faceD_smul B n q }

private theorem includeLast_smul (n q : ℕ) (z : K) (a : Last B n q) :
    includeLast B n q (z • a) = z • includeLast B n q a := by
  induction n generalizing q with
  | zero => exact (relativeToZero B q).map_smul z a
  | succ n ih =>
    change ((0 : Cochain B (n+1) q), includeLast B n (q+1) (z • a)) =
      (z • 0,z • includeLast B n (q+1) a)
    exact Prod.ext (smul_zero z).symm (ih (q+1) a)

def includeLastLinear (n q : ℕ) : Last B n q →ₗ[K] FaceDiag B n q :=
  { includeLast B n q with map_smul' := includeLast_smul B n q }

/-- The linear map on cocycles induced by the last-summand inclusion. -/
def cycleInclusion (n q : ℕ) :
    LinearMap.ker (lastD B n q) →ₗ[K] LinearMap.ker (faceLinearD B n q) :=
  ((includeLastLinear B n q).comp (LinearMap.ker (lastD B n q)).subtype).codRestrict _ fun a => by
    change faceD B n q (includeLast B n q a.1) = 0
    rw [faceD_includeLast, show lastD B n q a.1 = 0 from a.2, map_zero]

end
end BinomialPowerSums.FaceStratumCech
