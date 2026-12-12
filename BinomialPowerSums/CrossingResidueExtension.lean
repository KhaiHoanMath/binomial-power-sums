import BinomialPowerSums.CrossingResidueInsertion

/-! # The normal extension modulo lower pole weight

Wedging by logarithmic factors gives an A-linear map to the actual weight
quotient. It is independent of regular summands in these factors. A change
of their order contributes the sign of the permutation. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {p q w : ℕ}

private def leftPerm (σ : Equiv.Perm (Fin p)) (q : ℕ) : Equiv.Perm (Fin (p+q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin q)))

private theorem leftPerm_sign (σ : Equiv.Perm (Fin p)) (q : ℕ) :
    Equiv.Perm.sign (leftPerm σ q) = Equiv.Perm.sign σ := by
  rw [leftPerm,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr,Equiv.Perm.sign_refl,mul_one]

private theorem append_perm {M : Type*} (a : Fin p → M) (b : Fin q → M) (σ : Equiv.Perm (Fin p)) :
    Fin.append (a ∘ σ) b = Fin.append a b ∘ leftPerm σ q := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [leftPerm,Equiv.permCongr_apply]
  | right i => simp [leftPerm,Equiv.permCongr_apply]

def classOf {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P Q : Submodule R M) : P →ₗ[R] moduleGrade P Q := (Q.comap P.subtype).mkQ

theorem classOf_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (x y : P) : classOf P Q x = classOf P Q y ↔ x.1-y.1 ∈ Q :=
  Submodule.Quotient.eq (Q.comap P.subtype)

variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]
variable (u : J → Sˣ) (a : Fin (w+1) → Ω[S⁄K]) (ha : ∀ i, a i ∈ logOne (A:=A) u)

/-- The normal-first extension class of an arbitrary regular form. -/
def normalClass (q : ℕ) : (⋀[A]^q Ω[A⁄K]) →ₗ[A] ExteriorGrade (K:=K) A u (w+1+q) w :=
  let P := weight (K:=K) (A:=A) u (w+1+q) (w+1)
  let Q := weight (K:=K) (A:=A) u (w+1+q) w
  (classOf P Q).comp ((normalWedge (A:=A) a q).codRestrict P (normalWedge_mem u a ha))

/-- Normalization is insensitive to adding regular differentials. -/
theorem normalClass_congr (b : Fin (w+1) → Ω[S⁄K]) (hb : ∀ i, b i ∈ logOne (A:=A) u)
    (h : ∀ i, b i - a i ∈ regularOne (A:=A)) (q : ℕ) :
    normalClass u b hb q = normalClass u a ha q := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply (classOf_eq _ _).mpr
  change normalWedge b q (exteriorPower.ιMulti A q v) - normalWedge a q (exteriorPower.ιMulti A q v) ∈
    weight (A:=A) u (w+1+q) w
  rw [normalWedge_wedge,normalWedge_wedge]
  let z := fun i => map K K A S (v i)
  have hJ : (initialSlots (w+1) q).card - 1 = w := by rw [initialSlots_card,Nat.add_sub_cancel]
  refine (show weight (A:=A) (K:=K) u (w+1+q) ((initialSlots (w+1) q).card - 1) ≤
    weight (A:=A) u (w+1+q) w from weight_mono _ _ hJ.le) ?_
  apply wedge_changes_mem_lower u (Fin.append a z) (Fin.append b z) (initialSlots (w+1) q)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [Fin.coe_castAddEmb,Fin.append_left]
    exact ha _
  · intro j hj
    induction j using Fin.addCases with
    | left i => exact (hj (castAdd_mem_initialSlots i)).elim
    | right i => rw [Fin.append_right]; exact CartierLogLocalization.map_form_regular _
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [Fin.coe_castAddEmb,Fin.append_left,Fin.append_left]
    exact h _
  · intro j hj
    induction j using Fin.addCases with
    | left i => exact (hj (castAdd_mem_initialSlots i)).elim
    | right i => rw [Fin.append_right,Fin.append_right]

/-- Permuting the normal factors multiplies their extension by the
orientation character. -/
theorem normalClass_perm (σ : Equiv.Perm (Fin (w+1))) (q : ℕ) :
    normalClass u (a ∘ σ) (fun i => ha (σ i)) q =
      (Equiv.Perm.sign σ : ℤ) • normalClass u a ha q := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  let P := weight (K:=K) (A:=A) u (w+1+q) (w+1)
  let Q := weight (K:=K) (A:=A) u (w+1+q) w
  let f := classOf P Q
  change f _ = (Equiv.Perm.sign σ : ℤ) • f _
  rw [← map_zsmul]
  apply congrArg f
  apply Subtype.ext
  change normalWedge (a ∘ σ) q (exteriorPower.ιMulti A q v) =
    (Equiv.Perm.sign σ : ℤ) • normalWedge a q (exteriorPower.ιMulti A q v)
  rw [normalWedge_wedge,normalWedge_wedge,append_perm,AlternatingMap.map_perm,leftPerm_sign]
  rfl

end
end BinomialPowerSums.CrossingResidue
