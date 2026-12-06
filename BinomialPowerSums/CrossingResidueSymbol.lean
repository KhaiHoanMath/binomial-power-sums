import BinomialPowerSums.CartierLogLocalization
import BinomialPowerSums.LogBoundaryPullback

/-! # Logarithmic residue symbols under changes of charts

An ordered sequence of p components and a regular q-form give a class
in the p-th graded term, represented by wedging their logarithmic derivatives
with the regular form. Changing the equations by arbitrary chart units
or restricting to another chart gives the same symbol on the overlap. -/
namespace BinomialPowerSums.LogBoundary.ResidueSymbol
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
noncomputable section
universe u v z
variable {K A S : Type u} {I : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {p q : ℕ}

private abbrev slots (p q : ℕ) := Finset.univ.map (Fin.castAddEmb q (n:=p))

private theorem right_of_outside (j : Fin (p+q)) (hj : j∉slots p q) :
    ∃ l : Fin q, Fin.natAdd p l=j := by
  induction j using Fin.addCases with
  | left j => exact (hj (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim
  | right j => exact ⟨j,rfl⟩

private abbrev entries (z : Fin p → Sˣ) (η : Fin q → Ω[A⁄K]) :=
  Fin.append (fun l => dlog (K:=K) (z l)) (fun j => KaehlerDifferential.map K K A S (η j))

/-- The logarithmic symbol of a chosen ordered tuple of boundary components.
The last q entries are restrictions of arbitrary ambient Kähler one-forms. -/
def symbol (v : I → Sˣ) (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) :
    ⋀[S]^(p+q) Ω[S⁄K] := exteriorPower.ιMulti S (p+q) (entries (v ∘ σ) η)

private theorem log_slot (v : I → Sˣ) (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) :
    ∀ l∈slots p q, entries (v ∘ σ) η l ∈ logOne (A:=A) v := by
  rintro _ h
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
  simp only [Fin.castAddEmb_apply,entries,Fin.append_left]
  exact (le_sup_right : Submodule.span A (Set.range (fun i => dlog (K:=K) (v i))) ≤ logOne (A:=A) v)
    (Submodule.subset_span ⟨σ j,rfl⟩)

private theorem regular_slot (z : Fin p → Sˣ) (η : Fin q → Ω[A⁄K]) :
    ∀ l∉slots p q, entries z η l ∈ regularOne (A:=A) := by
  intro l hl
  obtain ⟨j,rfl⟩ := right_of_outside l hl
  simp only [entries,Fin.append_right]
  exact CartierLogLocalization.map_form_regular _

theorem symbol_mem (v : I → Sˣ) (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) :
    symbol v σ η ∈ weight (A:=A) v (p+q) p :=
  Submodule.subset_span ⟨_,slots p q,by simp [slots],log_slot v σ η,regular_slot _ η,rfl⟩

/-- All independent rescalings of the component equations by ambient units
give the same symbol modulo the preceding weight. -/
theorem changed_equations (v : I → Sˣ) (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) (a : Fin p → Aˣ) :
    symbol (fun j => Units.map (algebraMap A S).toMonoidHom (a j) * v (σ j)) id η - symbol v σ η ∈
      weight (A:=A) v (p+q) (p-1) := by
  let z := fun j => Units.map (algebraMap A S).toMonoidHom (a j) * v (σ j)
  have h := wedge_changes_mem_lower (A:=A) v (entries (v ∘ σ) η) (entries z η)
    (slots p q) (log_slot v σ η) (regular_slot _ η) (by
      rintro _ hl
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hl
      simp only [Fin.castAddEmb_apply,entries,Fin.append_left]
      exact dlog_unit_change (a j) (v (σ j))) (by
      intro l hl
      obtain ⟨j,rfl⟩ := right_of_outside l hl
      simp only [entries,Fin.append_right])
  simpa only [symbol,Function.comp_id,z,slots,Finset.card_map,Finset.card_univ,Fintype.card_fin] using h

/-- A component which disappears from the boundary on a smaller chart has
a regular logarithmic derivative there. Its entire residue symbol vanishes
in the indicated graded term. -/
theorem regular_component (v : I → Sˣ) (σ : Fin p → I) (η : Fin q → Ω[A⁄K])
    (i : Fin p) (hi : dlog (K:=K) (v (σ i)) ∈ regularOne (A:=A)) :
    symbol v σ η ∈ weight (A:=A) v (p+q) (p-1) := by
  let l := Fin.castAdd q i
  have hl : l∈slots p q := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine Submodule.subset_span ⟨_,(slots p q).erase l,?_,?_,?_,rfl⟩
  · simp [Finset.card_erase_of_mem hl,slots]
  · intro j hj
    exact log_slot v σ η j (Finset.mem_erase.mp hj).2
  · intro j hj
    by_cases e : j=l
    · subst j
      change entries (v ∘ σ) η (Fin.castAdd q i) ∈ regularOne (A:=A)
      simp only [entries,Fin.append_left]
      exact hi
    · exact regular_slot _ η j (fun h => hj (Finset.mem_erase.mpr ⟨e,h⟩))

/-- Permuting the normal equations changes the symbol by the orientation
sign of the permutation, leaving its regular factors in their original order. -/
theorem permute (v : I → Sˣ) (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) (π : Equiv.Perm (Fin p)) :
    symbol v (σ ∘ π) η = Equiv.Perm.sign π • symbol v σ η := by
  let τ : Equiv.Perm (Fin (p+q)) := finSumFinEquiv.permCongr (Equiv.sumCongr π (Equiv.refl (Fin q)))
  have he : entries (v ∘ (σ ∘ π)) η = entries (v ∘ σ) η ∘ τ := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;>
      simp [entries,τ,Equiv.permCongr_apply]
  have hs : Equiv.Perm.sign τ = Equiv.Perm.sign π := by
    simp [τ,Equiv.Perm.sign_sumCongr]
  rw [symbol,symbol,he,AlternatingMap.map_perm,hs]

/-- Multiplying the residue symbol by a selected Cartier equation removes
one logarithmic factor. This is the coefficient relation for the closed
intersection. -/
theorem equation_smul (r : I → A) (v : I → Sˣ) (hr : ∀ i, algebraMap A S (r i)=(v i:S))
    (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) (i : Fin p) :
    r (σ i) • symbol v σ η ∈ weight (A:=A) v (p+q) (p-1) := by
  let l := Fin.castAdd q i
  let E := entries (v ∘ σ) η
  let c := algebraMap A S (r (σ i))
  let F := Function.update E l (c • E l)
  have hl : l∈slots p q := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hd : c • E l=D K S c := by
    change algebraMap A S (r (σ i)) • entries (v ∘ σ) η (Fin.castAdd q i) = _
    simp only [entries,Fin.append_left,Function.comp_apply,hr,dlog,← mul_smul,(v (σ i)).mul_inv,one_smul]
    exact congrArg (D K S) (hr (σ i)).symm
  have he : exteriorPower.ιMulti S (p+q) F = r (σ i) • symbol v σ η := by
    rw [show F = Function.update E l (c • E l) from rfl,AlternatingMap.map_update_smul,Function.update_eq_self]
    exact IsScalarTower.algebraMap_smul S (r (σ i)) _
  rw [← he]
  refine Submodule.subset_span ⟨F,(slots p q).erase l,?_,?_,?_,rfl⟩
  · simp [Finset.card_erase_of_mem hl,slots]
  · intro j hj
    change Function.update E l (c • E l) j ∈ logOne (A:=A) v
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    exact log_slot v σ η j (Finset.mem_erase.mp hj).2
  · intro j hj
    by_cases e : j=l
    · subst j
      change Function.update E l (c • E l) l ∈ regularOne (A:=A)
      rw [Function.update_self,hd]
      exact Submodule.subset_span ⟨r (σ i),rfl⟩
    · change Function.update E l (c • E l) j ∈ regularOne (A:=A)
      rw [Function.update_of_ne e]
      exact regular_slot _ η j (fun h => hj (Finset.mem_erase.mpr ⟨e,h⟩))

/-- Every coefficient in the ideal of the selected intersection acts as
zero on the corresponding symbol in the graded quotient. -/
theorem ideal_smul (r : I → A) (v : I → Sˣ) (hr : ∀ i, algebraMap A S (r i)=(v i:S))
    (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) (a : A) (ha : a∈Ideal.span (Set.range (r ∘ σ))) :
    a • symbol v σ η ∈ weight (A:=A) v (p+q) (p-1) := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact equation_smul r v hr σ η i
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_smul]; exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => rw [smul_eq_mul,mul_smul]; exact Submodule.smul_mem _ a hx

/-- The conormal relation: a regular entry equal to the differential of a
selected equation makes the exterior symbol itself vanish. -/
theorem conormal (r : I → A) (v : I → Sˣ) (hr : ∀ i, algebraMap A S (r i)=(v i:S))
    (σ : Fin p → I) (η : Fin q → Ω[A⁄K]) (i : Fin p) (j : Fin q) (hj : η j=D K A (r (σ i))) :
    symbol v σ η=0 := by
  let E := entries (v ∘ σ) η
  let l := Fin.castAdd q i
  let m := Fin.natAdd p j
  have hne : l≠m := by
    change Fin.castAdd q i ≠ Fin.natAdd p j
    intro h
    have e := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at e
    omega
  have he : E m=(v (σ i):S) • E l := by
    change entries (v ∘ σ) η (Fin.natAdd p j) = (v (σ i):S) • entries (v ∘ σ) η (Fin.castAdd q i)
    simp only [entries,Fin.append_left,Fin.append_right,Function.comp_apply,hj,map_D,hr,dlog,← mul_smul,(v (σ i)).mul_inv,one_smul]
  have hh : E=Function.update E m ((v (σ i):S) • E l) := by rw [← he,Function.update_eq_self]
  change exteriorPower.ιMulti S (p+q) E=0
  calc
    _ = exteriorPower.ιMulti S (p+q) (Function.update E m ((v (σ i):S) • E l)) := congrArg _ hh
    _ = (v (σ i):S) • exteriorPower.ιMulti S (p+q) (Function.update E m (E l)) := AlternatingMap.map_update_smul _ _ _ _ _
    _ = 0 := by
      rw [(exteriorPower.ιMulti S (p+q)).map_eq_zero_of_eq _ (i:=l) (j:=m)
        (by rw [Function.update_of_ne hne,Function.update_self]) hne,smul_zero]

section BaseChange
variable {B T : Type u} {J : Type z} [CommRing B] [CommRing T] [Algebra K B] [Algebra K T]
  [Algebra S T] [Algebra A B] [Algebra A T] [Algebra B T] [IsScalarTower K B T]
  [IsScalarTower K S T] [IsScalarTower K A B] [IsScalarTower A B T] [IsScalarTower A S T]

private theorem regular_square (z : Ω[A⁄K]) :
    KaehlerDifferential.map K K S T (KaehlerDifferential.map K K A S z) =
      KaehlerDifferential.map K K B T (KaehlerDifferential.map K K A B z) := by
  have h := (span_range_derivation K A).ge (show z∈⊤ from trivial)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    simp only [map_D,← IsScalarTower.algebraMap_apply]
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ _ ih => simp only [map_smul,LinearMap.map_smul_of_tower,ih]

/-- Pullback of the actual symbol agrees with the target symbol modulo
lower weight, whenever each selected equation pulls back to a unit multiple
of the corresponding equation. The list of components can vary by chart. -/
theorem pullback (v : I → Sˣ) (v' : J → Tˣ) (σ : Fin p → I) (τ : Fin p → J)
    (a : Fin p → Bˣ) (h : ∀ l, Units.map (algebraMap S T).toMonoidHom (v (σ l)) =
      Units.map (algebraMap B T).toMonoidHom (a l) * v' (τ l)) (η : Fin q → Ω[A⁄K]) :
    exteriorPullback K S T (p+q) (symbol v σ η) -
      symbol v' τ (fun j => KaehlerDifferential.map K K A B (η j)) ∈ weight (A:=B) v' (p+q) (p-1) := by
  let η' := fun j => KaehlerDifferential.map K K A B (η j)
  let z := fun l => Units.map (algebraMap B T).toMonoidHom (a l) * v' (τ l)
  have e : exteriorPullback K S T (p+q) (symbol v σ η) = symbol z id η' := by
    rw [symbol,exteriorPullback_wedge,symbol]
    apply congrArg (exteriorPower.ιMulti T (p+q))
    funext l
    induction l using Fin.addCases with
    | left l => simp only [entries,Fin.append_left,Function.comp_apply,id_eq,map_dlog,h,z]
    | right j => simpa only [entries,Fin.append_right] using regular_square (B:=B) (T:=T) (S:=S) (η j)
  rw [e]
  exact changed_equations v' τ η' a

end BaseChange
end
end BinomialPowerSums.LogBoundary.ResidueSymbol
