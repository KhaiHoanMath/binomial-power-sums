import BinomialPowerSums.KatzAbsoluteCocycle

/-!
# Additive maps on cochains representing the class map

Over ℚ a linear projection onto the space of cycles exists. Extending
the quotient map this way lets us compare additive operators on
cochains. Every identity on cycles is independent of the projection.
-/

namespace BinomialPowerSums.KatzAbsolute

open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable (M : CochainComplex (ModuleCat.{0} ℚ) ℤ) (q : ℤ)

private theorem retract :
    ∃ r : M.X q →ₗ[ℚ] M.cycles q, r.comp (M.iCycles q).hom = LinearMap.id :=
  (M.iCycles q).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    ((ModuleCat.mono_iff_injective _).mp inferInstance))

def quotient : M.X q →ₗ[ℚ] M.homology q :=
  (M.homologyπ q).hom.comp (retract M q).choose

theorem quotient_i (x : M.cycles q) :
    quotient M q (M.iCycles q x) = M.homologyπ q x :=
  congrArg (M.homologyπ q).hom (LinearMap.congr_fun (retract M q).choose_spec x)

theorem quotient_d (i : ℤ) (x : M.X i) : quotient M q (M.d i q x) = 0 := by
  rw [← M.toCycles_i i q,ConcreteCategory.comp_apply,quotient_i,
    ← ConcreteCategory.comp_apply,M.toCycles_comp_homologyπ]
  rfl

theorem cycle_lift {x : M.X q} (hx : M.d q (q+1) x = 0) :
    ∃ z : M.cycles q, M.iCycles q z = x :=
  ⟨(cyclesIso M q).hom ⟨x,hx⟩, cyclesIso_i M q ⟨x,hx⟩⟩

theorem cycle_closed (x : M.cycles q) : M.d q (q+1) (M.iCycles q x) = 0 := by
  rw [← ConcreteCategory.comp_apply,M.iCycles_d]
  rfl

theorem representative (v : M.homology q) :
    ∃ x, M.d q (q+1) x = 0 ∧ quotient M q x = v := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (M.homologyπ q)).mp inferInstance v
  exact ⟨_,cycle_closed M q z,quotient_i M q z⟩

theorem quotient_map (f : M ⟶ M) {x : M.X q} (hx : M.d q (q+1) x = 0) :
    quotient M q (f.f q x) = HomologicalComplex.homologyMap f q (quotient M q x) := by
  obtain ⟨z,rfl⟩ := cycle_lift M q hx
  rw [quotient_i,← ConcreteCategory.comp_apply,← HomologicalComplex.cyclesMap_i,
    ConcreteCategory.comp_apply,quotient_i,← ConcreteCategory.comp_apply,
    ← HomologicalComplex.homologyπ_naturality]
  rfl

end
end BinomialPowerSums.KatzAbsolute
