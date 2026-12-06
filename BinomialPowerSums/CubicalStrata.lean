import BinomialPowerSums.CubicalCompactification

/-! # Simultaneous coordinate faces in the projective cube

A compatible choice of endpoints cuts out a smooth proper closed subscheme.
Its functor of points is given by the specified coordinate equations, so the
construction also computes their scheme-theoretic intersection.
-/

namespace BinomialPowerSums.ProjectiveCube
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RelativeTopDeRham ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "line" => ambient Unit k
local notation "lineMap" => structureMap (Option Unit) k

private structure Factor (v : Option Bool) where
  X : Scheme
  p : X ⟶ S
  i : X ⟶ line
  smooth : Smooth p
  proper : IsProper p
  closed : IsClosedImmersion i
  over : i ≫ lineMap = p
  factors : ∀ {T : Scheme} (a : T ⟶ line), (∃ h, h ≫ i = a) ↔
    ∀ b, v = some b → a = a ≫ lineMap ≫ endpoint k b

private def factor : (v : Option Bool) → Factor k v
  | none => ⟨line, lineMap, 𝟙 _, inferInstance, inferInstance, inferInstance, by simp,
      fun a ↦ ⟨by simp, fun _ ↦ ⟨a, by simp⟩⟩⟩
  | some b => ⟨S, 𝟙 _, endpoint k b, inferInstance, inferInstance, inferInstance, endpoint_over k b,
      fun a ↦ ⟨by
        rintro ⟨h,rfl⟩ c e
        obtain rfl := Option.some.inj e
        have he : endpoint k b ≫ lineMap ≫ endpoint k b = endpoint k b := by
          rw [← Category.assoc, endpoint_over, Category.id_comp]
        simp only [Category.assoc, he],
        fun h ↦ ⟨a ≫ lineMap, by simpa using (h b rfl).symm⟩⟩⟩

/-- The coordinate intersection with its universal factorization property. -/
structure CoordinateStratum {n : ℕ} (v : Fin n → Option Bool) where
  variety : Scheme
  toBase : variety ⟶ S
  immersion : variety ⟶ (model k n).variety
  smooth : Smooth toBase
  proper : IsProper toBase
  closed : IsClosedImmersion immersion
  over : immersion ≫ (model k n).toBase = toBase
  factors : ∀ {T : Scheme} (a : T ⟶ (model k n).variety), (∃ h, h ≫ immersion = a) ↔
    ∀ i b, v i = some b → a ≫ (model k n).axis i = a ≫ (model k n).toBase ≫ endpoint k b

private theorem product_factors {X Y X' Y' T U : Scheme} {p : X ⟶ T} {q : Y ⟶ T}
    {f : X' ⟶ T} {g : Y' ⟶ T} (i : X ⟶ X') (j : Y ⟶ Y') (hi : i ≫ f = p) (hj : j ≫ g = q)
    (a : U ⟶ pullback f g) :
    (∃ h, h ≫ pullback.map p q f g i j (𝟙 _) (by simpa using hi.symm) (by simpa using hj.symm) = a) ↔
    (∃ l, l ≫ i = a ≫ pullback.fst f g) ∧ (∃ r, r ≫ j = a ≫ pullback.snd f g) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨⟨h ≫ pullback.fst _ _, by simp [pullback.map]⟩,
      ⟨h ≫ pullback.snd _ _, by simp [pullback.map]⟩⟩
  · rintro ⟨⟨l,hl⟩, ⟨r,hr⟩⟩
    have e : l ≫ p = r ≫ q := by
      rw [← hi, ← hj, ← Category.assoc, hl, ← Category.assoc, hr]
      simp [pullback.condition]
    exact ⟨pullback.lift l r e, by apply pullback.hom_ext <;> simp [pullback.map, hl, hr]⟩

private def step {n : ℕ} (v : Fin (n+1) → Option Bool)
    (D : CoordinateStratum k (fun i ↦ v i.succ)) : CoordinateStratum k v := by
  let F := factor k (v 0)
  let := D.smooth
  let := D.proper
  let := F.smooth
  let := F.proper
  let map := pullback.map D.toBase F.p (model k n).toBase lineMap D.immersion F.i (𝟙 _)
    (by simp [D.over]) (by simp [F.over])
  refine ⟨pullback D.toBase F.p, pullback.fst _ _ ≫ D.toBase, map, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact (show MorphismProperty Scheme from @IsClosedImmersion).pullbackMap D.closed F.closed D.over.symm F.over.symm
  · change map ≫ pullback.fst _ _ ≫ _ = _
    simp [map, pullback.map, D.over]
  · intro T a
    change (∃ h, h ≫ map = a) ↔ _
    rw [show (∃ h, h ≫ map = a) ↔ _ from product_factors D.immersion F.i D.over F.over a, D.factors, F.factors]
    let l := pullback.fst (model k n).toBase lineMap
    let r := pullback.snd (model k n).toBase lineMap
    have er : r ≫ lineMap = l ≫ (model k n).toBase := pullback.condition.symm
    change ((∀ i b, v i.succ = some b → (a ≫ l) ≫ (model k n).axis i =
        (a ≫ l) ≫ (model k n).toBase ≫ endpoint k b) ∧
      (∀ b, v 0 = some b → a ≫ r = (a ≫ r) ≫ lineMap ≫ endpoint k b)) ↔
      ∀ i b, v i = some b → a ≫ Fin.cases r (fun j ↦ l ≫ (model k n).axis j) i =
        a ≫ (l ≫ (model k n).toBase) ≫ endpoint k b
    have er' (b) : r ≫ lineMap ≫ endpoint k b = l ≫ (model k n).toBase ≫ endpoint k b := by
      rw [← Category.assoc, er, Category.assoc]
    simp only [Category.assoc, er']
    constructor
    · rintro ⟨hs,hz⟩ i
      exact Fin.cases (by simpa using hz) (fun j ↦ by simpa using hs j) i
    · intro h
      exact ⟨fun i ↦ by simpa using h i.succ, by simpa using h 0⟩

/-- The common intersection represents all specified coordinate equations,
also when the test scheme has nilpotents. -/
def coordinateStratum : (n : ℕ) → (v : Fin n → Option Bool) → CoordinateStratum k v
  | 0, _ => ⟨S, 𝟙 _, 𝟙 _, inferInstance, inferInstance, inferInstance, by rfl,
      fun a ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨a, by simp⟩⟩⟩
  | n+1, v => step k v (coordinateStratum n (fun i ↦ v i.succ))

end
end BinomialPowerSums.ProjectiveCube
