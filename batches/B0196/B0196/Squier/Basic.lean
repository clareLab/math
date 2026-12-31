module

public import B0196.Squier.Comparison

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory

noncomputable section

namespace Squier

theorem heq_comp {C : Type*} [Category C] {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hf : HEq f f')
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

theorem heq_inv {C : Type*} [Groupoid C] {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (hf : HEq f f') : HEq (inv f) (inv f') := by
  subst hX hY
  rw [eq_of_heq hf]

theorem heq_id {C : Type*} [Category C] {X X' : C} (hX : X = X') : HEq (𝟙 X) (𝟙 X') := by
  subst hX
  rfl

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

def arrowHom {u w : List α} (e : SquierArrow P G u w) :
    squierObject P G u ⟶ squierObject P G w :=
  (CategoryTheory.Quotient.functor (squierRel P G)).map (squierMap e)

def edgeHom {u w : List α} (a b : List α) (r : P.Name) (hu : u = a ++ P.lhs r ++ b)
    (hw : w = a ++ P.rhs r ++ b) : squierObject P G u ⟶ squierObject P G w :=
  arrowHom (SquierArrow.edge a b r hu hw)

def loopHom (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    squierObject P G w ⟶ squierObject P G w :=
  arrowHom (SquierArrow.loop (P := P) w g)

theorem hom_induction
    {motive : ∀ {u w : List α}, (squierObject P G u ⟶ squierObject P G w) → Prop}
    (arrow : ∀ {u w : List α} (e : SquierArrow P G u w), motive (arrowHom e))
    (inv_arrow : ∀ {u w : List α} (e : SquierArrow P G u w), motive (inv (arrowHom e)))
    (id : ∀ u : List α, motive (𝟙 (squierObject P G u)))
    (comp : ∀ {u v w : List α} (f : squierObject P G u ⟶ squierObject P G v)
      (g : squierObject P G v ⟶ squierObject P G w), motive f → motive g → motive (f ≫ g))
    {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) : motive f := by
  have key : ∀ {a b : Quiver.Symmetrify (SquierVertex P G)} (γ : Quiver.Path a b),
      motive (u := a) (w := b) (squierClass γ) := by
    intro a b γ
    induction γ with
    | nil => exact id _
    | cons p e ih =>
      rcases e with e | e
      · exact comp _ _ ih (arrow e)
      · have h : squierClass (p.cons (Sum.inr e)) = squierClass p ≫ inv (arrowHom e) := by
          rw [← Groupoid.inv_eq_inv]
          rfl
        rw [h]
        exact comp _ _ ih (inv_arrow e)
  induction f using Quot.ind with
  | mk m =>
    induction m using Quot.ind with
    | mk γ => exact key γ

theorem functor_heq {D : Type*} [Groupoid D] (F F' : SquierGroupoid P G ⥤ D)
    (hobj : ∀ u : List α, F.obj (squierObject P G u) = F'.obj (squierObject P G u))
    (harr : ∀ {u w : List α} (e : SquierArrow P G u w), HEq (F.map (arrowHom e))
      (F'.map (arrowHom e)))
    {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) : HEq (F.map f) (F'.map f) := by
  induction f using hom_induction with
  | arrow e => exact harr e
  | inv_arrow e =>
    rw [CategoryTheory.Functor.map_inv, CategoryTheory.Functor.map_inv]
    exact heq_inv (hobj _) (hobj _) (harr e)
  | id u =>
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact heq_id (hobj u)
  | comp f g hf hg =>
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact heq_comp (hobj _) (hobj _) (hobj _) hf hg

theorem edgeHom_eq {u w : List α} {a b a' b' : List α} (r : P.Name) (hu : u = a ++ P.lhs r ++ b)
    (hw : w = a ++ P.rhs r ++ b) (hu' : u = a' ++ P.lhs r ++ b') (hw' : w = a' ++ P.rhs r ++ b')
    (ha : a = a') (hb : b = b') : edgeHom (G := G) a b r hu hw = edgeHom a' b' r hu' hw' := by
  subst ha hb
  rfl

theorem edgeHom_heq {u w u' w' : List α} {a b a' b' : List α} (r : P.Name)
    (hu : u = a ++ P.lhs r ++ b) (hw : w = a ++ P.rhs r ++ b) (hu' : u' = a' ++ P.lhs r ++ b')
    (hw' : w' = a' ++ P.rhs r ++ b') (ha : a = a') (hb : b = b') :
    HEq (edgeHom (G := G) a b r hu hw) (edgeHom (G := G) a' b' r hu' hw') := by
  subst ha hb hu hu' hw hw'
  rfl

theorem loopHom_mul (w : List α) (g h : ∀ i : Fin w.length, G (w.get i)) :
    loopHom (P := P) w g ≫ loopHom w h = loopHom w (g * h) := by
  unfold loopHom arrowHom
  exact ((CategoryTheory.Quotient.functor (squierRel P G)).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (squierRel.loopMul w g h))

theorem loopHom_one (w : List α) : loopHom (P := P) (G := G) w 1 = 𝟙 _ := by
  have h := loopHom_mul (P := P) w (1 : ∀ i : Fin w.length, G (w.get i)) 1
  rw [mul_one] at h
  exact (cancel_epi (loopHom w 1)).1 (h.trans (Category.comp_id _).symm)

theorem edgeHom_square {u m m' w : List α} (a b c : List α) (r r' : P.Name)
    {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : List α}
    (e₁ : x₁ = a) (f₁ : y₁ = b ++ P.lhs r' ++ c) (e₂ : x₂ = a ++ P.rhs r ++ b) (f₂ : y₂ = c)
    (e₃ : x₃ = a ++ P.lhs r ++ b) (f₃ : y₃ = c) (e₄ : x₄ = a) (f₄ : y₄ = b ++ P.rhs r' ++ c)
    (h₁ : u = x₁ ++ P.lhs r ++ y₁) (h₂ : m = x₁ ++ P.rhs r ++ y₁)
    (h₃ : m = x₂ ++ P.lhs r' ++ y₂) (h₄ : w = x₂ ++ P.rhs r' ++ y₂)
    (h₅ : u = x₃ ++ P.lhs r' ++ y₃) (h₆ : m' = x₃ ++ P.rhs r' ++ y₃)
    (h₇ : m' = x₄ ++ P.lhs r ++ y₄) (h₈ : w = x₄ ++ P.rhs r ++ y₄) :
    edgeHom (G := G) x₁ y₁ r h₁ h₂ ≫ edgeHom x₂ y₂ r' h₃ h₄ =
      edgeHom x₃ y₃ r' h₅ h₆ ≫ edgeHom x₄ y₄ r h₇ h₈ := by
  subst x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄
  unfold edgeHom arrowHom
  exact ((CategoryTheory.Quotient.functor (squierRel P G)).map_comp _ _).symm.trans
    ((CategoryTheory.Quotient.sound _ (squierRel.square a b c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)).trans
      ((CategoryTheory.Quotient.functor (squierRel P G)).map_comp _ _))

theorem edgeHom_cylinder {u w : List α} (a b : List α) (r : P.Name)
    (hu : u = a ++ P.lhs r ++ b) (hw : w = a ++ P.rhs r ++ b)
    (g : ∀ i : Fin u.length, G (u.get i)) (g' : ∀ i : Fin w.length, G (w.get i))
    (k : ∀ i : Fin a.length, G (a.get i)) (l : ∀ i : Fin b.length, G (b.get i))
    (hg : labelList u g = labelList a k ++ (P.lhs r).map (fun s => ⟨s, 1⟩) ++ labelList b l)
    (hg' : labelList w g' = labelList a k ++ (P.rhs r).map (fun s => ⟨s, 1⟩) ++ labelList b l) :
    edgeHom (G := G) a b r hu hw ≫ loopHom w g' = loopHom u g ≫ edgeHom a b r hu hw := by
  unfold edgeHom loopHom arrowHom
  exact ((CategoryTheory.Quotient.functor (squierRel P G)).map_comp _ _).symm.trans
    ((CategoryTheory.Quotient.sound _ (squierRel.cylinder a b r hu hw g g' k l hg hg')).trans
      ((CategoryTheory.Quotient.functor (squierRel P G)).map_comp _ _))

theorem coordinate_mul (x : α) (g h : G x) :
    coordinate (G := G) ⟨x, g * h⟩ = coordinate ⟨x, g⟩ * coordinate ⟨x, h⟩ := by
  funext y
  by_cases hx : x = y
  · subst hx
    simp [coordinate]
  · simp [coordinate, hx]

theorem coordinate_cast {x y : α} (h : x = y) (g : G x) :
    coordinate (G := G) ⟨y, cast (congrArg G h) g⟩ = coordinate ⟨x, g⟩ := by
  subst h
  rfl

theorem colourOf_mul {w : List α} (g h : ∀ i : Fin w.length, G (w.get i)) (i : ℕ) :
    colourOf (g * h) i = colourOf g i * colourOf h i := by
  unfold colourOf
  split_ifs
  · exact coordinate_mul _ _ _
  · exact (mul_one 1).symm

theorem colourOf_one {w : List α} (i : ℕ) :
    colourOf (1 : ∀ i : Fin w.length, G (w.get i)) i = 1 := by
  unfold colourOf
  split_ifs
  · exact coordinate_one _
  · rfl

theorem label_ext {w : List α} {g h : ∀ i : Fin w.length, G (w.get i)}
    (H : ∀ i, colourOf g i = colourOf h i) : g = h := by
  funext i
  have k := congrFun (H i.1) (w.get i)
  simp only [colourOf, i.isLt, dite_eq_left] at k
  simpa [coordinate] using k

def leftLabel (p : List α) {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) :
    ∀ i : Fin (p ++ w).length, G ((p ++ w).get i) := fun i =>
  if h : i.1 < p.length then 1
  else cast (congrArg G (by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_right (Nat.le_of_not_lt h)]))
    (g ⟨i.1 - p.length, by have := i.isLt; simp only [List.length_append] at this; omega⟩)

def rightLabel (s : List α) {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) :
    ∀ i : Fin (w ++ s).length, G ((w ++ s).get i) := fun i =>
  if h : i.1 < w.length then
    cast (congrArg G (by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left h])) (g ⟨i.1, h⟩)
  else 1

theorem colourOf_leftLabel (p : List α) {w : List α} (g : ∀ i : Fin w.length, G (w.get i))
    (i : ℕ) :
    colourOf (leftLabel p g) i = if i < p.length then 1 else colourOf g (i - p.length) := by
  by_cases h₁ : i < p.length
  · rw [ite_eq_left h₁]
    unfold colourOf
    rw [dite_eq_left (by simp; omega)]
    simp only [leftLabel, dite_eq_left h₁]
    exact coordinate_one _
  · rw [ite_eq_right h₁]
    by_cases h₂ : i < (p ++ w).length
    · unfold colourOf
      rw [dite_eq_left h₂, dite_eq_left (by simp at h₂; omega)]
      simp only [leftLabel, dite_eq_right h₁]
      exact coordinate_cast (by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right (Nat.le_of_not_lt h₁)]) _
    · unfold colourOf
      rw [dite_eq_right h₂, dite_eq_right (by simp at h₂; omega)]

theorem colourOf_rightLabel (s : List α) {w : List α} (g : ∀ i : Fin w.length, G (w.get i))
    (i : ℕ) : colourOf (rightLabel s g) i = if i < w.length then colourOf g i else 1 := by
  by_cases h₁ : i < w.length
  · rw [ite_eq_left h₁]
    unfold colourOf
    rw [dite_eq_left (by simp; omega), dite_eq_left h₁]
    simp only [rightLabel, dite_eq_left h₁]
    exact coordinate_cast (by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left h₁]) _
  · rw [ite_eq_right h₁]
    unfold colourOf
    split_ifs
    · simp only [rightLabel, dite_eq_right h₁]
      exact coordinate_one _
    · rfl

theorem leftLabel_mul (p : List α) {w : List α} (g h : ∀ i : Fin w.length, G (w.get i)) :
    leftLabel p (g * h) = leftLabel p g * leftLabel p h := by
  refine label_ext fun i => ?_
  rw [colourOf_mul, colourOf_leftLabel, colourOf_leftLabel, colourOf_leftLabel]
  split_ifs
  · exact (mul_one 1).symm
  · exact colourOf_mul _ _ _

theorem rightLabel_mul (s : List α) {w : List α} (g h : ∀ i : Fin w.length, G (w.get i)) :
    rightLabel s (g * h) = rightLabel s g * rightLabel s h := by
  refine label_ext fun i => ?_
  rw [colourOf_mul, colourOf_rightLabel, colourOf_rightLabel, colourOf_rightLabel]
  split_ifs
  · exact colourOf_mul _ _ _
  · exact (mul_one 1).symm

omit [∀ s, Group (G s)] in
theorem getElem?_labelList (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) (i : ℕ) :
    (labelList w g)[i]? = if h : i < w.length then some ⟨w.get ⟨i, h⟩, g ⟨i, h⟩⟩ else none := by
  unfold labelList
  rw [List.getElem?_ofFn]

theorem labelList_one (w : List α) :
    labelList w (1 : ∀ i : Fin w.length, G (w.get i)) = w.map (fun s => ⟨s, 1⟩) := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_labelList, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

omit [∀ s, Group (G s)] in
theorem sigma_label {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) {y : α} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (hij : i = j) (h : w.get ⟨i, hi⟩ = y) :
    (⟨y, cast (congrArg G h) (g ⟨i, hi⟩)⟩ : (s : α) × G s) = ⟨w.get ⟨j, hj⟩, g ⟨j, hj⟩⟩ := by
  subst hij h
  rfl

theorem sigma_one {x y : α} (h : x = y) : (⟨x, 1⟩ : (s : α) × G s) = ⟨y, 1⟩ := by
  subst h
  rfl

theorem labelList_leftLabel (p : List α) {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) :
    labelList (p ++ w) (leftLabel p g) = p.map (fun s => ⟨s, 1⟩) ++ labelList w g := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_labelList]
  by_cases h₁ : i < p.length
  · rw [dite_eq_left (by simp; omega), List.getElem?_append_left (by simpa using h₁),
      List.getElem?_map, List.getElem?_eq_getElem h₁]
    simp only [leftLabel, dite_eq_left h₁, Option.map_some, Option.some.injEq]
    exact sigma_one (by
      simp only [List.get_eq_getElem]
      exact List.getElem_append_left h₁)
  · rw [List.getElem?_append_right (by simp; omega), getElem?_labelList]
    by_cases h₂ : i < (p ++ w).length
    · rw [dite_eq_left h₂, dite_eq_left (by simp at h₂ ⊢; omega)]
      simp only [leftLabel, dite_eq_right h₁, Option.some.injEq]
      exact sigma_label g _ _ (by simp) (by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right (Nat.le_of_not_lt h₁)])
    · rw [dite_eq_right h₂, dite_eq_right (by simp at h₂ ⊢; omega)]

theorem labelList_rightLabel (s : List α) {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) :
    labelList (w ++ s) (rightLabel s g) = labelList w g ++ s.map (fun t => ⟨t, 1⟩) := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_labelList]
  by_cases h₁ : i < w.length
  · rw [dite_eq_left (by simp; omega),
      List.getElem?_append_left (by simpa [length_labelList] using h₁),
      getElem?_labelList, dite_eq_left h₁]
    simp only [rightLabel, dite_eq_left h₁, Option.some.injEq]
    exact sigma_label g _ _ rfl (by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left h₁])
  · rw [List.getElem?_append_right (by simp [length_labelList]; omega), List.getElem?_map,
      length_labelList]
    by_cases h₂ : i < (w ++ s).length
    · rw [dite_eq_left h₂, List.getElem?_eq_getElem (by simp at h₂; omega)]
      simp only [rightLabel, dite_eq_right h₁, Option.map_some, Option.some.injEq]
      exact sigma_one (by
        simp only [List.get_eq_getElem]
        exact List.getElem_append_right (by omega))
    · rw [dite_eq_right h₂, List.getElem?_eq_none (by simp at h₂; omega)]
      rfl

theorem loopHom_heq {w w' : List α} (h : w = w') (g : ∀ i : Fin w.length, G (w.get i))
    (g' : ∀ i : Fin w'.length, G (w'.get i)) (hg : ∀ i, colourOf g i = colourOf g' i) :
    HEq (loopHom (P := P) w g) (loopHom (P := P) w' g') := by
  subst h
  exact heq_of_eq (congrArg (loopHom w) (label_ext hg))

end Squier

end

end B0196
