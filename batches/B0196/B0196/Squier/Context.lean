module

public import B0196.Squier.Basic

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory

noncomputable section

namespace Squier

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

omit [∀ s, Group (G s)] in
theorem lift_map_squierMap {D : Type*} [Groupoid D] (φ : SquierVertex P G ⥤q D) {u w : List α}
    (e : SquierArrow P G u w) : (Quiver.FreeGroupoid.lift φ).map (squierMap e) = φ.map e := by
  change 𝟙 _ ≫ φ.map e = _
  exact Category.id_comp _

omit [∀ s, Group (G s)] in
theorem left_word (p : List α) {u a b x : List α} (h : u = a ++ x ++ b) :
    p ++ u = p ++ a ++ x ++ b := by
  rw [h]
  simp

omit [∀ s, Group (G s)] in
theorem right_word (s : List α) {u a b x : List α} (h : u = a ++ x ++ b) :
    u ++ s = a ++ x ++ (b ++ s) := by
  rw [h]
  simp

def leftArrowHom (p : List α) : {u w : List α} → SquierArrow P G u w →
    (squierObject P G (p ++ u) ⟶ squierObject P G (p ++ w))
  | _, _, .edge a b r hu hw => edgeHom (p ++ a) b r (left_word p hu) (left_word p hw)
  | _, _, .loop w g => loopHom (p ++ w) (leftLabel p g)

def rightArrowHom (s : List α) : {u w : List α} → SquierArrow P G u w →
    (squierObject P G (u ++ s) ⟶ squierObject P G (w ++ s))
  | _, _, .edge a b r hu hw => edgeHom a (b ++ s) r (right_word s hu) (right_word s hw)
  | _, _, .loop w g => loopHom (w ++ s) (rightLabel s g)

def leftPrefunctor (p : List α) : SquierVertex P G ⥤q SquierGroupoid P G where
  obj u := squierObject P G (@HAppend.hAppend (List α) (List α) (List α) _ p u)
  map e := leftArrowHom p e

def rightPrefunctor (s : List α) : SquierVertex P G ⥤q SquierGroupoid P G where
  obj u := squierObject P G (@HAppend.hAppend (List α) (List α) (List α) _ u s)
  map e := rightArrowHom s e

theorem leftContext_rel (p : List α) {X Y : Quiver.FreeGroupoid (SquierVertex P G)}
    (f₁ f₂ : X ⟶ Y) (h : squierRel P G f₁ f₂) :
    (Quiver.FreeGroupoid.lift (leftPrefunctor p)).map f₁ =
      (Quiver.FreeGroupoid.lift (leftPrefunctor p)).map f₂ := by
  cases h with
  | square a b c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    exact edgeHom_square (p ++ a) b c r r' rfl rfl (by simp) rfl (by simp) rfl rfl rfl _ _ _ _
      _ _ _ _
  | loopMul w g k =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    change loopHom _ (leftLabel p g) ≫ loopHom _ (leftLabel p k) = loopHom _ (leftLabel p (g * k))
    rw [loopHom_mul, leftLabel_mul]
  | cylinder a b r hu hw g g' k l hg hg' =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    refine edgeHom_cylinder (p ++ a) b r _ _ (leftLabel p g) (leftLabel p g') (leftLabel p k) l
      ?_ ?_
    · rw [labelList_leftLabel, labelList_leftLabel, hg]
      simp
    · rw [labelList_leftLabel, labelList_leftLabel, hg']
      simp

theorem rightContext_rel (s : List α) {X Y : Quiver.FreeGroupoid (SquierVertex P G)}
    (f₁ f₂ : X ⟶ Y) (h : squierRel P G f₁ f₂) :
    (Quiver.FreeGroupoid.lift (rightPrefunctor s)).map f₁ =
      (Quiver.FreeGroupoid.lift (rightPrefunctor s)).map f₂ := by
  cases h with
  | square a b c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    exact edgeHom_square a b (c ++ s) r r' rfl (by simp) rfl rfl rfl rfl rfl (by simp) _ _ _ _
      _ _ _ _
  | loopMul w g k =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    change loopHom _ (rightLabel s g) ≫ loopHom _ (rightLabel s k) =
      loopHom _ (rightLabel s (g * k))
    rw [loopHom_mul, rightLabel_mul]
  | cylinder a b r hu hw g g' k l hg hg' =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    refine edgeHom_cylinder a (b ++ s) r _ _ (rightLabel s g) (rightLabel s g') k (rightLabel s l)
      ?_ ?_
    · rw [labelList_rightLabel, labelList_rightLabel, hg]
      simp
    · rw [labelList_rightLabel, labelList_rightLabel, hg']
      simp

def leftContext (p : List α) : SquierGroupoid P G ⥤ SquierGroupoid P G :=
  CategoryTheory.Quotient.lift (squierRel P G) (Quiver.FreeGroupoid.lift (leftPrefunctor p))
    (fun _ _ f₁ f₂ h => leftContext_rel p f₁ f₂ h)

def rightContext (s : List α) : SquierGroupoid P G ⥤ SquierGroupoid P G :=
  CategoryTheory.Quotient.lift (squierRel P G) (Quiver.FreeGroupoid.lift (rightPrefunctor s))
    (fun _ _ f₁ f₂ h => rightContext_rel s f₁ f₂ h)

def lmap (p : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    squierObject P G (p ++ u) ⟶ squierObject P G (p ++ w) :=
  (leftContext p).map f

def rmap (s : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    squierObject P G (u ++ s) ⟶ squierObject P G (w ++ s) :=
  (rightContext s).map f

theorem lmap_arrowHom (p : List α) {u w : List α} (e : SquierArrow P G u w) :
    lmap p (arrowHom e) = leftArrowHom p e :=
  lift_map_squierMap (leftPrefunctor p) e

theorem rmap_arrowHom (s : List α) {u w : List α} (e : SquierArrow P G u w) :
    rmap s (arrowHom e) = rightArrowHom s e :=
  lift_map_squierMap (rightPrefunctor s) e

theorem lmap_comp (p : List α) {u v w : List α} (f : squierObject P G u ⟶ squierObject P G v)
    (g : squierObject P G v ⟶ squierObject P G w) : lmap p (f ≫ g) = lmap p f ≫ lmap p g :=
  (leftContext p).map_comp f g

theorem rmap_comp (s : List α) {u v w : List α} (f : squierObject P G u ⟶ squierObject P G v)
    (g : squierObject P G v ⟶ squierObject P G w) : rmap s (f ≫ g) = rmap s f ≫ rmap s g :=
  (rightContext s).map_comp f g

theorem lmap_id (p u : List α) : lmap p (𝟙 (squierObject P G u)) = 𝟙 _ :=
  (leftContext p).map_id _

theorem rmap_id (s u : List α) : rmap s (𝟙 (squierObject P G u)) = 𝟙 _ :=
  (rightContext s).map_id _

theorem lmap_inv (p : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    lmap p (inv f) = inv (lmap p f) :=
  (leftContext p).map_inv f

theorem rmap_inv (s : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    rmap s (inv f) = inv (rmap s f) :=
  (rightContext s).map_inv f

theorem commute_labels (a b : List α) (g : ∀ i : Fin a.length, G (a.get i))
    (h : ∀ i : Fin b.length, G (b.get i)) :
    rightLabel b g * leftLabel a h = leftLabel a h * rightLabel b g := by
  refine label_ext fun i => ?_
  rw [colourOf_mul, colourOf_mul, colourOf_rightLabel, colourOf_leftLabel]
  split_ifs <;> simp

theorem interchange_arrow {a a' b b' : List α} (e : SquierArrow P G a a')
    (e' : SquierArrow P G b b') :
    rmap b (arrowHom e) ≫ lmap a' (arrowHom e') = lmap a (arrowHom e') ≫ rmap b' (arrowHom e) := by
  rw [rmap_arrowHom, rmap_arrowHom, lmap_arrowHom, lmap_arrowHom]
  cases e with
  | edge a₀ b₀ r hu hw =>
    cases e' with
    | edge a₁ c₁ r' hu' hw' =>
      subst a a' b b'
      exact edgeHom_square a₀ (b₀ ++ a₁) c₁ r r' rfl (by simp) (by simp) rfl (by simp) rfl rfl
        (by simp) _ _ _ _ _ _ _ _
    | loop h =>
      subst a a'
      refine edgeHom_cylinder a₀ (b₀ ++ b) r _ _ (leftLabel _ h) (leftLabel _ h) 1
        (leftLabel b₀ h) ?_ ?_
      · rw [labelList_leftLabel, labelList_leftLabel, labelList_one]
        simp
      · rw [labelList_leftLabel, labelList_leftLabel, labelList_one]
        simp
  | loop g =>
    cases e' with
    | edge a₁ c₁ r' hu' hw' =>
      subst b b'
      refine (edgeHom_cylinder (a ++ a₁) c₁ r' _ _ (rightLabel _ g) (rightLabel _ g)
        (rightLabel a₁ g) 1 ?_ ?_).symm
      · rw [labelList_rightLabel, labelList_rightLabel, labelList_one]
        simp
      · rw [labelList_rightLabel, labelList_rightLabel, labelList_one]
        simp
    | loop h =>
      change loopHom _ (rightLabel b g) ≫ loopHom _ (leftLabel a h) =
        loopHom _ (leftLabel a h) ≫ loopHom _ (rightLabel b g)
      rw [loopHom_mul, loopHom_mul, commute_labels]

theorem comm_inv_right {C : Type*} [Groupoid C] {W X Y Z : C} {f : W ⟶ X} {g : X ⟶ Z}
    {g' : W ⟶ Y} {f' : Y ⟶ Z} (h : f ≫ g = g' ≫ f') : inv g' ≫ f = f' ≫ inv g := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

theorem comm_inv_left {C : Type*} [Groupoid C] {W X Y Z : C} {f : W ⟶ X} {g : X ⟶ Z}
    {g' : W ⟶ Y} {f' : Y ⟶ Z} (h : f ≫ g = g' ≫ f') : inv f ≫ g' = g ≫ inv f' := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

theorem interchange_arrow_left {a a' : List α} (e : SquierArrow P G a a') {b b' : List α}
    (Y : squierObject P G b ⟶ squierObject P G b') :
    rmap b (arrowHom e) ≫ lmap a' Y = lmap a Y ≫ rmap b' (arrowHom e) := by
  induction Y using hom_induction with
  | arrow e' => exact interchange_arrow e e'
  | inv_arrow e' =>
    rw [lmap_inv, lmap_inv]
    exact (comm_inv_right (interchange_arrow e e')).symm
  | id u =>
    rw [lmap_id, lmap_id, Category.comp_id, Category.id_comp]
  | comp f g hf hg =>
    rw [lmap_comp, lmap_comp, ← Category.assoc, hf, Category.assoc, hg, Category.assoc]

theorem interchange {a a' b b' : List α} (X : squierObject P G a ⟶ squierObject P G a')
    (Y : squierObject P G b ⟶ squierObject P G b') :
    rmap b X ≫ lmap a' Y = lmap a Y ≫ rmap b' X := by
  induction X using hom_induction with
  | arrow e => exact interchange_arrow_left e Y
  | inv_arrow e =>
    rw [rmap_inv, rmap_inv]
    exact comm_inv_left (interchange_arrow_left e Y)
  | id u =>
    rw [rmap_id, rmap_id, Category.comp_id, Category.id_comp]
  | comp f g hf hg =>
    rw [rmap_comp, rmap_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

theorem lmap_lmap (p q : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    HEq (lmap p (lmap q f)) (lmap (p ++ q) f) := by
  refine functor_heq (leftContext q ⋙ leftContext p) (leftContext (p ++ q))
    (fun u => congrArg (squierObject P G) (List.append_assoc p q u).symm) (fun e => ?_) f
  change HEq (lmap p (lmap q (arrowHom e))) (lmap (p ++ q) (arrowHom e))
  rw [lmap_arrowHom, lmap_arrowHom]
  cases e with
  | edge a b r hu hw =>
    change HEq (lmap p (arrowHom (SquierArrow.edge (q ++ a) b r _ _))) _
    rw [lmap_arrowHom]
    exact edgeHom_heq r _ _ _ _ (List.append_assoc p q a).symm rfl
  | loop g =>
    change HEq (lmap p (arrowHom (SquierArrow.loop _ (leftLabel q g)))) _
    rw [lmap_arrowHom]
    refine loopHom_heq (List.append_assoc p q _).symm _ _ (fun i => ?_)
    rw [colourOf_leftLabel, colourOf_leftLabel, colourOf_leftLabel]
    simp only [List.length_append]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem rmap_rmap (s t : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    HEq (rmap s (rmap t f)) (rmap (t ++ s) f) := by
  refine functor_heq (rightContext t ⋙ rightContext s) (rightContext (t ++ s))
    (fun u => congrArg (squierObject P G) (List.append_assoc u t s)) (fun e => ?_) f
  change HEq (rmap s (rmap t (arrowHom e))) (rmap (t ++ s) (arrowHom e))
  rw [rmap_arrowHom, rmap_arrowHom]
  cases e with
  | edge a b r hu hw =>
    change HEq (rmap s (arrowHom (SquierArrow.edge a (b ++ t) r _ _))) _
    rw [rmap_arrowHom]
    exact edgeHom_heq r _ _ _ _ rfl (List.append_assoc b t s)
  | loop g =>
    change HEq (rmap s (arrowHom (SquierArrow.loop _ (rightLabel t g)))) _
    rw [rmap_arrowHom]
    refine loopHom_heq (List.append_assoc _ t s) _ _ (fun i => ?_)
    rw [colourOf_rightLabel, colourOf_rightLabel, colourOf_rightLabel]
    simp only [List.length_append]
    split_ifs <;> first | rfl | omega

theorem lmap_rmap (p s : List α) {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    HEq (lmap p (rmap s f)) (rmap s (lmap p f)) := by
  refine functor_heq (rightContext s ⋙ leftContext p) (leftContext p ⋙ rightContext s)
    (fun u => congrArg (squierObject P G) (List.append_assoc p u s).symm) (fun e => ?_) f
  change HEq (lmap p (rmap s (arrowHom e))) (rmap s (lmap p (arrowHom e)))
  rw [rmap_arrowHom, lmap_arrowHom]
  cases e with
  | edge a b r hu hw =>
    change HEq (lmap p (arrowHom (SquierArrow.edge a (b ++ s) r _ _)))
      (rmap s (arrowHom (SquierArrow.edge (p ++ a) b r _ _)))
    rw [lmap_arrowHom, rmap_arrowHom]
    exact edgeHom_heq r _ _ _ _ rfl rfl
  | loop g =>
    change HEq (lmap p (arrowHom (SquierArrow.loop _ (rightLabel s g))))
      (rmap s (arrowHom (SquierArrow.loop _ (leftLabel p g))))
    rw [lmap_arrowHom, rmap_arrowHom]
    refine loopHom_heq (List.append_assoc p _ s).symm _ _ (fun i => ?_)
    rw [colourOf_leftLabel, colourOf_rightLabel, colourOf_rightLabel, colourOf_leftLabel]
    simp only [List.length_append]
    split_ifs <;> first | rfl | omega

end Squier

end

end B0196
