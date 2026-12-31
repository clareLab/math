module

public import B0196.Squier.Context
public import B0196.Identification.Words

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory Identification

noncomputable section

namespace Squier

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

def inclusionArrowHom : {u w : List α} → SquierArrow Q G u w →
    (squierObject (wreathPresentation Q x z v) G u ⟶ squierObject (wreathPresentation Q x z v) G w)
  | _, _, .edge a b r hu hw => edgeHom a b (WreathName.inner r) hu hw
  | _, _, .loop w g => loopHom w g

def inclusionPrefunctor :
    SquierVertex Q G ⥤q SquierGroupoid (wreathPresentation Q x z v) G where
  obj u := squierObject (wreathPresentation Q x z v) G u
  map e := inclusionArrowHom e

theorem inclusion_rel {X Y : Quiver.FreeGroupoid (SquierVertex Q G)} (f₁ f₂ : X ⟶ Y)
    (h : squierRel Q G f₁ f₂) :
    (Quiver.FreeGroupoid.lift (inclusionPrefunctor (x := x) (z := z) (v := v))).map f₁ =
      (Quiver.FreeGroupoid.lift (inclusionPrefunctor (x := x) (z := z) (v := v))).map f₂ := by
  cases h with
  | square a b c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    exact edgeHom_square (P := wreathPresentation Q x z v) a b c (WreathName.inner r)
      (WreathName.inner r') rfl rfl rfl rfl rfl rfl
      rfl rfl _ _ _ _ _ _ _ _
  | loopMul w g k =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    exact loopHom_mul w g k
  | cylinder a b r hu hw g g' k l hg hg' =>
    simp only [CategoryTheory.Functor.map_comp, lift_map_squierMap]
    exact edgeHom_cylinder (P := wreathPresentation Q x z v) a b (WreathName.inner r) hu hw g g'
      k l hg hg'

def inclusionFunctor : SquierGroupoid Q G ⥤ SquierGroupoid (wreathPresentation Q x z v) G :=
  CategoryTheory.Quotient.lift (squierRel Q G) (Quiver.FreeGroupoid.lift inclusionPrefunctor)
    (fun _ _ f₁ f₂ h => inclusion_rel f₁ f₂ h)

def imap {u w : List α} (f : squierObject Q G u ⟶ squierObject Q G w) :
    squierObject (wreathPresentation Q x z v) G u ⟶ squierObject (wreathPresentation Q x z v) G w :=
  (inclusionFunctor (x := x) (z := z) (v := v)).map f

theorem imap_arrowHom {u w : List α} (e : SquierArrow Q G u w) :
    imap (x := x) (z := z) (v := v) (arrowHom e) = inclusionArrowHom e :=
  lift_map_squierMap _ e

theorem imap_comp {u u' w : List α} (f : squierObject Q G u ⟶ squierObject Q G u')
    (g : squierObject Q G u' ⟶ squierObject Q G w) :
    imap (x := x) (z := z) (v := v) (f ≫ g) = imap f ≫ imap g :=
  inclusionFunctor.map_comp f g

theorem imap_id (u : List α) :
    imap (x := x) (z := z) (v := v) (𝟙 (squierObject Q G u)) = 𝟙 _ :=
  inclusionFunctor.map_id _

theorem imap_inv {u w : List α} (f : squierObject Q G u ⟶ squierObject Q G w) :
    imap (x := x) (z := z) (v := v) (inv f) = inv (imap f) :=
  inclusionFunctor.map_inv f

variable (Q x z v) in
def leftEdge :
    squierObject (wreathPresentation Q x z v) G [x] ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ v) :=
  edgeHom [] [] WreathName.left rfl (by simp [wreathPresentation])

variable (Q x z v) in
def rightEdge :
    squierObject (wreathPresentation Q x z v) G [z] ⟶
      squierObject (wreathPresentation Q x z v) G (v ++ [z]) :=
  edgeHom [] [] WreathName.right rfl (by simp [wreathPresentation])

theorem exists_reachable_hom {C : List α} (h : ReachableWord Q .planar v C) :
    Nonempty (squierObject Q G v ⟶ squierObject Q G C) := by
  induction h with
  | refl => exact ⟨𝟙 _⟩
  | step p s r _ ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨r, d⟩ := r
    cases d with
    | true => exact ⟨f ≫ edgeHom p s r rfl rfl⟩
    | false => exact ⟨f ≫ inv (edgeHom p s r rfl rfl)⟩
  | rearrange _ hc ih =>
    obtain ⟨f⟩ := ih
    exact ⟨f ≫ eqToHom (congrArg _ (show _ = _ from hc).symm)⟩

open Classical in
def blockPath (C : Block Q v) : squierObject Q G v ⟶ squierObject Q G C.1 :=
  if h : v = C.1 then eqToHom (congrArg _ h) else Classical.choice (exists_reachable_hom C.2)

theorem blockPath_base : blockPath (G := G) (baseBlock Q v) = 𝟙 _ := by
  unfold blockPath
  exact (dite_eq_left rfl).trans (eqToHom_refl _ _)

variable (x z) in
def blockCell (C : Block Q v) :
    squierObject (wreathPresentation Q x z v) G [x] ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ C.1) :=
  leftEdge Q x z v ≫ lmap [x] (imap (blockPath C))

variable (x z) in
def prefixPath : (B : List (Block Q v)) →
    (squierObject (wreathPresentation Q x z v) G [x] ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ blockWord Q v B))
  | [] => 𝟙 _
  | C :: B => prefixPath B ≫ rmap (blockWord Q v B) (blockCell x z C)

variable (x z) in
def basePath (B : List (Block Q v)) :
    squierObject (wreathPresentation Q x z v) G ([x] ++ [z]) ⟶
      squierObject (wreathPresentation Q x z v) G (([x] ++ blockWord Q v B) ++ [z]) :=
  rmap [z] (prefixPath x z B)

omit [∀ s, Group (G s)] in
theorem word_eq (B : List (Block Q v)) : word Q x z v B = ([x] ++ blockWord Q v B) ++ [z] :=
  rfl

variable (x z) in
def basePathInv (B : List (Block Q v)) :
    squierObject (wreathPresentation Q x z v) G (([x] ++ blockWord Q v B) ++ [z]) ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ [z]) :=
  inv (basePath x z B)

theorem basePath_comp_inv (B : List (Block Q v)) :
    basePath x z (G := G) B ≫ basePathInv x z B = 𝟙 _ :=
  IsIso.hom_inv_id _

@[reassoc]
theorem basePathInv_comp (B : List (Block Q v)) :
    basePathInv x z (G := G) B ≫ basePath x z B = 𝟙 _ :=
  IsIso.inv_hom_id _

variable (x z) in
def squierLoop {u w : List α} (B B' : List (Block Q v)) (hu : u = ([x] ++ blockWord Q v B) ++ [z])
    (hw : w = ([x] ++ blockWord Q v B') ++ [z])
    (f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G w) :
    squierObject (wreathPresentation Q x z v) G ([x] ++ [z]) ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ [z]) :=
  basePath x z B ≫ eqToHom (congrArg _ hu.symm) ≫ f ≫ eqToHom (congrArg _ hw) ≫
    basePathInv x z B'

theorem squierLoop_comp {u u' w : List α} {B B' B'' : List (Block Q v)}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) (hu' : u' = ([x] ++ blockWord Q v B') ++ [z])
    (hw : w = ([x] ++ blockWord Q v B'') ++ [z])
    (f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G u')
    (g : squierObject (wreathPresentation Q x z v) G u' ⟶
      squierObject (wreathPresentation Q x z v) G w) :
    squierLoop x z B B'' hu hw (f ≫ g) =
      squierLoop x z B B' hu hu' f ≫ squierLoop x z B' B'' hu' hw g := by
  unfold squierLoop
  simp only [Category.assoc, basePathInv_comp_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

theorem squierLoop_id {u : List α} {B : List (Block Q v)}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) :
    squierLoop x z B B hu hu (𝟙 (squierObject (wreathPresentation Q x z v) G u)) = 𝟙 _ := by
  unfold squierLoop
  simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, basePath_comp_inv]

theorem squierLoop_inv {u w : List α} {B B' : List (Block Q v)}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) (hw : w = ([x] ++ blockWord Q v B') ++ [z])
    (f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G w) :
    squierLoop x z B' B hw hu (inv f) = inv (squierLoop x z B B' hu hw f) := by
  refine (IsIso.eq_inv_of_hom_inv_id ?_)
  rw [← squierLoop_comp, IsIso.hom_inv_id, squierLoop_id]

theorem squierLoop_heq {u w u' w' : List α} {B B' : List (Block Q v)}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) (hw : w = ([x] ++ blockWord Q v B') ++ [z])
    (hu' : u' = ([x] ++ blockWord Q v B) ++ [z]) (hw' : w' = ([x] ++ blockWord Q v B') ++ [z])
    {f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G w}
    {f' : squierObject (wreathPresentation Q x z v) G u' ⟶
      squierObject (wreathPresentation Q x z v) G w'} (h : HEq f f') :
    squierLoop x z B B' hu hw f = squierLoop x z B B' hu' hw' f' := by
  subst hu hw hu' hw'
  rw [eq_of_heq h]

theorem basePath_nil : basePath x z (G := G) ([] : List (Block Q v)) = 𝟙 _ :=
  rmap_id _ _

theorem heq_eqToHom_comp {C : Type*} [Category C] {X Y Z : C} (h : X = Y) (f : Y ⟶ Z) :
    HEq (eqToHom h ≫ f) f := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

theorem heq_comp_eqToHom {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (h : Y = Z) :
    HEq (f ≫ eqToHom h) f := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

theorem heq_comp_of_left {C : Type*} [Category C] {X X' Z : C} {g : X ⟶ X'} (hX : X = X')
    (hg : HEq g (𝟙 X)) (f : X' ⟶ Z) : HEq (g ≫ f) f := by
  subst hX
  rw [eq_of_heq hg, Category.id_comp]

theorem heq_comp_of_right {C : Type*} [Category C] {X Y Y' : C} (f : X ⟶ Y) {g : Y ⟶ Y'}
    (hY : Y = Y') (hg : HEq g (𝟙 Y)) : HEq (f ≫ g) f := by
  subst hY
  rw [eq_of_heq hg, Category.comp_id]

theorem basePathInv_nil : basePathInv x z (G := G) ([] : List (Block Q v)) = 𝟙 _ := by
  have k := basePath_comp_inv (x := x) (z := z) (G := G) ([] : List (Block Q v))
  rw [basePath_nil] at k
  exact (Category.id_comp _).symm.trans k

theorem squierLoop_nil
    (f : squierObject (wreathPresentation Q x z v) G ([x] ++ [z]) ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ [z])) :
    squierLoop x z ([] : List (Block Q v)) [] rfl rfl f = f := by
  unfold squierLoop
  refine eq_of_heq ((heq_comp_of_left rfl (heq_of_eq basePath_nil) _).trans
    ((heq_eqToHom_comp _ _).trans ?_))
  exact (heq_of_eq (Category.assoc f _ _).symm).trans
    ((heq_comp_of_right _ rfl (heq_of_eq basePathInv_nil)).trans (heq_comp_eqToHom _ _))

end Squier

end

end B0196
