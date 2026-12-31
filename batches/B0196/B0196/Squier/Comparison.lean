module

public import B0196.Identification.Paths
public import B0196.Pictures.Labels
public import Mathlib.CategoryTheory.Core

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory

noncomputable section

namespace Squier

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

theorem arrowDiagram_edge {u w : List α} (a b : List α) (r : P.Name)
    (hu : u = a ++ P.lhs r ++ b) (hw : w = a ++ P.rhs r ++ b) :
    arrowDiagram (SquierArrow.edge (G := G) a b r hu hw) =
      recast (elementary a b P G (r, true)) hu.symm hw.symm := by
  subst hu hw
  rfl

theorem reverseDiagram_edge {u w : List α} (a b : List α) (r : P.Name)
    (hu : u = a ++ P.lhs r ++ b) (hw : w = a ++ P.rhs r ++ b) :
    reverseDiagram (SquierArrow.edge (G := G) a b r hu hw) =
      recast (elementary a b P G (r, false)) hw.symm hu.symm := by
  subst hu hw
  rfl

omit [∀ s, Group (G s)] in
@[simp]
theorem length_labelList (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    (labelList w g).length = w.length := by
  simp [labelList]

theorem colourOf_eq_getElem? (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) (i : ℕ) :
    colourOf g i = (((labelList w g)[i]?).map coordinate).getD 1 := by
  unfold colourOf labelList
  by_cases h : i < w.length
  · simp [h]
  · simp [h]

theorem straight_comp_inv (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    ((straight G P w g).comp (straight G P w g⁻¹)).Equivalent (identity P G w) := by
  have h := (isComposite_straight P G w g g⁻¹).equivalent
  rw [mul_inv_cancel] at h
  exact h

theorem straight_inv_comp (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    ((straight G P w g⁻¹).comp (straight G P w g)).Equivalent (identity P G w) := by
  have h := (isComposite_straight P G w g⁻¹ g).equivalent
  rw [inv_mul_cancel] at h
  exact h

theorem hEquivalent_identity_split (a b c : List α) (h : a.length = b.length + c.length) :
    HEquivalent (identity P G a) (tensor (identity P G b) (identity P G c)) :=
  (hEquivalent_identity (by simp [h])).trans (hEquivalent_tensor_identity b c).symm

theorem hEquivalent_recast_elementary {u w : List α} (p s : List α) (q : P.Name × Bool)
    (h : p ++ P.input q ++ s = u) (h' : p ++ P.output q ++ s = w) :
    HEquivalent (recast (elementary p s P G q) h h')
      (tensor (identity P G p) (tensor (elementary [] [] P G q) (identity P G s))) :=
  (hEquivalent_recast _ _ _).trans (elementary_hEquivalent p s q)

theorem square_equivalent {u m m' w : List α} (a b c : List α) (r r' : P.Name)
    (h₁ : u = a ++ P.lhs r ++ (b ++ P.lhs r' ++ c))
    (h₂ : m = a ++ P.rhs r ++ (b ++ P.lhs r' ++ c))
    (h₃ : m = a ++ P.rhs r ++ b ++ P.lhs r' ++ c)
    (h₄ : w = a ++ P.rhs r ++ b ++ P.rhs r' ++ c)
    (h₅ : u = a ++ P.lhs r ++ b ++ P.lhs r' ++ c)
    (h₆ : m' = a ++ P.lhs r ++ b ++ P.rhs r' ++ c)
    (h₇ : m' = a ++ P.lhs r ++ (b ++ P.rhs r' ++ c))
    (h₈ : w = a ++ P.rhs r ++ (b ++ P.rhs r' ++ c)) :
    ((recast (elementary a (b ++ P.lhs r' ++ c) P G (r, true)) h₁.symm h₂.symm).comp
      (recast (elementary (a ++ P.rhs r ++ b) c P G (r', true)) h₃.symm h₄.symm)).Equivalent
    ((recast (elementary (a ++ P.lhs r ++ b) c P G (r', true)) h₅.symm h₆.symm).comp
      (recast (elementary a (b ++ P.rhs r' ++ c) P G (r, true)) h₇.symm h₈.symm)) := by
  set E := elementary [] [] P G (r, true)
  set E' := elementary [] [] P G (r', true)
  set Δ := tensor E (identity P G b)
  set Γ := tensor E' (identity P G c)
  have k₁ : HEquivalent (recast (elementary a (b ++ P.lhs r' ++ c) P G (r, true)) h₁.symm h₂.symm)
      (tensor (identity P G a) (tensor Δ (identity P G (([] ++ P.input (r', true) ++ []) ++ c)))) :=
    (hEquivalent_recast_elementary _ _ _ _ _).trans ((HEquivalent.refl _).tensor
      (((HEquivalent.refl E).tensor (hEquivalent_identity_split _ _ _
        (by simp [Presentation.input]))).trans (tensor_assoc _ _ _).symm))
  have k₂ : HEquivalent (recast (elementary (a ++ P.rhs r ++ b) c P G (r', true)) h₃.symm h₄.symm)
      (tensor (identity P G a) (tensor (identity P G (([] ++ P.output (r, true) ++ []) ++ b)) Γ)) :=
    (hEquivalent_recast_elementary _ _ _ _ _).trans
      (((hEquivalent_identity_split _ _ _ (by simp [Presentation.output])).tensor
        (HEquivalent.refl Γ)).trans (tensor_assoc _ _ _))
  have k₃ : HEquivalent (recast (elementary (a ++ P.lhs r ++ b) c P G (r', true)) h₅.symm h₆.symm)
      (tensor (identity P G a) (tensor (identity P G (([] ++ P.input (r, true) ++ []) ++ b)) Γ)) :=
    (hEquivalent_recast_elementary _ _ _ _ _).trans
      (((hEquivalent_identity_split _ _ _ (by simp [Presentation.input])).tensor
        (HEquivalent.refl Γ)).trans (tensor_assoc _ _ _))
  have k₄ : HEquivalent (recast (elementary a (b ++ P.rhs r' ++ c) P G (r, true)) h₇.symm h₈.symm)
      (tensor (identity P G a)
        (tensor Δ (identity P G (([] ++ P.output (r', true) ++ []) ++ c)))) :=
    (hEquivalent_recast_elementary _ _ _ _ _).trans ((HEquivalent.refl _).tensor
      (((HEquivalent.refl E).tensor (hEquivalent_identity_split _ _ _
        (by simp [Presentation.output]))).trans (tensor_assoc _ _ _).symm))
  refine HEquivalent.equivalent (((k₁.comp k₂).trans ?_).trans (k₃.comp k₄).symm)
  exact (tensor_comp_right a _ _).trans (((HEquivalent.refl _).tensor (interchange Δ Γ)).trans
    (tensor_comp_right a _ _).symm)

theorem cylinder_equivalent {u w : List α} (a b : List α) (r : P.Name)
    (hu : u = a ++ P.lhs r ++ b) (hw : w = a ++ P.rhs r ++ b)
    (g : ∀ i : Fin u.length, G (u.get i)) (g' : ∀ i : Fin w.length, G (w.get i))
    (k : ∀ i : Fin a.length, G (a.get i)) (l : ∀ i : Fin b.length, G (b.get i))
    (hg : labelList u g = labelList a k ++ (P.lhs r).map (fun s => ⟨s, 1⟩) ++ labelList b l)
    (hg' : labelList w g' = labelList a k ++ (P.rhs r).map (fun s => ⟨s, 1⟩) ++ labelList b l) :
    ((recast (elementary a b P G (r, true)) hu.symm hw.symm).comp (straight G P w g')).Equivalent
      ((straight G P u g).comp (recast (elementary a b P G (r, true)) hu.symm hw.symm)) := by
  have hin : P.input (r, true) = P.lhs r := rfl
  have hout : P.output (r, true) = P.rhs r := rfl
  have la := length_labelList a k
  have e₁ : (labelList a k ++ (P.lhs r).map (fun s => (⟨s, 1⟩ : (s : α) × G s))).length =
      a.length + (P.lhs r).length := by
    simp only [List.length_append, List.length_map, la]
  have e₂ : (labelList a k ++ (P.rhs r).map (fun s => (⟨s, 1⟩ : (s : α) × G s))).length =
      a.length + (P.rhs r).length := by
    simp only [List.length_append, List.length_map, la]
  refine (straight_comp_recast_elementary a b (r, true) hu.symm hw.symm g g' ?_ ?_ ?_ ?_).symm
  · intro i hi
    rw [colourOf_eq_getElem?, colourOf_eq_getElem?, hg, hg',
      List.getElem?_append_left (by rw [e₁]; omega), List.getElem?_append_left (by rw [la]; omega),
      List.getElem?_append_left (by rw [e₂]; omega), List.getElem?_append_left (by rw [la]; omega)]
  · intro i hi
    rw [hin] at hi
    rw [colourOf_eq_getElem?, hg, List.getElem?_append_left (by rw [e₁]; omega),
      List.getElem?_append_right (by rw [la]; omega), la, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hi]
    exact coordinate_one _
  · intro i hi
    rw [hout] at hi
    rw [colourOf_eq_getElem?, hg', List.getElem?_append_left (by rw [e₂]; omega),
      List.getElem?_append_right (by rw [la]; omega), la, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hi]
    exact coordinate_one _
  · intro i hi
    rw [hin, hout, colourOf_eq_getElem?, colourOf_eq_getElem?, hg, hg',
      List.getElem?_append_right (by rw [e₁]; omega),
      List.getElem?_append_right (by rw [e₂]; omega), e₁, e₂, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]

def DiagramCategory (_P : Presentation α) (_G : α → Type*) : Type _ := List α

def DiagramCategory.of (P : Presentation α) (G : α → Type*) (u : List α) : DiagramCategory P G :=
  u

instance : Category (DiagramCategory P G) where
  Hom u w := Quot (fun Δ Γ : Diagram P G u w => Δ.Reduces Γ)
  id u := Quot.mk _ (identity P G u)
  comp f g := Quot.map₂ Diagram.comp (fun Δ _ _ h => h.comp_left Δ) (fun _ _ Γ h => h.comp_right Γ)
    f g
  id_comp f := by
    induction f using Quot.ind with
    | mk Δ => exact Quot.sound (.iso (identity_comp Δ))
  comp_id f := by
    induction f using Quot.ind with
    | mk Δ => exact Quot.sound (.iso (comp_identity Δ))
  assoc f g h := by
    induction f using Quot.ind
    induction g using Quot.ind
    induction h using Quot.ind
    exact Quot.sound (.iso (comp_assoc _ _ _))

def homOf {u w : List α} (Δ : Diagram P G u w) :
    DiagramCategory.of P G u ⟶ DiagramCategory.of P G w :=
  Quot.mk _ Δ

theorem homOf_comp {u v w : List α} (Δ : Diagram P G u v) (Γ : Diagram P G v w) :
    homOf Δ ≫ homOf Γ = homOf (Δ.comp Γ) :=
  rfl

theorem homOf_eq {u w : List α} {Δ Γ : Diagram P G u w} (h : Δ.Reduces Γ) :
    homOf Δ = homOf Γ :=
  Quot.sound h

theorem homOf_identity (u : List α) : homOf (identity P G u) = 𝟙 (DiagramCategory.of P G u) :=
  rfl

def arrowIso {u w : List α} (e : SquierArrow P G u w) :
    DiagramCategory.of P G u ≅ DiagramCategory.of P G w where
  hom := homOf (arrowDiagram e)
  inv := homOf (reverseDiagram e)
  hom_inv_id := by
    cases e with
    | edge a b r hu hw =>
      rw [arrowDiagram_edge, reverseDiagram_edge, homOf_comp, ← homOf_identity]
      exact homOf_eq (Identification.recast_cancel (Identification.elementary_comp_reverse a b r)
        hu.symm hw.symm)
    | loop g =>
      rw [homOf_comp, ← homOf_identity]
      exact homOf_eq (.iso (straight_comp_inv _ g))
  inv_hom_id := by
    cases e with
    | edge a b r hu hw =>
      rw [arrowDiagram_edge, reverseDiagram_edge, homOf_comp, ← homOf_identity]
      exact homOf_eq (Identification.recast_cancel (Identification.elementary_reverse_comp a b r)
        hw.symm hu.symm)
    | loop g =>
      rw [homOf_comp, ← homOf_identity]
      exact homOf_eq (.iso (straight_inv_comp _ g))

def comparisonPrefunctor : SquierVertex P G ⥤q Core (DiagramCategory P G) where
  obj u := ⟨DiagramCategory.of P G u⟩
  map e := ⟨arrowIso e⟩

def comparisonFree : Quiver.FreeGroupoid (SquierVertex P G) ⥤ Core (DiagramCategory P G) :=
  Quiver.FreeGroupoid.lift comparisonPrefunctor

theorem comparisonFree_map_squierMap {u w : List α} (e : SquierArrow P G u w) :
    (comparisonFree.map (squierMap e)).iso.hom = homOf (arrowDiagram e) := by
  change (𝟙 _ ≫ comparisonPrefunctor.map e).iso.hom = _
  rw [Category.id_comp]
  rfl

theorem comparisonFree_map_inv_squierMap {u w : List α} (e : SquierArrow P G u w) :
    (comparisonFree.map (inv (squierMap e))).iso.hom = homOf (reverseDiagram e) := by
  rw [CategoryTheory.Functor.map_inv, ← Groupoid.inv_eq_inv]
  change (𝟙 _ ≫ comparisonPrefunctor.map e).iso.inv = _
  rw [Category.id_comp]
  rfl

theorem comparisonFree_map_comp_hom {u v w : List α} (e : SquierArrow P G u v)
    (e' : SquierArrow P G v w) :
    (comparisonFree.map (squierMap e ≫ squierMap e')).iso.hom =
      homOf ((arrowDiagram e).comp (arrowDiagram e')) := by
  rw [CategoryTheory.Functor.map_comp]
  change (comparisonFree.map (squierMap e)).iso.hom ≫ (comparisonFree.map (squierMap e')).iso.hom =
    _
  rw [comparisonFree_map_squierMap, comparisonFree_map_squierMap]
  rfl

theorem comparisonFree_rel {X Y : Quiver.FreeGroupoid (SquierVertex P G)} (f₁ f₂ : X ⟶ Y)
    (h : squierRel P G f₁ f₂) : comparisonFree.map f₁ = comparisonFree.map f₂ := by
  apply Core.hom_ext
  cases h with
  | square a b c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    rw [comparisonFree_map_comp_hom, comparisonFree_map_comp_hom]
    refine homOf_eq ?_
    rw [arrowDiagram_edge, arrowDiagram_edge, arrowDiagram_edge, arrowDiagram_edge]
    exact .iso (square_equivalent a b c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
  | loopMul w g k =>
    rw [comparisonFree_map_comp_hom, comparisonFree_map_squierMap]
    exact homOf_eq (Reduces.iso (isComposite_straight P G w g k).equivalent)
  | cylinder a b r hu hw g g' k l hg hg' =>
    rw [comparisonFree_map_comp_hom, comparisonFree_map_comp_hom]
    refine homOf_eq ?_
    rw [arrowDiagram_edge]
    exact .iso (cylinder_equivalent a b r hu hw g g' k l hg hg')

def comparisonFunctor : SquierGroupoid P G ⥤ Core (DiagramCategory P G) :=
  CategoryTheory.Quotient.lift (squierRel P G) comparisonFree
    (fun _ _ f₁ f₂ h => comparisonFree_rel f₁ f₂ h)

def pathHom {u w : Quiver.Symmetrify (SquierVertex P G)} (γ : Quiver.Path u w) :
    (Quiver.FreeGroupoid.of (SquierVertex P G)).obj u ⟶
      (Quiver.FreeGroupoid.of (SquierVertex P G)).obj w :=
  Quot.mk _ γ

theorem comparisonFree_map_pathHom {u w : Quiver.Symmetrify (SquierVertex P G)}
    (γ : Quiver.Path u w) :
    (comparisonFree.map (pathHom γ)).iso.hom = homOf (pathDiagram γ) := by
  induction γ with
  | nil =>
    rw [pathDiagram]
    rfl
  | cons p e ih =>
    rcases e with e | e
    · have h₁ : (comparisonFree.map (pathHom (p.cons (.inl e)))).iso.hom =
          (comparisonFree.map (pathHom p)).iso.hom ≫ homOf (arrowDiagram e) := rfl
      rw [h₁, ih, pathDiagram]
      rfl
    · have h₁ : (comparisonFree.map (pathHom (p.cons (.inr e)))).iso.hom =
          (comparisonFree.map (pathHom p)).iso.hom ≫ homOf (reverseDiagram e) := rfl
      rw [h₁, ih, pathDiagram]
      rfl

theorem readable_arrowDiagram {u w : List α} (e : SquierArrow P G u w) :
    (arrowDiagram e).Readable .planar := by
  cases e with
  | edge a b r hu hw =>
    rw [arrowDiagram_edge]
    exact Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _
  | loop g => exact readable_straight G _ g

theorem readable_reverseDiagram {u w : List α} (e : SquierArrow P G u w) :
    (reverseDiagram e).Readable .planar := by
  cases e with
  | edge a b r hu hw =>
    rw [reverseDiagram_edge]
    exact Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _
  | loop g => exact readable_straight G _ g⁻¹

theorem readable_pathDiagram {u w : Quiver.Symmetrify (SquierVertex P G)}
    (γ : Quiver.Path u w) : (pathDiagram γ).Readable .planar := by
  induction γ with
  | nil =>
    rw [pathDiagram]
    exact readable_straight G _ 1
  | cons p e ih =>
    rcases e with e | e
    · rw [pathDiagram]
      exact ih.comp (readable_arrowDiagram e)
    · rw [pathDiagram]
      exact ih.comp (readable_reverseDiagram e)

variable (hP : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
include hP

def classValue {u : List α} (f : DiagramCategory.of P G u ⟶ DiagramCategory.of P G u) :
    DiagramGroup P G u :=
  Quot.lift (fun Δ => (PresentedGroup.of Δ : DiagramGroup P G u))
    (fun Δ Γ (h : Δ.Reduces Γ) => h.of_eq hP) f

theorem classValue_homOf {u : List α} (Δ : Diagram P G u u) :
    classValue hP (homOf Δ) = PresentedGroup.of Δ :=
  rfl

def comparisonHom (w : List α) :
    (squierObject P G w ⟶ squierObject P G w) →* DiagramGroup P G w where
  toFun f := classValue hP (comparisonFunctor.map f).iso.hom
  map_one' := by
    change classValue hP (comparisonFunctor.map (𝟙 _)).iso.hom = 1
    rw [CategoryTheory.Functor.map_id]
    exact of_identity
  map_mul' f g := by
    change classValue hP (comparisonFunctor.map (f ≫ g)).iso.hom =
      classValue hP (comparisonFunctor.map f).iso.hom *
        classValue hP (comparisonFunctor.map g).iso.hom
    rw [CategoryTheory.Functor.map_comp]
    change classValue hP ((comparisonFunctor.map f).iso.hom ≫ (comparisonFunctor.map g).iso.hom) =
      _
    obtain ⟨Δ, hΔ⟩ := Quot.exists_rep (comparisonFunctor.map f).iso.hom
    obtain ⟨Γ, hΓ⟩ := Quot.exists_rep (comparisonFunctor.map g).iso.hom
    rw [← hΔ, ← hΓ]
    exact ((isComposite_comp Δ Γ).of_mul).symm

theorem comparisonHom_squierClass {w : List α}
    (γ : @Quiver.Path (Quiver.Symmetrify (SquierVertex P G)) _ w w) :
    comparisonHom hP w (squierClass γ) = PresentedGroup.of (pathDiagram γ) := by
  have h := comparisonFree_map_pathHom γ
  change classValue hP (comparisonFree.map (pathHom γ)).iso.hom = _
  exact (congrArg (classValue hP) h).trans (classValue_homOf hP _)

theorem comparisonHom_mem (w : List α) (f : squierObject P G w ⟶ squierObject P G w) :
    comparisonHom hP w f ∈ pictureProduct P G .planar w := by
  induction f using Quot.ind with
  | mk m =>
    induction m using Quot.ind with
    | mk γ =>
      have h := comparisonHom_squierClass hP (w := w) γ
      exact (congrArg (fun t => t ∈ pictureProduct P G .planar w) h).mpr
        (Subgroup.subset_closure ⟨_, readable_pathDiagram γ, rfl⟩)

def comparison (w : List α) :
    (squierObject P G w ⟶ squierObject P G w) →* pictureProduct P G .planar w :=
  (comparisonHom hP w).codRestrict _ (comparisonHom_mem hP w)

theorem isSquierComparison (w : List α) : IsSquierComparison P G w (comparison hP w) :=
  fun γ => comparisonHom_squierClass hP γ

omit hP in
theorem exists_free_morphism {a b : List α} (Δ : Diagram P G a b) (hΔ : Δ.Readable .planar) :
    ∃ m : (Quiver.FreeGroupoid.of (SquierVertex P G)).obj a ⟶
      (Quiver.FreeGroupoid.of (SquierVertex P G)).obj b,
      (comparisonFree.map m).iso.hom = homOf Δ := by
  induction hΔ with
  | permutation Δ σ hp hg =>
    obtain ⟨hb, l, hl⟩ := straight_isomorphic Δ σ hp hg
    subst hb
    refine ⟨squierMap (SquierArrow.loop _ l), ?_⟩
    rw [comparisonFree_map_squierMap]
    exact homOf_eq (Reduces.iso (Isomorphic.equivalent hl))
  | elementary Δ he =>
    obtain ⟨p, s, ⟨r, d⟩, rfl, rfl, hc, hr, hl, hedge⟩ := he
    have hiso := elementary_isomorphic p s (r, d) Δ hc hr hl hedge
    cases d with
    | true =>
      refine ⟨squierMap (SquierArrow.edge (G := G) p s r rfl rfl), ?_⟩
      rw [comparisonFree_map_squierMap]
      exact homOf_eq (Reduces.iso (Isomorphic.equivalent hiso))
    | false =>
      refine ⟨inv (squierMap (SquierArrow.edge (G := G) p s r rfl rfl)), ?_⟩
      rw [comparisonFree_map_inv_squierMap]
      exact homOf_eq (Reduces.iso (Isomorphic.equivalent hiso))
  | composite Δ₁ Δ₂ Δ _ _ hc ih₁ ih₂ =>
    obtain ⟨m₁, h₁⟩ := ih₁
    obtain ⟨m₂, h₂⟩ := ih₂
    refine ⟨m₁ ≫ m₂, ?_⟩
    rw [CategoryTheory.Functor.map_comp]
    change (comparisonFree.map m₁).iso.hom ≫ (comparisonFree.map m₂).iso.hom = _
    rw [h₁, h₂]
    exact (homOf_comp _ _).trans (homOf_eq (Reduces.iso hc.equivalent))

theorem comparison_surjective (w : List α) :
    Function.Surjective (comparison (G := G) hP w) := by
  have key : pictureProduct P G .planar w ≤ (comparisonHom hP w).range := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    obtain ⟨m, hm⟩ := exists_free_morphism Λ hΛ
    refine ⟨(CategoryTheory.Quotient.functor (squierRel P G)).map m, ?_⟩
    change classValue hP (comparisonFree.map m).iso.hom = _
    exact (congrArg (classValue hP) hm).trans (classValue_homOf hP _)
  intro y
  obtain ⟨f, hf⟩ := key y.2
  exact ⟨f, Subtype.ext hf⟩

theorem exists_comparison (w : List α) :
    ∃ c : (squierObject P G w ⟶ squierObject P G w) →* pictureProduct P G .planar w,
      IsSquierComparison P G w c ∧ Function.Surjective c :=
  ⟨comparison hP w, isSquierComparison hP w, comparison_surjective hP w⟩

end Squier

end

end B0196
