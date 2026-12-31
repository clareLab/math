module

public import B0196.Squier.Surjective
public import B0196.Identification.Theorem

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory
open Identification (Block blockWord word baseBlock Rigid)

noncomputable section

namespace Squier

section Functors

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)]

def leftTensorFunctor (P : Presentation α) (G : α → Type*) [∀ s, Group (G s)] (p : List α) :
    DiagramCategory P G ⥤ DiagramCategory P G where
  obj u := DiagramCategory.of P G (@HAppend.hAppend (List α) (List α) (List α) _ p u)
  map f := Quot.map (fun Δ => tensor (identity P G p) Δ)
    (fun _ _ h => Reduces.tensor_right _ h) f
  map_id u := Quot.sound (.iso (tensor_identity p u))
  map_comp f g := by
    induction f using Quot.ind
    induction g using Quot.ind
    exact Quot.sound (.iso (tensor_comp_right p _ _).symm.equivalent)

def rightTensorFunctor (P : Presentation α) (G : α → Type*) [∀ s, Group (G s)] (s : List α) :
    DiagramCategory P G ⥤ DiagramCategory P G where
  obj u := DiagramCategory.of P G (@HAppend.hAppend (List α) (List α) (List α) _ u s)
  map f := Quot.map (fun Δ => tensor Δ (identity P G s))
    (fun _ _ h => Reduces.tensor_left h _) f
  map_id u := Quot.sound (.iso (tensor_identity u s))
  map_comp f g := by
    induction f using Quot.ind
    induction g using Quot.ind
    exact Quot.sound (.iso (tensor_comp_left _ _ s).symm.equivalent)

def inclusionDiagramFunctor (Q : Presentation α) (G : α → Type*) [∀ s, Group (G s)] (x z : α)
    (v : List α) : DiagramCategory Q G ⥤ DiagramCategory (wreathPresentation Q x z v) G where
  obj u := DiagramCategory.of _ G (show List α from u)
  map f := Quot.map (fun Δ => inclusion (x := x) (z := z) (v := v) Δ)
    (fun _ _ h => Reduces.inclusion h) f
  map_id u := Quot.sound (.iso (inclusion_identity (show List α from u)))
  map_comp f g := by
    induction f using Quot.ind
    induction g using Quot.ind
    exact Quot.sound (.iso (inclusion_comp _ _))

end Functors

section Compat

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)]

theorem core_inv_hom {C : Type*} [Category C] {X Y : Core C} (f : X ⟶ Y) :
    (inv f).iso.hom = f.iso.inv := by
  rw [← Groupoid.inv_eq_inv]
  rfl

theorem heq_inv_of_heq_hom {C : Type*} [Category C] {X Y X' Y' : C} {a : X ≅ Y} {b : X' ≅ Y'}
    (hX : X = X') (hY : Y = Y') (h : HEq a.hom b.hom) : HEq a.inv b.inv := by
  subst hX hY
  have : a = b := Iso.ext (eq_of_heq h)
  rw [this]

theorem comparisonFunctor_map_arrowHom {P : Presentation α} {u w : List α}
    (e : SquierArrow P G u w) :
    (comparisonFunctor.map (arrowHom e)).iso.hom = homOf (arrowDiagram e) :=
  comparisonFree_map_squierMap e

theorem comparison_compat {P P' : Presentation α}
    (Φ : SquierGroupoid P G ⥤ SquierGroupoid P' G) (Ψ : DiagramCategory P G ⥤ DiagramCategory P' G)
    (hobj : ∀ u : List α, (comparisonFunctor.obj (Φ.obj (squierObject P G u))).of =
      Ψ.obj (comparisonFunctor.obj (squierObject P G u)).of)
    (harr : ∀ {u w : List α} (e : SquierArrow P G u w),
      HEq (comparisonFunctor.map (Φ.map (arrowHom e))).iso.hom
        (Ψ.map (comparisonFunctor.map (arrowHom e)).iso.hom))
    {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    HEq (comparisonFunctor.map (Φ.map f)).iso.hom (Ψ.map (comparisonFunctor.map f).iso.hom) := by
  induction f using hom_induction with
  | arrow e => exact harr e
  | inv_arrow e =>
    rw [CategoryTheory.Functor.map_inv, CategoryTheory.Functor.map_inv, core_inv_hom,
      CategoryTheory.Functor.map_inv, core_inv_hom]
    exact heq_inv_of_heq_hom (a := (comparisonFunctor.map (Φ.map (arrowHom e))).iso)
      (b := Ψ.mapIso (comparisonFunctor.map (arrowHom e)).iso) (hobj _) (hobj _) (harr e)
  | id u =>
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    change HEq (𝟙 _) (Ψ.map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    exact heq_id (hobj u)
  | comp f g hf hg =>
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    change HEq ((comparisonFunctor.map (Φ.map f)).iso.hom ≫
      (comparisonFunctor.map (Φ.map g)).iso.hom)
      (Ψ.map ((comparisonFunctor.map f).iso.hom ≫ (comparisonFunctor.map g).iso.hom))
    rw [CategoryTheory.Functor.map_comp]
    exact heq_comp (hobj _) (hobj _) (hobj _) hf hg

end Compat


section Diagrams

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

theorem prod_eta_one {β γ : Type*} [Monoid γ] (t : β × γ) : (t.1, (1 : γ) * t.2) = t := by
  rw [one_mul]

theorem tensor_identity_straight (p w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    (tensor (identity P G p) (straight G P w g)).Equivalent
      (straight G P (p ++ w) (leftLabel p g)) := by
  refine ⟨finCongr rfl, fun k => Fin.elim0 k, fun u v X Y => ?_⟩
  rw [incidence_straight_iff, incidence_tensor, incidence_identity, incidence_straight_iff]
  simp only [shiftColours, List.length_append]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have k := h i (by have := i.isLt; omega)
      rw [colourOf_leftLabel, ite_eq_left i.isLt, prod_eta_one] at k
      exact k
    · have k := h (p.length + i) (by omega)
      rw [colourOf_leftLabel, ite_eq_right (by omega), Nat.add_sub_cancel_left] at k
      exact k
  · intro h i hi
    rw [colourOf_leftLabel]
    split_ifs with hp
    · rw [h.1 ⟨i, hp⟩, prod_eta_one]
    · obtain ⟨j, rfl⟩ : ∃ j, i = p.length + j := ⟨i - p.length, by omega⟩
      rw [Nat.add_sub_cancel_left]
      exact h.2 j (by omega)

theorem tensor_straight_identity (w s : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    (tensor (straight G P w g) (identity P G s)).Equivalent
      (straight G P (w ++ s) (rightLabel s g)) := by
  refine ⟨finCongr rfl, fun k => Fin.elim0 k, fun u v X Y => ?_⟩
  rw [incidence_straight_iff, incidence_tensor, incidence_identity, incidence_straight_iff]
  simp only [shiftColours, List.length_append]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · have k := h i (by omega)
      rw [colourOf_rightLabel, ite_eq_left hi] at k
      exact k
    · have k := h (w.length + i) (by have := i.isLt; omega)
      rw [colourOf_rightLabel, ite_eq_right (by omega), prod_eta_one] at k
      exact k
  · intro h i hi
    rw [colourOf_rightLabel]
    split_ifs with hw
    · exact h.1 i hw
    · obtain ⟨j, rfl⟩ : ∃ j, i = w.length + j := ⟨i - w.length, by omega⟩
      rw [h.2 ⟨j, by omega⟩, prod_eta_one]

theorem recast_elementary_left (p a b : List α) (r : P.Name) {u w u' w' : List α}
    (h₁ : p ++ a ++ P.input (r, true) ++ b = u) (h₂ : p ++ a ++ P.output (r, true) ++ b = w)
    (h₃ : a ++ P.input (r, true) ++ b = u') (h₄ : a ++ P.output (r, true) ++ b = w') :
    HEquivalent (recast (elementary (p ++ a) b P G (r, true)) h₁ h₂)
      (tensor (identity P G p) (recast (elementary a b P G (r, true)) h₃ h₄)) := by
  refine (hEquivalent_recast_elementary _ _ _ _ _).trans ?_
  refine HEquivalent.symm (((HEquivalent.refl _).tensor ((hEquivalent_recast_elementary _ _ _ _
    _).trans (tensor_nil_right _).symm)).trans ((whisker_whisker p [] a b _).trans ?_))
  exact Identification.whisker_congr_length rfl (by simp) _

theorem recast_elementary_right (a b s : List α) (r : P.Name) {u w u' w' : List α}
    (h₁ : a ++ P.input (r, true) ++ (b ++ s) = u) (h₂ : a ++ P.output (r, true) ++ (b ++ s) = w)
    (h₃ : a ++ P.input (r, true) ++ b = u') (h₄ : a ++ P.output (r, true) ++ b = w') :
    HEquivalent (recast (elementary a (b ++ s) P G (r, true)) h₁ h₂)
      (tensor (recast (elementary a b P G (r, true)) h₃ h₄) (identity P G s)) := by
  refine (hEquivalent_recast_elementary _ _ _ _ _).trans ?_
  refine HEquivalent.symm ((((hEquivalent_recast_elementary _ _ _ _ _).tensor
    (HEquivalent.refl _)).trans (tensor_nil_left _).symm).trans
      ((whisker_whisker [] s a b _).trans ?_))
  exact Identification.whisker_congr_length (by simp) rfl _

end Diagrams

section Contexts

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)]

theorem comparison_lmap {P : Presentation α} (p : List α) {u w : List α}
    (f : squierObject P G u ⟶ squierObject P G w) :
    (comparisonFunctor.map (lmap p f)).iso.hom =
      (leftTensorFunctor P G p).map (comparisonFunctor.map f).iso.hom := by
  refine eq_of_heq (comparison_compat (leftContext p) (leftTensorFunctor P G p) (fun _ => rfl)
    (fun e => ?_) f)
  change HEq (comparisonFunctor.map (lmap p (arrowHom e))).iso.hom _
  rw [lmap_arrowHom]
  cases e with
  | edge a b r hu hw =>
    change HEq (comparisonFunctor.map
      (arrowHom (SquierArrow.edge (G := G) (p ++ a) b r _ _))).iso.hom
      ((leftTensorFunctor P G p).map
        (comparisonFunctor.map (arrowHom (SquierArrow.edge (G := G) a b r hu hw))).iso.hom)
    rw [comparisonFunctor_map_arrowHom, comparisonFunctor_map_arrowHom, arrowDiagram_edge,
      arrowDiagram_edge]
    exact heq_of_eq (homOf_eq (.iso (recast_elementary_left p a b r _ _ _ _).equivalent))
  | loop g =>
    change HEq (comparisonFunctor.map
      (arrowHom (SquierArrow.loop (P := P) _ (leftLabel p g)))).iso.hom
      ((leftTensorFunctor P G p).map
        (comparisonFunctor.map (arrowHom (SquierArrow.loop (P := P) _ g))).iso.hom)
    rw [comparisonFunctor_map_arrowHom, comparisonFunctor_map_arrowHom]
    exact heq_of_eq (homOf_eq (.iso (tensor_identity_straight p _ g).symm))

theorem comparison_rmap {P : Presentation α} (s : List α) {u w : List α}
    (f : squierObject P G u ⟶ squierObject P G w) :
    (comparisonFunctor.map (rmap s f)).iso.hom =
      (rightTensorFunctor P G s).map (comparisonFunctor.map f).iso.hom := by
  refine eq_of_heq (comparison_compat (rightContext s) (rightTensorFunctor P G s) (fun _ => rfl)
    (fun e => ?_) f)
  change HEq (comparisonFunctor.map (rmap s (arrowHom e))).iso.hom _
  rw [rmap_arrowHom]
  cases e with
  | edge a b r hu hw =>
    change HEq (comparisonFunctor.map
      (arrowHom (SquierArrow.edge (G := G) a (b ++ s) r _ _))).iso.hom
      ((rightTensorFunctor P G s).map
        (comparisonFunctor.map (arrowHom (SquierArrow.edge (G := G) a b r hu hw))).iso.hom)
    rw [comparisonFunctor_map_arrowHom, comparisonFunctor_map_arrowHom, arrowDiagram_edge,
      arrowDiagram_edge]
    exact heq_of_eq (homOf_eq (.iso (recast_elementary_right a b s r _ _ _ _).equivalent))
  | loop g =>
    change HEq (comparisonFunctor.map
      (arrowHom (SquierArrow.loop (P := P) _ (rightLabel s g)))).iso.hom
      ((rightTensorFunctor P G s).map
        (comparisonFunctor.map (arrowHom (SquierArrow.loop (P := P) _ g))).iso.hom)
    rw [comparisonFunctor_map_arrowHom, comparisonFunctor_map_arrowHom]
    exact heq_of_eq (homOf_eq (.iso (tensor_straight_identity _ s g).symm))

theorem comparison_imap {Q : Presentation α} {x z : α} {v : List α} {u w : List α}
    (f : squierObject Q G u ⟶ squierObject Q G w) :
    (comparisonFunctor.map (imap (x := x) (z := z) (v := v) f)).iso.hom =
      (inclusionDiagramFunctor Q G x z v).map (comparisonFunctor.map f).iso.hom := by
  refine eq_of_heq (comparison_compat inclusionFunctor (inclusionDiagramFunctor Q G x z v)
    (fun _ => rfl) (fun e => ?_) f)
  change HEq (comparisonFunctor.map (imap (x := x) (z := z) (v := v) (arrowHom e))).iso.hom _
  rw [imap_arrowHom]
  cases e with
  | edge a b r hu hw =>
    change HEq (comparisonFunctor.map
      (arrowHom (SquierArrow.edge (G := G)
      (P := wreathPresentation Q x z v) a b (WreathName.inner r) hu hw))).iso.hom
      ((inclusionDiagramFunctor Q G x z v).map
        (comparisonFunctor.map (arrowHom (SquierArrow.edge (G := G) a b r hu hw))).iso.hom)
    rw [comparisonFunctor_map_arrowHom, comparisonFunctor_map_arrowHom, arrowDiagram_edge (P := Q)]
    refine (heq_of_eq (congrArg homOf (arrowDiagram_edge (P := wreathPresentation Q x z v)
      (G := G) a b (WreathName.inner r) hu hw))).trans ?_
    refine heq_of_eq (homOf_eq (.iso ?_))
    exact ((hEquivalent_recast _ _ _).trans ((Equivalent.hEquivalent
      (inclusion_elementary a b (r, true)).symm).trans
        (HEquivalent.inclusion (hEquivalent_recast _ _ _).symm))).equivalent
  | loop g =>
    change HEq (comparisonFunctor.map
      (arrowHom (SquierArrow.loop
      (P := wreathPresentation Q x z v) _ g))).iso.hom
      ((inclusionDiagramFunctor Q G x z v).map
        (comparisonFunctor.map (arrowHom (SquierArrow.loop (P := Q) _ g))).iso.hom)
    rw [comparisonFunctor_map_arrowHom, comparisonFunctor_map_arrowHom]
    refine heq_of_eq (homOf_eq (.iso ⟨Equiv.refl _, fun k => Fin.elim0 k, fun c₁ c₂ X Y => ?_⟩))
    change (inclusion (straight G Q _ g)).Incidence c₁ c₂ X Y ↔
      (straight G (wreathPresentation Q x z v) _ g).Incidence c₁ c₂ X Y
    exact (incidence_straight (P := Q) g c₁ c₂ X Y).trans
      (incidence_straight (P := wreathPresentation Q x z v) g c₁ c₂ X Y).symm

end Contexts

end Squier

end

end B0196
