module

public import B0196.Squier.Compatibility

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory
open Identification (Block blockWord word baseBlock Rigid)

noncomputable section

namespace Squier

section Generic

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

theorem comparisonFunctor_map_comp_hom {u v w : List α}
    (f : squierObject P G u ⟶ squierObject P G v) (g : squierObject P G v ⟶ squierObject P G w) :
    (comparisonFunctor.map (f ≫ g)).iso.hom =
      (comparisonFunctor.map f).iso.hom ≫ (comparisonFunctor.map g).iso.hom := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem comparisonFunctor_map_inv_hom {u w : List α}
    (f : squierObject P G u ⟶ squierObject P G w) :
    (comparisonFunctor.map (inv f)).iso.hom = (comparisonFunctor.map f).iso.inv := by
  rw [CategoryTheory.Functor.map_inv, core_inv_hom]

theorem comparisonFunctor_map_arrowHom_inv {u w : List α} (e : SquierArrow P G u w) :
    (comparisonFunctor.map (arrowHom e)).iso.inv = homOf (reverseDiagram e) := by
  change (𝟙 _ ≫ comparisonPrefunctor.map e).iso.inv = _
  rw [Category.id_comp]
  rfl

theorem comparisonHom_loopHom (hP : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) {w : List α}
    (g : ∀ i : Fin w.length, G (w.get i)) :
    comparisonHom hP w (loopHom w g) = PresentedGroup.of (straight G P w g) := by
  change classValue hP (comparisonFunctor.map (arrowHom (SquierArrow.loop w g))).iso.hom = _
  rw [comparisonFunctor_map_arrowHom]
  rfl

theorem comparison_unique {w : List α}
    {c c' : (squierObject P G w ⟶ squierObject P G w) →* pictureProduct P G .planar w}
    (hc : IsSquierComparison P G w c) (hc' : IsSquierComparison P G w c') : c = c' := by
  ext f
  induction f using Quot.ind with
  | mk m =>
    induction m using Quot.ind with
    | mk γ => exact (hc γ).trans (hc' γ).symm

end Generic

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

theorem shiftLoop_eq : shiftLoop Q x z v (G := G) =
    lmap [x] (rightEdge Q x z v) ≫ rmap [z] (leftEdgeInv Q x z v) :=
  eq_of_heq (hcomp rfl rfl rfl HEq.rfl (heq_eqToHom_comp _ _))

theorem comparison_leftEdge :
    (comparisonFunctor.map (leftEdge Q x z v (G := G))).iso.hom =
      homOf (Identification.leftCell Q x z v) :=
  (comparisonFunctor_map_arrowHom _).trans (congrArg homOf (arrowDiagram_edge _ _ _ _ _))

theorem comparison_leftEdgeInv :
    (comparisonFunctor.map (leftEdgeInv Q x z v (G := G))).iso.hom =
      homOf (Identification.leftCellInv Q x z v) :=
  (comparisonFunctor_map_inv_hom _).trans ((comparisonFunctor_map_arrowHom_inv _).trans
    (congrArg homOf (reverseDiagram_edge _ _ _ _ _)))

theorem comparison_rightEdge :
    (comparisonFunctor.map (rightEdge Q x z v (G := G))).iso.hom =
      homOf (Identification.rightCell Q x z v) :=
  (comparisonFunctor_map_arrowHom _).trans (congrArg homOf (arrowDiagram_edge _ _ _ _ _))


theorem comparison_coordinate (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
    (L : squierVertexGroup Q G v) :
    comparisonHom (Identification.nonempty_sides Q x z v hQ) ([x] ++ [z]) (coordinate x z 0 L) =
      Identification.coordinate (x := x) (z := z) hQ 0 (comparisonHom hQ v L) := by
  obtain ⟨Δ, hΔ⟩ := Quot.exists_rep (comparisonFunctor.map L).iso.hom
  have hL : comparisonHom hQ v L = PresentedGroup.of Δ := by
    change classValue hQ (comparisonFunctor.map L).iso.hom = _
    rw [← hΔ]
    rfl
  have hF : (comparisonFunctor.map (coordinate x z 0 L)).iso.hom =
      homOf (tensor ((Identification.leftCell Q x z v (G := G)).comp
        ((tensor (identity _ G [x]) (inclusion (x := x) (z := z) (v := v) Δ)).comp
          (Identification.leftCellInv Q x z v))) (identity _ G [z])) := by
    change (comparisonFunctor.map (rmap [z] (leftEdge Q x z v ≫ lmap [x] (imap L) ≫
      leftEdgeInv Q x z v))).iso.hom = _
    rw [comparison_rmap, comparisonFunctor_map_comp_hom, comparisonFunctor_map_comp_hom,
      comparison_lmap, comparison_imap, comparison_leftEdge, comparison_leftEdgeInv, ← hΔ]
    rfl
  rw [hL]
  change classValue (Identification.nonempty_sides Q x z v hQ)
    (comparisonFunctor.map (coordinate x z 0 L)).iso.hom = _
  rw [hF]
  change (PresentedGroup.of _ : DiagramGroup _ G ([x] ++ [z])) =
    Identification.zHom hQ (Identification.reductionHom hQ (PresentedGroup.of Δ))
  exact (Reduces.of_eq (.iso (Equivalent.tensor (comp_assoc _ _ _).symm (.refl _)))
    (Identification.nonempty_sides Q x z v hQ)).trans ((Identification.zHom_of hQ _).symm.trans
      (congrArg (Identification.zHom hQ) (Identification.reductionHom_of hQ Δ).symm))

theorem comparison_shiftLoop (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ []) :
    comparisonHom (Identification.nonempty_sides Q x z v hQ) ([x] ++ [z])
      (shiftLoop Q x z v (G := G)) = Identification.shiftLoop Q x z v := by
  change classValue (Identification.nonempty_sides Q x z v hQ)
    (comparisonFunctor.map (shiftLoop Q x z v (G := G))).iso.hom = _
  rw [shiftLoop_eq, comparisonFunctor_map_comp_hom, comparison_lmap, comparison_rmap,
    comparison_rightEdge, comparison_leftEdgeInv]
  rfl

theorem comparison_comp_wreathHom (hR : Rigid Q x z v)
    (e : squierVertexGroup Q G v ≃* pictureProduct Q G .planar v)
    (he : ∀ L, (e L : DiagramGroup Q G v) = comparisonHom hR.nonempty_sides v L) :
    (comparisonHom (Identification.nonempty_sides Q x z v hR.nonempty_sides) ([x] ++ [z])).comp
      (wreathHom x z) =
      (Identification.wreathHom (x := x) (z := z) hR.nonempty_sides).comp
        (restrictedWreath.congr e).toMonoidHom := by
  refine restrictedWreath.hom_ext (fun a => ?_) ?_
  · change comparisonHom (Identification.nonempty_sides Q x z v hR.nonempty_sides) ([x] ++ [z])
      (wreathHom x z (restrictedWreath.single 1 a)) =
      Identification.wreathHom (x := x) (z := z) hR.nonempty_sides
        (restrictedWreath.congr e (restrictedWreath.single 1 a))
    rw [wreathHom_single_one, restrictedWreath.congr_single, Identification.wreathHom_single_one,
      he, comparison_coordinate]
  · change comparisonHom (Identification.nonempty_sides Q x z v hR.nonempty_sides) ([x] ++ [z])
      (wreathHom x z restrictedWreath.shift) =
      Identification.wreathHom (x := x) (z := z) hR.nonempty_sides (restrictedWreath.congr e
        (restrictedWreath.shiftHom (Multiplicative.ofAdd 1)))
    rw [restrictedWreath.congr_shiftHom]
    exact ((congrArg _ wreathHom_shift).trans ((map_inv _ _).trans
      (congrArg (·⁻¹) (comparison_shiftLoop hR.nonempty_sides)))).trans
        (Identification.wreathHom_shift _).symm

theorem comparison_bijective (hR : Rigid Q x z v) [Subsingleton (G x)] [Subsingleton (G z)]
    (hQ : Function.Bijective (comparison hR.nonempty_sides v (G := G)))
    (hW : Function.Injective (Identification.wreathHom (x := x) (z := z) (v := v) hR.nonempty_sides
      (G := G))) :
    Function.Bijective (comparison (Identification.nonempty_sides Q x z v hR.nonempty_sides)
      ([x] ++ [z]) (G := G)) := by
  have hcomp := comparison_comp_wreathHom hR (MulEquiv.ofBijective _ hQ) (fun _ => rfl)
  have hinj : Function.Injective
      ((comparisonHom (Identification.nonempty_sides Q x z v hR.nonempty_sides)
        ([x] ++ [z])).comp (wreathHom x z (G := G) (Q := Q) (v := v))) := by
    rw [hcomp]
    exact hW.comp (restrictedWreath.congr (MulEquiv.ofBijective _ hQ)).injective
  refine ⟨fun a b hab => ?_, comparison_surjective _ _⟩
  have ha : a ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
    rw [range_wreathHom hR]
    exact Subgroup.mem_top a
  have hb : b ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
    rw [range_wreathHom hR]
    exact Subgroup.mem_top b
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  exact congrArg _ (hinj (congrArg Subtype.val hab))

theorem empty_hom_eq {α' : Type*} {G' : α' → Type*} [∀ s, Group (G' s)] {u w : List α'}
    (f : squierObject (emptyPresentation α') G' u ⟶ squierObject (emptyPresentation α') G' w) :
    ∃ (_ : u = w) (g : ∀ i : Fin w.length, G' (w.get i)),
      HEq f (loopHom (P := emptyPresentation α') w g) := by
  induction f using hom_induction with
  | arrow e =>
    cases e with
    | edge a b r hu hw => exact r.elim
    | loop g => exact ⟨rfl, g, HEq.rfl⟩
  | inv_arrow e =>
    cases e with
    | edge a b r hu hw => exact r.elim
    | loop g => exact ⟨rfl, g⁻¹, heq_of_eq (inv_loopHom _ g)⟩
  | id u => exact ⟨rfl, 1, heq_of_eq (loopHom_one u).symm⟩
  | comp f g hf hg =>
    obtain ⟨rfl, g₁, h₁⟩ := hf
    obtain ⟨rfl, g₂, h₂⟩ := hg
    exact ⟨rfl, g₁ * g₂, heq_of_eq ((congrArg₂ (· ≫ ·) (eq_of_heq h₁) (eq_of_heq h₂)).trans
      (loopHom_mul _ g₁ g₂))⟩

theorem comparison_bijective_empty {α' : Type*} {G' : α' → Type*} [∀ s, Group (G' s)]
    (a : List α') :
    Function.Bijective (comparison (P := emptyPresentation α') (fun r => PEmpty.elim r) a
      (G := G')) := by
  refine ⟨fun f f' hff => ?_, comparison_surjective _ _⟩
  obtain ⟨-, g, hg⟩ := empty_hom_eq f
  obtain ⟨-, g', hg'⟩ := empty_hom_eq f'
  have e₁ := eq_of_heq hg
  have e₂ := eq_of_heq hg'
  subst e₁ e₂
  have k' : comparisonHom (G := G') (fun r => PEmpty.elim r) a (loopHom a g) =
      comparisonHom (fun r => PEmpty.elim r) a (loopHom a g') := congrArg Subtype.val hff
  have k : straightHom (emptyPresentation α') G' a .planar g =
      straightHom (emptyPresentation α') G' a .planar g' :=
    Subtype.ext ((comparisonHom_loopHom _ g).symm.trans (k'.trans (comparisonHom_loopHom _ g')))
  rw [Diagram.Interpretation.straightHom_injective (emptyPresentation α') G'
    (fun r => PEmpty.elim r) a .planar k]

end Squier

end

end B0196
