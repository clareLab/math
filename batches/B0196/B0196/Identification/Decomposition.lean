module

public import B0196.Identification.Coordinates

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

theorem identity_blockWord_append (L N : List (Block Q v)) :
    HEquivalent (identity (wreathPresentation Q x z v) G (blockWord Q v (L ++ N)))
      (tensor (identity _ G (blockWord Q v L)) (identity _ G (blockWord Q v N))) :=
  (hEquivalent_identity (by rw [blockWord_append])).trans (hEquivalent_tensor_identity _ _).symm

theorem prefixPath_append (L N : List (Block Q v)) :
    HEquivalent (prefixPath Q x z v (L ++ N) (G := G))
      ((prefixPath Q x z v N).comp
        (tensor (prefixPath Q x z v L) (identity _ G (blockWord Q v N)) :)) := by
  induction L with
  | nil =>
    exact (hEquivalent_comp_identity _).symm.trans
      ((HEquivalent.refl _).comp (hEquivalent_tensor_identity [x] _).symm)
  | cons C L ih =>
    have h1 : HEquivalent (tensor (blockCell Q x z v C (G := G))
        (identity _ G (blockWord Q v (L ++ N))))
        (tensor (tensor (blockCell Q x z v C) (identity _ G (blockWord Q v L)))
          (identity _ G (blockWord Q v N))) :=
      ((HEquivalent.refl _).tensor (identity_blockWord_append L N)).trans
        (tensor_assoc _ _ _).symm
    exact (ih.comp h1).trans ((hEquivalent_comp_assoc _ _ _).trans
      ((HEquivalent.refl _).comp (tensor_comp_left _ _ _)))

theorem prefixPathInv_append (L N : List (Block Q v)) :
    HEquivalent (prefixPathInv Q x z v (L ++ N) (G := G))
      ((tensor (prefixPathInv Q x z v L) (identity _ G (blockWord Q v N)) :).comp
        (prefixPathInv Q x z v N)) := by
  induction L with
  | nil =>
    exact (hEquivalent_identity_comp _).symm.trans
      ((hEquivalent_tensor_identity [x] _).symm.comp (HEquivalent.refl _))
  | cons C L ih =>
    have h1 : HEquivalent (tensor (blockCellInv Q x z v C (G := G))
        (identity _ G (blockWord Q v (L ++ N))))
        (tensor (tensor (blockCellInv Q x z v C) (identity _ G (blockWord Q v L)))
          (identity _ G (blockWord Q v N))) :=
      ((HEquivalent.refl _).tensor (identity_blockWord_append L N)).trans
        (tensor_assoc _ _ _).symm
    exact (h1.comp ih).trans ((hEquivalent_comp_assoc _ _ _).symm.trans
      ((tensor_comp_left _ _ _).comp (HEquivalent.refl _)))

variable (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
include hQ

theorem liftIter_succ' (k : ℕ) (S : DiagramGroup (wreathPresentation Q x z v) G [x]) :
    liftIter hQ (k + 1) S = liftIter hQ k (liftHom hQ S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change liftHom hQ (liftIter hQ (k + 1) S) = liftHom hQ (liftIter hQ k (liftHom hQ S))
    rw [ih]

omit hQ in
theorem blockCell_conj_reduces (D : Block Q v)
    (S : Diagram (wreathPresentation Q x z v) G [x] [x]) :
    (((blockCell Q x z v D).comp (tensor S (identity _ G D.1) :)).comp
      (blockCellInv Q x z v D)).Reduces
      (((leftCell Q x z v).comp (tensor S (identity _ G v))).comp (leftCellInv Q x z v)) := by
  set V := (tensor (identity _ G [x]) (inclusion (x := x) (z := z) (v := v) (blockPath Q v D)) :)
  set V' := (tensor (identity _ G [x])
    (inclusion (x := x) (z := z) (v := v) (blockPathInv Q v D)) :)
  have h : HEquivalent (((leftCell Q x z v).comp V).comp (tensor S (identity _ G D.1) :))
      (((leftCell Q x z v).comp (tensor S (identity _ G v) :)).comp V) :=
    (hEquivalent_comp_assoc _ _ _).trans (((HEquivalent.refl _).comp
      (interchange S _).symm).trans (hEquivalent_comp_assoc _ _ _).symm)
  refine (Reduces.iso (h.comp (HEquivalent.refl (V'.comp (leftCellInv Q x z v)))).equivalent).trans
    ?_
  exact reduces_four (tensor_left_cancel (inclusion_blockPath_cancel Q x z v D) [x])

theorem of_prefixPath_conj (M : List (Block Q v))
    (S : Diagram (wreathPresentation Q x z v) G [x] [x]) :
    (PresentedGroup.of (((prefixPath Q x z v M).comp
      (tensor S (identity _ G (blockWord Q v M)) :)).comp (prefixPathInv Q x z v M)) :
        DiagramGroup (wreathPresentation Q x z v) G [x]) =
      liftIter hQ M.length (PresentedGroup.of S) := by
  induction M generalizing S with
  | nil =>
    exact (Reduces.iso ((hEquivalent_comp_identity _).trans ((hEquivalent_identity_comp _).trans
      (tensor_nil_right S))).equivalent).of_eq (nonempty_sides Q x z v hQ)
  | cons D M ih =>
    set Lft := ((leftCell Q x z v (G := G)).comp (tensor S (identity _ G v))).comp
      (leftCellInv Q x z v)
    set K := ((blockCell Q x z v D (G := G)).comp (tensor S (identity _ G D.1) :)).comp
      (blockCellInv Q x z v D)
    have hS : HEquivalent (tensor S (identity _ G (blockWord Q v (D :: M))) :)
        (tensor (tensor S (identity _ G D.1)) (identity _ G (blockWord Q v M)) :) :=
      ((HEquivalent.refl _).tensor (hEquivalent_tensor_identity _ _).symm).trans
        (tensor_assoc _ _ _).symm
    have h1 : HEquivalent (((prefixPath Q x z v (D :: M)).comp
        (tensor S (identity _ G (blockWord Q v (D :: M))) :)).comp
          (prefixPathInv Q x z v (D :: M)))
        (((prefixPath Q x z v M).comp (tensor K (identity _ G (blockWord Q v M)) :)).comp
          (prefixPathInv Q x z v M)) := by
      set Y := prefixPath Q x z v M (G := G)
      set Yi := prefixPathInv Q x z v M (G := G)
      set Z := blockCell Q x z v D (G := G)
      set Zi := blockCellInv Q x z v D (G := G)
      set S' := (tensor S (identity _ G D.1) :)
      have a1 : HEquivalent ((Y.comp (tensor Z (identity _ G (blockWord Q v M)))).comp
          (tensor S' (identity _ G (blockWord Q v M)) :))
          (Y.comp (tensor (Z.comp S') (identity _ G (blockWord Q v M)))) :=
        (hEquivalent_comp_assoc _ _ _).trans
          ((HEquivalent.refl Y).comp (tensor_comp_left Z S' (blockWord Q v M)))
      have a2 : HEquivalent ((Y.comp (tensor (Z.comp S') (identity _ G (blockWord Q v M)))).comp
          ((tensor Zi (identity _ G (blockWord Q v M)) :).comp Yi))
          ((Y.comp (tensor K (identity _ G (blockWord Q v M)) :)).comp Yi) :=
        (hEquivalent_comp_assoc _ _ _).symm.trans (((hEquivalent_comp_assoc Y _ _).trans
          ((HEquivalent.refl Y).comp (tensor_comp_left (Z.comp S') Zi
            (blockWord Q v M)))).comp (HEquivalent.refl Yi))
      exact (((HEquivalent.refl (Y.comp (tensor Z (identity _ G (blockWord Q v M)) :))).comp
        hS).comp (HEquivalent.refl ((tensor Zi (identity _ G (blockWord Q v M)) :).comp
          Yi))).trans ((a1.comp (HEquivalent.refl _)).trans a2)
    have h2 : (((prefixPath Q x z v M).comp (tensor K (identity _ G (blockWord Q v M)) :)).comp
        (prefixPathInv Q x z v M)).Reduces
        (((prefixPath Q x z v M).comp (tensor Lft (identity _ G (blockWord Q v M)) :)).comp
          (prefixPathInv Q x z v M)) :=
      ((Reduces.tensor_left (blockCell_conj_reduces D S) _).comp_left _).comp_right _
    rw [(Reduces.trans (.iso h1.equivalent) h2).of_eq (nonempty_sides Q x z v hQ), ih,
      List.length_cons, liftIter_succ', liftHom_of]

end Identification

end

end B0196
