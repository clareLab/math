module

public import B0196.Identification.Decomposition

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

theorem blockCell_base :
    HEquivalent (blockCell Q x z v (baseBlock Q v) (G := G)) (leftCell Q x z v) := by
  unfold blockCell
  rw [blockPath_base Q v (G := G)]
  exact ((HEquivalent.refl (leftCell Q x z v (G := G))).comp
    (((HEquivalent.refl (identity _ G [x])).tensor (Equivalent.hEquivalent
      (inclusion_identity (Q := Q) (x := x) (z := z) (G := G) v))).trans
        (hEquivalent_tensor_identity _ _))).trans (hEquivalent_comp_identity _)

theorem blockCellInv_base :
    HEquivalent (blockCellInv Q x z v (baseBlock Q v) (G := G)) (leftCellInv Q x z v) := by
  unfold blockCellInv
  rw [blockPathInv_base Q v (G := G)]
  exact ((((HEquivalent.refl (identity _ G [x])).tensor (Equivalent.hEquivalent
    (inclusion_identity (Q := Q) (x := x) (z := z) (G := G) v))).trans
      (hEquivalent_tensor_identity _ _)).comp (HEquivalent.refl (leftCellInv Q x z v))).trans
        (hEquivalent_identity_comp _)

theorem tensor_identity_split (Δ : Diagram (wreathPresentation Q x z v) G [x] [x]) (c : List α)
    (d : List α) :
    HEquivalent (tensor Δ (identity _ G (c ++ d)))
      (tensor (tensor Δ (identity _ G c)) (identity _ G d)) :=
  ((HEquivalent.refl _).tensor (hEquivalent_tensor_identity c d).symm).trans
    (tensor_assoc _ _ _).symm

variable (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
include hQ

theorem loop_left (B : List (Block Q v))
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v B)
      (word Q x z v (baseBlock Q v :: B)))
    (h : HEquivalent Δ (tensor (leftCell Q x z v) (identity _ G (blockWord Q v B ++ [z])))) :
    loop Q x z v Δ = 1 := by
  have k : HEquivalent (tensor (leftCell Q x z v (G := G)) (identity _ G (blockWord Q v B ++ [z])))
      (tensor (tensor (leftCell Q x z v) (identity _ G (blockWord Q v B))) (identity _ G [z])) :=
    ((HEquivalent.refl _).tensor (hEquivalent_tensor_identity _ _).symm).trans
      (tensor_assoc _ _ _).symm
  have ht : HEquivalent ((basePath Q x z v B).comp Δ) (basePath Q x z v (baseBlock Q v :: B)) :=
    ((HEquivalent.refl (basePath Q x z v B)).comp (h.trans k)).trans
      ((tensor_comp_left _ _ _).trans ((((HEquivalent.refl (prefixPath Q x z v B)).comp
        (blockCell_base.tensor (HEquivalent.refl _))).tensor (HEquivalent.refl _)).symm))
  unfold loop
  rw [← of_identity]
  exact Reduces.of_eq ((Reduces.iso (ht.equivalent.comp (.refl _))).trans
    (basePath_comp_inv Q x z v _)) (nonempty_sides Q x z v hQ)

omit hQ in
theorem word_cons_base (M : List (Block Q v)) :
    (x :: v) ++ (blockWord Q v M ++ [z]) = word Q x z v (baseBlock Q v :: M) := by
  simp [word, blockWord, baseBlock]

theorem loop_leftInv (M : List (Block Q v))
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v (baseBlock Q v :: M))
      (word Q x z v M))
    (h : HEquivalent Δ (tensor (leftCellInv Q x z v) (identity _ G (blockWord Q v M ++ [z])))) :
    loop Q x z v Δ = 1 := by
  let e : Diagram (wreathPresentation Q x z v) G (word Q x z v M)
      (word Q x z v (baseBlock Q v :: M)) :=
    recast (tensor (leftCell Q x z v) (identity _ G (blockWord Q v M ++ [z]))) rfl
      (word_cons_base M)
  have he : loop Q x z v e = 1 := loop_left hQ M e (hEquivalent_recast _ _ _)
  have hc : (e.comp Δ).Reduces (identity _ G (word Q x z v M)) :=
    (Reduces.iso ((hEquivalent_recast _ _ _).comp h).equivalent).trans
      (tensor_right_cancel (leftCell_comp_inv Q x z v) _)
  rw [loop_inv hQ hc, he, inv_one]

theorem loop_right (B : List (Block Q v))
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v B)
      (word Q x z v (B ++ [baseBlock Q v])))
    (h : HEquivalent Δ (tensor (identity _ G (x :: blockWord Q v B)) (rightCell Q x z v))) :
    loop Q x z v Δ = shiftLoop Q x z v := by
  set Y := prefixPath Q x z v B (G := G)
  set Yi := prefixPathInv Q x z v B (G := G)
  set rc := rightCell Q x z v (G := G)
  set lci := leftCellInv Q x z v (G := G)
  have hY : HEquivalent (prefixPathInv Q x z v (B ++ [baseBlock Q v]) (G := G))
      ((tensor Yi (identity _ G v) :).comp lci) := by
    refine (prefixPathInv_append B [baseBlock Q v]).trans ?_
    refine ((HEquivalent.refl Yi).tensor (hEquivalent_identity (by simp [blockWord,
      baseBlock]))).comp ?_
    exact (hEquivalent_comp_identity _).trans ((tensor_nil_right _).trans blockCellInv_base)
  have hI : HEquivalent (basePathInv Q x z v (B ++ [baseBlock Q v]) (G := G))
      ((tensor Yi (identity _ G (v ++ [z])) :).comp (tensor lci (identity _ G [z]) :)) := by
    refine (hY.tensor (HEquivalent.refl (identity _ G [z]))).trans ?_
    refine (tensor_comp_left _ _ _).symm.trans ((?_ : HEquivalent _ _).comp (HEquivalent.refl _))
    exact (tensor_assoc _ _ _).trans ((HEquivalent.refl _).tensor
      (hEquivalent_tensor_identity _ _))
  have hP : HEquivalent ((basePath Q x z v B).comp Δ)
      ((tensor (identity _ G [x]) rc :).comp (tensor Y (identity _ G (v ++ [z])) :)) :=
    ((HEquivalent.refl _).comp h).trans ((interchange_left Y rc).trans
      (interchange_right Y rc).symm)
  have hR : ((((tensor (identity _ G [x]) rc :).comp (tensor Y (identity _ G (v ++ [z])) :)).comp
      ((tensor Yi (identity _ G (v ++ [z])) :).comp (tensor lci (identity _ G [z]) :)))).Reduces
      (shiftDiagram Q x z v) :=
    reduces_four (tensor_right_cancel (prefixPath_comp_inv Q x z v B) (v ++ [z]))
  unfold loop shiftLoop
  exact ((Reduces.iso (hP.comp hI).equivalent).trans hR).of_eq (nonempty_sides Q x z v hQ)

omit hQ in
theorem word_append_base (L : List (Block Q v)) :
    (x :: blockWord Q v L) ++ (v ++ [z]) = word Q x z v (L ++ [baseBlock Q v]) := by
  simp [word, blockWord, baseBlock]

theorem loop_rightInv (L : List (Block Q v))
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v (L ++ [baseBlock Q v]))
      (word Q x z v L))
    (h : HEquivalent Δ (tensor (identity _ G (x :: blockWord Q v L)) (rightCellInv Q x z v))) :
    loop Q x z v Δ = (shiftLoop Q x z v)⁻¹ := by
  let f : Diagram (wreathPresentation Q x z v) G (word Q x z v L)
      (word Q x z v (L ++ [baseBlock Q v])) :=
    recast (tensor (identity _ G (x :: blockWord Q v L)) (rightCell Q x z v)) rfl
      (word_append_base L)
  have hf : loop Q x z v f = shiftLoop Q x z v := loop_right hQ L f (hEquivalent_recast _ _ _)
  have hc : (f.comp Δ).Reduces (identity _ G (word Q x z v L)) :=
    (Reduces.iso ((hEquivalent_recast _ _ _).comp h).equivalent).trans
      (tensor_left_cancel (rightCell_comp_inv Q x z v) _)
  rw [loop_inv hQ hc, hf]

end Identification

end

end B0196
