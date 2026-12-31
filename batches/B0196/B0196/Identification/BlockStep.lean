module

public import B0196.Identification.Steps

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

theorem blockCell_conj (C C' : Block Q v) (δ : Diagram Q G C.1 C'.1) :
    HEquivalent (((blockCell Q x z v C (G := G)).comp
      (tensor (identity _ G [x]) (inclusion (x := x) (z := z) (v := v) δ) :)).comp
        (blockCellInv Q x z v C'))
      (((leftCell Q x z v).comp (tensor (identity _ G [x])
        (inclusion (x := x) (z := z) (v := v)
          (((blockPath Q v C).comp δ).comp (blockPathInv Q v C'))) :)).comp
        (leftCellInv Q x z v)) := by
  set lc := leftCell Q x z v (G := G)
  set lci := leftCellInv Q x z v (G := G)
  set p := inclusion (x := x) (z := z) (v := v) (blockPath Q v C (G := G))
  set q := inclusion (x := x) (z := z) (v := v) (blockPathInv Q v C' (G := G))
  set d := inclusion (x := x) (z := z) (v := v) δ
  have hi : HEquivalent ((p.comp d).comp q) (inclusion (x := x) (z := z) (v := v)
      (((blockPath Q v C).comp δ).comp (blockPathInv Q v C'))) :=
    ((Equivalent.hEquivalent (inclusion_comp _ _).symm).comp (HEquivalent.refl q)).trans
      (Equivalent.hEquivalent (inclusion_comp _ _).symm)
  refine ((hEquivalent_comp_assoc lc _ _).comp (HEquivalent.refl _)).trans ?_
  refine (((HEquivalent.refl lc).comp (tensor_comp_right [x] p d)).comp
    (HEquivalent.refl _)).trans ?_
  refine (hEquivalent_comp_assoc _ _ _).symm.trans ?_
  refine ((hEquivalent_comp_assoc lc _ _).comp (HEquivalent.refl lci)).trans ?_
  refine (((HEquivalent.refl lc).comp (tensor_comp_right [x] (p.comp d) q)).comp
    (HEquivalent.refl lci)).trans ?_
  exact ((HEquivalent.refl lc).comp ((HEquivalent.refl _).tensor hi)).comp (HEquivalent.refl lci)

variable (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
include hQ

theorem loop_block (L M : List (Block Q v)) (C C' : Block Q v) (δ : Diagram Q G C.1 C'.1)
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v (L ++ C :: M))
      (word Q x z v (L ++ C' :: M)))
    (h : HEquivalent Δ (whisker (x :: blockWord Q v L) (blockWord Q v M ++ [z])
      (inclusion (x := x) (z := z) (v := v) δ))) :
    loop Q x z v Δ = coordinate hQ M.length
      (PresentedGroup.of (((blockPath Q v C).comp δ).comp (blockPathInv Q v C'))) := by
  set d := inclusion (x := x) (z := z) (v := v) δ (G := G)
  set IM := identity (wreathPresentation Q x z v) G (blockWord Q v M)
  set Γ := (tensor d IM :)
  set W := (tensor (identity _ G (x :: blockWord Q v L)) Γ :)
  set W' : Diagram (wreathPresentation Q x z v) G (x :: blockWord Q v (L ++ C :: M))
      (x :: blockWord Q v (L ++ C' :: M)) :=
    recast W (by simp [blockWord]) (by simp [blockWord])
  set YL := prefixPath Q x z v L (G := G)
  set YiL := prefixPathInv Q x z v L (G := G)
  set YC := prefixPath Q x z v (C :: M) (G := G)
  set YiC := prefixPathInv Q x z v (C' :: M) (G := G)
  set YM := prefixPath Q x z v M (G := G)
  set YiM := prefixPathInv Q x z v M (G := G)
  set ε := ((blockPath Q v C (G := G)).comp δ).comp (blockPathInv Q v C')
  set Rd := ((leftCell Q x z v (G := G)).comp (tensor (identity _ G [x])
    (inclusion (x := x) (z := z) (v := v) ε) :)).comp (leftCellInv Q x z v)
  have h0 : HEquivalent Δ (tensor W' (identity _ G [z])) :=
    h.trans ((((HEquivalent.refl _).tensor (((HEquivalent.refl d).tensor
      (hEquivalent_tensor_identity _ _).symm).trans (tensor_assoc _ _ _).symm)).trans
        (tensor_assoc _ _ _).symm).trans
          ((hEquivalent_recast W _ _).symm.tensor (HEquivalent.refl _)))
  have h1 : HEquivalent (((basePath Q x z v (L ++ C :: M) (G := G)).comp Δ).comp
      (basePathInv Q x z v (L ++ C' :: M)))
      (tensor (((prefixPath Q x z v (L ++ C :: M)).comp W').comp
        (prefixPathInv Q x z v (L ++ C' :: M))) (identity _ G [z])) :=
    (((HEquivalent.refl (basePath Q x z v (L ++ C :: M) (G := G))).comp h0).comp
      (HEquivalent.refl (basePathInv Q x z v (L ++ C' :: M) (G := G)))).trans
        (((tensor_comp_left _ _ _).comp (HEquivalent.refl _)).trans (tensor_comp_left _ _ _))
  have h2 : HEquivalent (((prefixPath Q x z v (L ++ C :: M) (G := G)).comp W').comp
      (prefixPathInv Q x z v (L ++ C' :: M)))
      (((YC.comp (tensor (identity _ G [x]) Γ :)).comp
        (tensor YL (identity _ G (C'.1 ++ blockWord Q v M)) :)).comp
          ((tensor YiL (identity _ G (C'.1 ++ blockWord Q v M)) :).comp YiC)) := by
    refine (((prefixPath_append L (C :: M)).comp (hEquivalent_recast W _ _)).comp
      (prefixPathInv_append L (C' :: M))).trans ?_
    refine ((hEquivalent_comp_assoc YC _ W).comp (HEquivalent.refl _)).trans ?_
    refine (((HEquivalent.refl YC).comp (interchange YL Γ)).comp (HEquivalent.refl _)).trans ?_
    exact (hEquivalent_comp_assoc YC _ _).symm.comp (HEquivalent.refl _)
  have h3 : ((((YC.comp (tensor (identity _ G [x]) Γ :)).comp
      (tensor YL (identity _ G (C'.1 ++ blockWord Q v M)) :)).comp
        ((tensor YiL (identity _ G (C'.1 ++ blockWord Q v M)) :).comp YiC))).Reduces
      ((YC.comp (tensor (identity _ G [x]) Γ :)).comp YiC) :=
    reduces_four (tensor_right_cancel (prefixPath_comp_inv Q x z v L) _)
  set Zc := blockCell Q x z v C (G := G)
  set Zi := blockCellInv Q x z v C' (G := G)
  set K := (Zc.comp (tensor (identity _ G [x]) d :)).comp Zi
  have h4 : HEquivalent ((YC.comp (tensor (identity _ G [x]) Γ :)).comp YiC)
      ((YM.comp (tensor K IM :)).comp YiM) := by
    have ha : HEquivalent (tensor (identity _ G [x]) Γ :)
        (tensor (tensor (identity _ G [x]) d) IM :) := (tensor_assoc _ _ _).symm
    refine (((HEquivalent.refl YC).comp ha).comp (HEquivalent.refl YiC)).trans ?_
    refine ((hEquivalent_comp_assoc YM _ _).comp (HEquivalent.refl YiC)).trans ?_
    refine (((HEquivalent.refl YM).comp (tensor_comp_left Zc _ _)).comp
      (HEquivalent.refl YiC)).trans ?_
    refine (hEquivalent_comp_assoc _ _ _).symm.trans ?_
    refine ((hEquivalent_comp_assoc YM _ _).comp (HEquivalent.refl YiM)).trans ?_
    exact ((HEquivalent.refl YM).comp (tensor_comp_left _ Zi _)).comp (HEquivalent.refl YiM)
  have h5 : (((prefixPath Q x z v (L ++ C :: M) (G := G)).comp W').comp
      (prefixPathInv Q x z v (L ++ C' :: M))).Reduces ((YM.comp (tensor Rd IM :)).comp YiM) :=
    (Reduces.iso h2.equivalent).trans (h3.trans (.iso (h4.trans (((HEquivalent.refl YM).comp
      ((blockCell_conj C C' δ).tensor (HEquivalent.refl IM))).comp
        (HEquivalent.refl YiM))).equivalent))
  unfold loop
  rw [(Reduces.iso h1.equivalent).of_eq (nonempty_sides Q x z v hQ), ← zHom_of hQ,
    h5.of_eq (nonempty_sides Q x z v hQ), of_prefixPath_conj hQ M Rd, ← reductionHom_of hQ]
  rfl

end Identification

end

end B0196
