module

public import B0194.Rank.SubfieldPreimages
public import B0194.Rank.SubfieldRankBound
public import B0194.Rank.ClassTCenter
public import B0194.Rank.MarkedApproximation

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G]

theorem maximalPreimagesOver_treeClosed (k : Subfield ℂ) :
    TreeClosed.{u} (fun H _ => MaximalPreimagesOver k H) := by
  intro H _ T h F _ f hf
  have hh (v : T.V) : MaximalPreimagesOver k ((T.comap f).stab v) :=
    (h v).comap (comapInclusion f (T.stab v)) (locallyIndicable_comap_kernel f hf (T.stab v))
  exact TreeAction.maximal_of_selection_over (T := T.comap f)
    (fun x _ _ => (hh x).selection _) (fun v => (hh v).maximal)

theorem ClassLPlus.maximalPreimagesOver (h : ClassLPlus G) (k : Subfield ℂ) :
    MaximalPreimagesOver k G :=
  h (fun H _ => MaximalPreimagesOver k H)
    (fun _ _ _ _ e h' => h'.of_injective (f := e.symm.toMonoidHom) e.symm.injective)
    (fun _ _ h' _ _ f hf => (VirtuallyLocallyIndicable.of_kernel f hf h').isMaximalRank k)
    (fun _ _ K h' => h'.of_injective K.subtype_injective)
    (maximalPreimagesOver_unionClosed k) (maximalPreimagesOver_treeClosed k)
    (maximalPreimagesOver_extensionClosed k)

theorem graphClassApproximation : Statements.GraphClassApproximation.{u} :=
  graphClassApproximation_iff.mpr fun _ _ h k => (h.maximalPreimagesOver k).maximal

theorem ClassT.maximalPreimagesOver (h : ClassT G) (k : Subfield ℂ) :
    MaximalPreimagesOver k G := by
  have hl : ClassLPlus G := fun P hi hv hs hu ht _ => h.toClassL P hi hv hs hu ht
  exact hl.maximalPreimagesOver k

theorem centerValuedAtiyahClassT : Statements.CenterValuedAtiyahClassT.{u} := by
  apply centerValuedAtiyahClassT_iff_treeClosed.mpr
  intro k _ d H _ T h
  refine ⟨classT_treeClosed H T (fun v => (h v).1), fun hd => ?_⟩
  have hc (v : T.V) := hd.comap _ (T.stab v).subtype_injective
  exact TreeAction.centerValuedAtiyah_over (T := T)
    (fun x _ _ => ((h x).1.maximalPreimagesOver k).selection _)
    hd.1 (fun v => (h v).1.denominator (hc v)) (fun v => (h v).2 (hc v))

end B0194
