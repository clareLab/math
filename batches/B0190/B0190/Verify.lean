module

public import B0190.Embeddings
public import B0190.Statements.Main

public section

namespace B0190

universe u v w

theorem R0507 : Statements.PictureProductCriterion :=
  pictureProductCriterion

theorem R0508 : Statements.FiniteApproximation :=
  finiteApproximation

theorem R0509 : Statements.JointEmbeddings.{u,v,w} := by
  refine ⟨commonEmbeddings, fun _ _ g hg _ _ => five_generators_explicit g hg, ?_⟩
  intro k _ α P G _ g a hn H hc
  constructor
  · rintro ⟨d, hd, _⟩ j
    have hl := B0187.isLinearSofic_of_isRankMetric (hd j).1
    exact ((pictureProducts.{u,v,w} (α j) (P j) (G j) (g j) (a j) (hn j)).2.1 k).mp hl
  · intro hs
    apply (commonEmbeddings k H hc).2
    exact fun j =>
      ((pictureProducts.{u,v,w} (α j) (P j) (G j) (g j) (a j) (hn j)).2.1 k).mpr (hs j)

#print axioms R0507
#print axioms R0508
#print axioms R0509

end B0190
