module

public import B0192.Tree.PeriodWalk
public import B0192.Tree.AlternatingPrefixes

@[expose] public section

namespace B0192.IsAmalgam

open SimpleGraph

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P]
  {l : A →* P} {r : B →* P} (h : IsAmalgam l r 1 1)

abbrev tree := cosetTreeAction l.range r.range h.isTree

def edgeEmbedding : h.tree.EdgeEmbedding where
  l := leftVertex l.range r.range
  r := rightVertex l.range r.range
  adj := cosetGraph_adj _ _
  injective := by
    intro a b he
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, _⟩
    · have hm : a⁻¹ * b ∈ l.range ⊓ r.range :=
        ⟨QuotientGroup.eq.mp (Sum.inl.inj hl), QuotientGroup.eq.mp (Sum.inr.inj hr)⟩
      rw [h.intersection, map_one, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hm
      exact inv_mul_eq_one.mp hm
    cases hl
  left _ _ := rfl
  right _ _ := rfl

theorem exists_coset_walk (g : P) (L : List (A × B)) :
    ∃ p : h.tree.graph.Walk (h.edgeEmbedding.l g)
      (h.edgeEmbedding.l (g * alternatingProduct l r L)),
      p.edges = (alternatingPrefixes l r g L).map h.edgeEmbedding.edge := by
  induction L generalizing g with
  | nil =>
    rw [alternatingProduct_nil, mul_one]
    exact ⟨.nil, rfl⟩
  | cons x L ih =>
    let a := g * l x.1
    let b := a * r x.2
    have hl : h.edgeEmbedding.l g = h.edgeEmbedding.l a :=
      congrArg Sum.inl (QuotientGroup.mk_mul_of_mem g (show l x.1 ∈ l.range from
        ⟨x.1, rfl⟩)).symm
    have hr : h.edgeEmbedding.r a = h.edgeEmbedding.r b :=
      congrArg Sum.inr (QuotientGroup.mk_mul_of_mem a (show r x.2 ∈ r.range from
        ⟨x.2, rfl⟩)).symm
    have he : g * alternatingProduct l r (x :: L) = b * alternatingProduct l r L := by
      rw [alternatingProduct_cons]
      simp only [b, a, mul_assoc]
    obtain ⟨p, hp⟩ := ih b
    rw [he, hl, alternatingPrefixes_cons, List.map_cons, List.map_cons]
    have hb : h.tree.graph.Adj (h.edgeEmbedding.r a) (h.edgeEmbedding.l b) := by
      rw [hr]
      exact (h.edgeEmbedding.adj b).symm
    refine ⟨.cons (h.edgeEmbedding.adj a) (.cons hb p), ?_⟩
    rw [Walk.edges_cons, Walk.edges_cons, hp]
    have hh : s(h.edgeEmbedding.r a, h.edgeEmbedding.l b) = h.edgeEmbedding.edge b := by
      rw [hr]
      exact Sym2.eq_swap
    rw [hh]
    rfl

end B0192.IsAmalgam
