module

public import B0189.Spectrum.GraphClass

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace GraphClass

theorem sum_assoc (G H K : Graph) :
    graphClass (disjointUnion (disjointUnion G H) K) =
      graphClass (disjointUnion G (disjointUnion H K)) := by
  refine (((vertices G).sum (vertices H)).sum (vertices K)).eq
    ((vertices G).sum ((vertices H).sum (vertices K))) (Equiv.sumAssoc _ _ _) ?_
  rintro ((i | i) | i) ((j | j) | j) <;> exact Iff.rfl

theorem prod_assoc (G H K : Graph) :
    graphClass (strongProduct (strongProduct G H) K) =
      graphClass (strongProduct G (strongProduct H K)) :=
  (((vertices G).prod (vertices H)).prod (vertices K)).eq
    ((vertices G).prod ((vertices H).prod (vertices K))) (Equiv.prodAssoc _ _ _)
    (fun _ _ => and_assoc)

theorem prod_sum (G H K : Graph) :
    graphClass (strongProduct (disjointUnion G H) K) =
      graphClass (disjointUnion (strongProduct G K) (strongProduct H K)) := by
  refine (((vertices G).sum (vertices H)).prod (vertices K)).eq
    (((vertices G).prod (vertices K)).sum ((vertices H).prod (vertices K)))
    (Equiv.sumProdDistrib _ _ _) ?_
  rintro ⟨i | i, a⟩ ⟨j | j, b⟩
  · exact Iff.rfl
  · exact ⟨And.left, False.elim⟩
  · exact ⟨And.left, False.elim⟩
  · exact Iff.rfl

theorem sum_edgeless (m n : ℕ) :
    graphClass (disjointUnion (edgeless m) (edgeless n)) = graphClass (edgeless (m + n)) := by
  refine ((vertices (edgeless m)).sum (vertices (edgeless n))).eq
    (vertices (edgeless (m + n))) finSumFinEquiv ?_
  intro i j
  change sumRelation Eq Eq i j ↔ finSumFinEquiv i = finSumFinEquiv j
  rw [finSumFinEquiv.injective.eq_iff]
  cases i <;> cases j <;> simp [sumRelation]

theorem sum_zero (G : Graph) : graphClass (disjointUnion G (edgeless 0)) = graphClass G := by
  let e : Fin G.n ⊕ Fin 0 ≃ Fin G.n :=
    ⟨Sum.elim id Fin.elim0, Sum.inl,
      by rintro (i | j); exact rfl; exact Fin.elim0 j, fun _ => rfl⟩
  refine ((vertices G).sum (vertices (edgeless 0))).eq (vertices G) e ?_
  rintro (i | i) (j | j)
  · exact Iff.rfl
  · exact Fin.elim0 j
  · exact Fin.elim0 i
  · exact Fin.elim0 i

theorem prod_one (G : Graph) : graphClass (strongProduct G (edgeless 1)) = graphClass G := by
  let e : Fin G.n × Fin 1 ≃ Fin G.n :=
    ⟨Prod.fst, fun i => (i, 0), fun _ => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩
  refine ((vertices G).prod (vertices (edgeless 1))).eq (vertices G) e ?_
  exact fun _ _ => ⟨And.left, fun h => ⟨h, Subsingleton.elim (α := Fin 1) _ _⟩⟩

theorem prod_zero (G : Graph) : graphClass (strongProduct G (edgeless 0)) =
    graphClass (edgeless 0) := by
  let e : Fin G.n × Fin 0 ≃ Fin 0 :=
    ⟨Prod.snd, Fin.elim0, fun i => Fin.elim0 i.2, fun i => Fin.elim0 i⟩
  exact ((vertices G).prod (vertices (edgeless 0))).eq (vertices (edgeless 0)) e
    (fun i => Fin.elim0 i.2)

end GraphClass

end B0189

end
