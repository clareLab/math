module

public import B0194.Groups.FreeTree
public import B0194.Rank.LocalTreeTwist
public import B0194.Rank.VertexApproximation

@[expose] public noncomputable section

namespace B0194

universe u

variable {G α : Type u} [Group G] (q : G →* FreeGroup α)

theorem freeTree_selectionPreserved (x y : ((freeTree α).comap q).V) :
    SelectionPreserved ((((freeTree α).comap q).stab y).subgroupOf
      (((freeTree α).comap q).stab x)) := by
  rw [freeTree_stab, freeTree_stab, show q.ker.subgroupOf q.ker = ⊤ from
    top_unique fun g _ => g.property]
  exact HasCoamenableSeries.top.selectionPreserved

theorem twists_of_free_quotient {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (ht : Twists (π.comp q.ker.subtype)) : Twists π := by
  apply TreeAction.twists_of_stabilizers π (T := (freeTree α).comap q)
  · intro x
    right
    intro y _
    rw [freeTree_stab, freeTree_stab]
  intro x
  rw [freeTree_stab]
  exact ht

theorem rank_le_of_free_quotient (p : SylvesterRank (MonoidAlgebra ℂ G))
    (h : AgreesOnSubgroup p q.ker) {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    p.rank A ≤ vnRank A := by
  refine TreeAction.rank_le_of_agreesOnSubgroup (T := (freeTree α).comap q)
    (fun x y _ => freeTree_selectionPreserved q x y) p ?_ A
  intro x
  rw [freeTree_stab]
  exact h

theorem rankDenominator_free_quotient_iff {d : ℕ} (hd : 0 < d) :
    RankDenominator G d ↔ RankDenominator q.ker d := by
  rw [TreeAction.rankDenominator_iff_of_edgeSelection (T := (freeTree α).comap q)
    (fun x y _ => freeTree_selectionPreserved q x y) hd]
  constructor
  · intro h
    have hh := h (1 : FreeGroup α)
    erw [freeTree_stab] at hh
    exact hh
  intro h x
  rw [freeTree_stab]
  exact h

theorem rankConvergence_free_quotient_iff {F I : Type*} [Group F]
    {Q : I → Type*} [∀ i, Group (Q i)] {f : F →* G} {p : ∀ i, F →* Q i} {l : Filter I}
    (h : MarkedConvergence f p l) (hf : Function.Surjective f) :
    ConvergesInRank f p l ↔ ConvergesInRank (f.comp (q.ker.comap f).subtype)
      (fun i => (p i).comp (q.ker.comap f).subtype) l := by
  rw [h.rankConvergence_iff_of_tree (T := (freeTree α).comap q) hf
    (fun x y _ => freeTree_selectionPreserved q x y)]
  constructor
  · intro he
    have hh := he (1 : FreeGroup α)
    erw [freeTree_stab] at hh
    exact hh
  intro he x
  rw [freeTree_stab]
  exact he

end B0194
