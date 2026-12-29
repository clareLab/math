module

public import B0190.Pictures.Rectangles

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α T : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {L : Diagram P G a a} {c : T → L.EdgeColour} {u v : Values L.cells T}

theorem Coloured.source_edge (hc : L.Coloured c u v) (s : L.Edge) :
    (c (u s.val.1 s.val.2)).1 = s := by
  have h := hc.source s.val.1
  have hm : (s.val.2, c (u s.val.1 s.val.2)) ∈ L.initialPattern s.val.1 :=
    h ▸ (show (s.val.2, c (u s.val.1 s.val.2)) ∈
      L.colours c (row u s.val.1 (P.sourceWord a L.rule s.val.1).length) from
      ⟨⟨_, s.property⟩, rfl⟩)
  exact Subtype.ext hm.1

theorem Coloured.target_edge (hc : L.Coloured c u v) (t : Site (P.targetWord a L.rule)) :
    (c (v t.val.1 t.val.2)).1 = L.edge.symm t := by
  have hm : (t.val.2, c (v t.val.1 t.val.2)) ∈ L.terminalPattern t.val.1 := by
    rw [← hc.target]
    exact ⟨⟨_, t.property⟩, rfl⟩
  apply L.edge.injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext hm.1

theorem Coloured.balance (hc : L.Coloured c u v) (z : L.Edge → ℕ)
    (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i) (j : Fin L.cells) :
    (∑ i : Fin (P.output (L.rule j)).length, z (c (u (some j) i)).1) =
      ∑ i : Fin (P.input (L.rule j)).length, z (c (v (some j) i)).1 := by
  refine Eq.trans ?_ ((hz j).trans ?_)
  · refine Eq.trans ?_ (incidence_sum (Equiv.refl L.Edge) z j)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg z (hc.source_edge (Site.cell ⟨j, i⟩))
  · refine Eq.trans (incidence_sum L.edge z j).symm ?_
    exact Finset.sum_congr rfl fun i _ =>
      congrArg z (hc.target_edge (Site.cell ⟨j, i⟩)).symm

theorem Coloured.side_balance (hc : L.Coloured c u v) (z : L.Edge → ℕ)
    (hz : ∀ i, incidentSum (fun s => s.val.1) z i =
      incidentSum (fun s => (L.edge s).val.1) z i) (r : P.Name) (j : L.Occurrence r) :
    (∑ i, z (c (L.sideRow u v r true j i)).1) =
      ∑ i, z (c (L.sideRow u v r false j i)).1 := by
  have hh := hc.balance z hz j
  have he : L.rule j = (r, (L.rule j).2) := Prod.ext j.property rfl
  rw [he] at hh
  unfold sideRow
  cases h : (L.rule j).2
  · rw [h] at hh
    exact hh
  · rw [h] at hh
    exact hh.symm

end

end B0190.Statements.Diagram
