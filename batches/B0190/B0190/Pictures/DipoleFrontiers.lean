module

public import B0190.Pictures.MatrixComposition
public import B0190.Pictures.DeletionOrders

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

open scoped Classical
open CutStep

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {Δ Γ : Diagram P G a a} {i j : Fin Δ.cells}
  (e : DeletionSites Δ Γ i j)
  {S T U : Finset (Fin Δ.cells)} (h : Δ.CutStep S i T) (g : Δ.CutStep T j U)

def bypass : Δ.Crossing S T ≃ Δ.Crossing T U where
  toFun w := ⟨w.val, fun k hk => by
    rw [h.eq]
    exact Finset.mem_insert_of_mem (w.property.1 _ hk), by
    intro k hk hm
    rw [g.eq] at hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact h.ready.1 (w.property.1 i (e.before _ hk))
    · exact w.property.2 k hk hm⟩
  invFun w := ⟨w.val, by
    intro k hk
    have hh := w.property.1 k hk
    rw [h.eq] at hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact (w.property.2 j (congrArg Prod.fst (e.middle _ hk).1) (by rw [g.eq]; simp)).elim
    · exact hh, fun k hk hm =>
      w.property.2 k hk (by rw [g.eq]; exact Finset.mem_insert_of_mem hm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reconnect : Δ.Frontier S ≃ Δ.Frontier U :=
  (h.inputs h.ready).symm.trans ((Equiv.sumCongr (finCongr (congrArg List.length e.outer.symm))
    (e.bypass h g)).trans (g.outputs g))

theorem reconnect_input (r : Fin (P.input (Δ.rule i)).length) :
    e.reconnect h g (h.inputs h.ready (.inl r)) =
      g.outputs g (.inl (finCongr (congrArg List.length e.outer.symm) r)) := by
  simp [reconnect]

theorem reconnect_remaining (r : Δ.Crossing S T) :
    e.reconnect h g (h.remaining r) = g.retained (e.bypass h g r) := by
  simp [reconnect, remaining, retained]

theorem reconnect_of_ne (w : Δ.Frontier S) (hw : (Δ.edge w.val).val.1 ≠ some i) :
    (e.reconnect h g w).val = w.val := by
  obtain ⟨r, rfl⟩ := (h.remaining_iff w).mp hw
  rw [e.reconnect_remaining]
  rfl

theorem reconnect_of_eq (w : Δ.Frontier S) (hw : (Δ.edge w.val).val.1 = some i) :
    (e.reconnect h g w).val.val = (some j, (Δ.edge w.val).val.2) := by
  obtain ⟨r | r, rfl⟩ := (h.inputs h.ready).surjective w
  · rw [e.reconnect_input]
    have he : Δ.edge (h.inputs h.ready (.inl r)).val = ⟨(some i, r), r.isLt⟩ :=
      Δ.edge.apply_symm_apply _
    rw [he]
    rfl
  · exact ((h.remaining_iff _).mpr ⟨r, rfl⟩ hw).elim

include e in
theorem middle_site (r : Fin (P.output (Δ.rule i)).length)
    (t : Fin (P.input (Δ.rule j)).length) (hr : r.val = t.val) :
    h.outputs h (.inl r) = g.inputs g.ready (.inl t) := by
  apply Subtype.ext
  change (h.outputs h (.inl r)).val = Δ.edge.symm ⟨(some j, t), t.isLt⟩
  apply Δ.edge.eq_symm_apply.mpr
  apply Subtype.ext
  rw [(e.middle (h.outputs h (.inl r)).val rfl).1]
  exact Prod.ext rfl hr

end

end B0190.Statements.Diagram.DeletionSites
