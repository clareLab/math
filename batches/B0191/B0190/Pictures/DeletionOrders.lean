module

public import B0190.Pictures.DeletionSites

@[expose] public section

namespace B0190.Statements.Diagram.DeletionSites

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {Δ Γ : Diagram P G a a} {i j : Fin Δ.cells}
  (e : DeletionSites Δ Γ i j) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
  {S : Finset (Fin Δ.cells)} {l : List (Fin Δ.cells)}

include hn in
theorem suffix (h : Δ.CellOrder S l) (hs : Δ.IsCut S) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ r : List (Fin Γ.cells), l = r.map e.cell ∧ Γ.CellOrder (e.pull S) r := by
  induction h with
  | nil =>
    have hh : e.pull Finset.univ = Finset.univ := by ext; simp [mem_pull]
    exact ⟨[], rfl, by rw [hh]; exact .nil⟩
  | @cons S k l hk _ ih =>
    obtain ⟨u, rfl⟩ := (e.range k).mp
      ⟨fun h => hk.1 (h.symm ▸ hi), fun h => hk.1 (h.symm ▸ hj)⟩
    obtain ⟨r, hr, ht⟩ := ih (hs.insert hk) (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_of_mem hj)
    rw [e.pull_insert] at ht
    exact ⟨u :: r, by rw [List.map_cons, hr], .cons (e.ready hs hk hn) ht⟩

include hn in
theorem adjacent (h : Δ.CellOrder S l) (hs : Δ.IsCut S) (hi : i ∉ S) (hj : j ∉ S) :
    ∃ u v : List (Fin Γ.cells), Δ.CellOrder S (u.map e.cell ++ i :: j :: v.map e.cell) ∧
      Γ.CellOrder (e.pull S) (u ++ v) := by
  induction h with
  | nil => exact (hi (Finset.mem_univ _)).elim
  | @cons S k l hk ht ih =>
    have hkj : k ≠ j := by
      intro he
      let w : Δ.Edge := ⟨(some i, 0), List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).2⟩
      exact hi (hk.2 w i rfl (by rw [(e.middle w rfl).1, he]))
    by_cases hki : k = i
    · subst k
      have hr : Δ.Ready (insert i S) j := by
        refine ⟨by simp [Ne.symm hkj, hj], ?_⟩
        intro s u hu ht
        rw [Option.some.inj (hu.symm.trans (e.before _ ht))]
        exact Finset.mem_insert_self _ _
      obtain ⟨r, _, hl, _, _⟩ := ht.move_first hr
      obtain ⟨v, rfl, hv⟩ := e.suffix hn hl ((hs.insert hk).insert hr)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      rw [e.pull_pair] at hv
      exact ⟨[], v, .cons hk (.cons hr hl), hv⟩
    · obtain ⟨u, rfl⟩ := (e.range k).mp ⟨hki, hkj⟩
      obtain ⟨r, v, hr, hv⟩ := ih (hs.insert hk) (by simp [Ne.symm hki, hi])
        (by simp [Ne.symm hkj, hj])
      rw [e.pull_insert] at hv
      exact ⟨u :: r, v, .cons hk hr, .cons (e.ready hs hk hn) hv⟩

include hn in
theorem orders :
    ∃ u v : List (Fin Γ.cells), Δ.CellOrder ∅ (u.map e.cell ++ i :: j :: v.map e.cell) ∧
      Γ.CellOrder ∅ (u ++ v) := by
  obtain ⟨l, hl⟩ := Δ.exists_cellOrder ∅
  have hh := e.adjacent hn hl Δ.isCut_empty (by simp) (by simp)
  have he : e.pull ∅ = ∅ := by ext; simp [mem_pull]
  rwa [he] at hh

end

end B0190.Statements.Diagram.DeletionSites
