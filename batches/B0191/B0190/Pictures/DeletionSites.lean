module

public import B0190.Pictures.DipoleSites
public import B0190.Pictures.Colouring
public import B0190.Pictures.Frontiers

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {Δ Γ : Diagram P G a a} {i j : Fin Δ.cells}

structure DeletionSites (Δ Γ : Diagram P G a a) (i j : Fin Δ.cells) where
  cell : Fin Γ.cells → Fin Δ.cells
  injective : Function.Injective cell
  range : ∀ c, (c ≠ i ∧ c ≠ j) ↔ c ∈ Set.range cell
  rule : ∀ k, Δ.rule (cell k) = Γ.rule k
  inverse : Δ.rule j = ((Δ.rule i).1, !(Δ.rule i).2)
  middle : ∀ s : Site (P.sourceWord a Δ.rule), s.val.1 = some i →
    (Δ.edge s).val = (some j, s.val.2) ∧ (Δ.label s).2 = 1
  before : ∀ s : Site (P.sourceWord a Δ.rule), (Δ.edge s).val.1 = some j → s.val.1 = some i
  join : ∀ (s : Site (P.sourceWord a Γ.rule)) (w : Site (P.sourceWord a Δ.rule)),
    w.val = (s.val.1.map cell, s.val.2) →
    ((Δ.edge w).val.1 ≠ some i →
      (Δ.edge w).val = ((Γ.edge s).val.1.map cell, (Γ.edge s).val.2) ∧ Γ.label s = Δ.label w) ∧
    ((Δ.edge w).val.1 = some i → ∀ t : Site (P.sourceWord a Δ.rule),
      t.val = (some j, (Δ.edge w).val.2) →
      (Δ.edge t).val = ((Γ.edge s).val.1.map cell, (Γ.edge s).val.2) ∧
        ∃ (x : α) (g h : G x), Δ.label w = ⟨x, g⟩ ∧ Δ.label t = ⟨x, h⟩ ∧
          Γ.label s = ⟨x, g * h⟩)

theorem IsDipoleDeletion.sites (hd : Δ.IsDipoleDeletion Γ)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) : ∃ i j, Nonempty (DeletionSites Δ Γ i j) := by
  obtain ⟨i, j, e, hi, hm, he, hr, hq, hj⟩ := hd
  have hp : Δ.IsDipole i j := ⟨hi, hm⟩
  obtain ⟨D⟩ := hp.exists_removal hn
  exact ⟨i, j, ⟨e, he, hr, hq, hi, hm, fun s => (D.edge_middle_iff s).mp, hj⟩⟩

namespace DeletionSites

variable (e : DeletionSites Δ Γ i j)

theorem excludes (k : Fin Γ.cells) : e.cell k ≠ i ∧ e.cell k ≠ j :=
  (e.range _).mpr ⟨k, rfl⟩

include e in
theorem outer : P.output (Δ.rule j) = P.input (Δ.rule i) := by
  rw [e.inverse]
  cases Δ.rule i with
  | mk r d => cases d <;> rfl

def source (s : Γ.Edge) : Δ.Edge :=
  ⟨(s.val.1.map e.cell, s.val.2), by
    have hh : P.sourceWord a Δ.rule (s.val.1.map e.cell) = P.sourceWord a Γ.rule s.val.1 := by
      cases s.val.1 with
      | none => rfl
      | some k => simp [Presentation.sourceWord, e.rule]
    change s.val.2 < (P.sourceWord a Δ.rule (s.val.1.map e.cell)).length
    rw [hh]
    exact s.property⟩

def exit (s : Γ.Edge) (h : (Δ.edge (e.source s)).val.1 = some i) : Δ.Edge :=
  ⟨(some j, (Δ.edge (e.source s)).val.2), by
    have hh := (Δ.edge (e.source s)).property
    rw [h] at hh
    change _ < (P.output (Δ.rule j)).length
    rw [e.outer]
    exact hh⟩

def pull (S : Finset (Fin Δ.cells)) := Finset.univ.filter fun k => e.cell k ∈ S

theorem mem_pull (S : Finset (Fin Δ.cells)) (k : Fin Γ.cells) :
    k ∈ e.pull S ↔ e.cell k ∈ S := by simp [pull]

theorem pull_insert (S : Finset (Fin Δ.cells)) (k : Fin Γ.cells) :
    e.pull (insert (e.cell k) S) = insert k (e.pull S) := by
  ext
  simp [mem_pull, e.injective.eq_iff]

theorem pull_pair (S : Finset (Fin Δ.cells)) :
    e.pull (insert j (insert i S)) = e.pull S := by
  ext k
  simp [mem_pull, (e.excludes k).1, (e.excludes k).2]

theorem ready {S : Finset (Fin Δ.cells)} (hs : Δ.IsCut S) {k : Fin Γ.cells}
    (hk : Δ.Ready S (e.cell k)) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) :
    Γ.Ready (e.pull S) k := by
  refine ⟨fun h => hk.1 ((e.mem_pull _ _).mp h), ?_⟩
  intro s u hu ht
  apply (e.mem_pull _ _).mpr
  have hw : (e.source s).val.1 = some (e.cell u) := congrArg (Option.map e.cell) hu
  obtain ⟨ha, hb⟩ := e.join s (e.source s) rfl
  by_cases h : (Δ.edge (e.source s)).val.1 = some i
  · have hj : j ∈ S := hk.2 (e.exit s h) j rfl (by rw [(hb h (e.exit s h) rfl).1, ht]; rfl)
    let w : Δ.Edge := ⟨(some i, 0), List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).2⟩
    have hi := hs w i j rfl (congrArg Prod.fst (e.middle w rfl).1) hj
    exact hs (e.source s) _ _ hw h hi
  · exact hk.2 (e.source s) _ hw (by rw [(ha h).1, ht]; rfl)

end DeletionSites

end

end B0190.Statements.Diagram
