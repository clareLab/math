module

public import B0190.Pictures.Representatives
public import B0190.Pictures.Edges

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

structure IsDipole (Δ : Diagram P G a b) (i j : Fin Δ.cells) : Prop where
  inverse : Δ.rule j = ((Δ.rule i).1, !(Δ.rule i).2)
  middle : ∀ s : Site (P.sourceWord a Δ.rule), s.val.1 = some i →
    (Δ.edge s).val = (some j, s.val.2) ∧ (Δ.label s).2 = 1

structure Removal (Δ : Diagram P G a b) (i j : Fin Δ.cells) where
  dipole : Δ.IsDipole i j
  cells : ℕ
  e : Fin cells → Fin Δ.cells
  injective : Function.Injective e
  range : ∀ c, (c ≠ i ∧ c ≠ j) ↔ c ∈ Set.range e
  height : Fin Δ.cells → ℕ
  lt : height i < height j
  increasing : ∀ (s : Site (P.sourceWord a Δ.rule)) (p q : Fin Δ.cells),
    s.val.1 = some p → (Δ.edge s).val.1 = some q → height p < height q

variable {Δ : Diagram P G a b} {i j : Fin Δ.cells}

theorem IsDipole.exists_removal (h : Δ.IsDipole i j)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) : Nonempty (Removal Δ i j) := by
  let S := {k : Fin Δ.cells // k ≠ i ∧ k ≠ j}
  let f := (Fintype.equivFin S).symm
  obtain ⟨d, hd⟩ := Δ.acyclic
  refine ⟨⟨h, Fintype.card S, fun k => (f k).val, Subtype.val_injective.comp f.injective,
    ?_, d, ?_, hd⟩⟩
  · intro c
    constructor
    · intro hc
      obtain ⟨k, hk⟩ := f.surjective ⟨c, hc⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact (f k).property
  · let t : Site (P.sourceWord a Δ.rule) :=
      ⟨(some i, 0), List.length_pos_iff.mpr (rule_sides_nonempty hn (Δ.rule i)).2⟩
    exact hd t i j rfl (by rw [(h.middle t rfl).1])

namespace Removal

variable (D : Removal Δ i j)

def rule : Fin D.cells → P.Name × Bool := Δ.rule ∘ D.e

include D in
theorem outer : P.output (Δ.rule j) = P.input (Δ.rule i) := by
  rw [D.dipole.inverse]
  cases Δ.rule i with
  | mk r d => cases d <;> rfl

include D in
theorem inner : P.input (Δ.rule j) = P.output (Δ.rule i) := by
  rw [D.dipole.inverse]
  cases Δ.rule i with
  | mk r d => cases d <;> rfl

theorem sourceWord (o : Option (Fin D.cells)) :
    P.sourceWord a Δ.rule (o.map D.e) = P.sourceWord a D.rule o := by cases o <;> rfl

theorem targetWord (o : Option (Fin D.cells)) :
    P.targetWord b Δ.rule (o.map D.e) = P.targetWord b D.rule o := by cases o <;> rfl

def source := Site.map D.e D.sourceWord

def target := Site.map D.e D.targetWord

theorem excludes (o : Option (Fin D.cells)) : o.map D.e ≠ some i ∧ o.map D.e ≠ some j := by
  cases o with
  | none => simp
  | some c => simpa using (D.range (D.e c)).mpr ⟨c, rfl⟩

theorem map_injective : Function.Injective (Option.map D.e) := by
  rintro (_ | x) (_ | y) h <;> simp [D.injective.eq_iff] at h ⊢
  exact h

theorem source_injective : Function.Injective D.source := by
  intro s t h
  have he := congrArg Subtype.val h
  have h₂ := congrArg Prod.snd he
  exact Subtype.ext (Prod.ext (D.map_injective (congrArg Prod.fst he)) h₂)

theorem target_injective : Function.Injective D.target := by
  intro s t h
  have he := congrArg Subtype.val h
  have h₂ := congrArg Prod.snd he
  exact Subtype.ext (Prod.ext (D.map_injective (congrArg Prod.fst he)) h₂)

theorem mem_source (s : Site (P.sourceWord a Δ.rule))
    (hi : s.val.1 ≠ some i) (hj : s.val.1 ≠ some j) : s ∈ Set.range D.source := by
  obtain ⟨⟨_ | c, k⟩, hk⟩ := s
  · exact ⟨⟨(none, k), hk⟩, rfl⟩
  · obtain ⟨p, rfl⟩ := (D.range c).mp ⟨fun h => hi (congrArg some h), fun h => hj (congrArg some h)⟩
    exact ⟨⟨(some p, k), hk⟩, rfl⟩

theorem mem_target (s : Site (P.targetWord b Δ.rule))
    (hi : s.val.1 ≠ some i) (hj : s.val.1 ≠ some j) : s ∈ Set.range D.target := by
  obtain ⟨⟨_ | c, k⟩, hk⟩ := s
  · exact ⟨⟨(none, k), hk⟩, rfl⟩
  · obtain ⟨p, rfl⟩ := (D.range c).mp ⟨fun h => hi (congrArg some h), fun h => hj (congrArg some h)⟩
    exact ⟨⟨(some p, k), hk⟩, rfl⟩

include D in
theorem edge_middle_iff (s : Site (P.sourceWord a Δ.rule)) :
    (Δ.edge s).val.1 = some j ↔ s.val.1 = some i := by
  refine ⟨fun h => ?_, fun h => congrArg Prod.fst (D.dipole.middle s h).1⟩
  have hk := (Δ.edge s).property
  rw [h] at hk
  let t : Site (P.sourceWord a Δ.rule) := ⟨(some i, (Δ.edge s).val.2), by
    change _ < (P.output (Δ.rule i)).length
    rwa [← D.inner]⟩
  have ht : Δ.edge t = Δ.edge s := Subtype.ext ((D.dipole.middle t rfl).1.trans
    (Prod.ext h.symm rfl))
  rw [← Δ.edge.injective ht]

end Removal

end Diagram

end

end B0190.Statements
