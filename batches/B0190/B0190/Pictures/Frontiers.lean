module

public import B0190.Pictures.CellOrders

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  (Δ : Diagram P G a b)

abbrev Crossing (S T : Finset (Fin Δ.cells)) :=
  {s : Site (P.sourceWord a Δ.rule) //
    (∀ i, s.val.1 = some i → i ∈ S) ∧ (∀ j, (Δ.edge s).val.1 = some j → j ∉ T)}

abbrev Frontier (S : Finset (Fin Δ.cells)) := Δ.Crossing S S

def startEquiv : Fin a.length ≃ Δ.Frontier ∅ where
  toFun i := ⟨⟨(none, i), i.isLt⟩, by simp⟩
  invFun s := ⟨s.val.val.2, by
    have h := s.val.property
    have hs : s.val.val.1 = none := by
      cases he : s.val.val.1 with
      | none => rfl
      | some i => exact (Finset.notMem_empty i (s.property.1 i he)).elim
    rw [hs] at h
    exact h⟩
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change none = s.val.val.1
    cases he : s.val.val.1 with
    | none => rfl
    | some i => exact (Finset.notMem_empty i (s.property.1 i he)).elim

def endEquiv : Fin b.length ≃ Δ.Frontier Finset.univ where
  toFun i := ⟨Δ.edge.symm ⟨(none, i), i.isLt⟩, by simp⟩
  invFun s := ⟨(Δ.edge s.val).val.2, by
    have h := (Δ.edge s.val).property
    have hs : (Δ.edge s.val).val.1 = none := by
      cases he : (Δ.edge s.val).val.1 with
      | none => rfl
      | some i => exact (s.property.2 i he (Finset.mem_univ _)).elim
    rw [hs] at h
    exact h⟩
  left_inv i := by simp
  right_inv s := by
    apply Subtype.ext
    apply Δ.edge.symm_apply_eq.mpr
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change none = (Δ.edge s.val).val.1
    cases he : (Δ.edge s.val).val.1 with
    | none => rfl
    | some i => exact (s.property.2 i he (Finset.mem_univ _)).elim

variable {Δ} {S T : Finset (Fin Δ.cells)} {i : Fin Δ.cells}

def Ready.incoming (h : Δ.Ready S i) (ht : i ∉ T) :
    Fin (P.input (Δ.rule i)).length ⊕ Δ.Crossing S (insert i T) ≃ Δ.Crossing S T where
  toFun
    | .inl k => ⟨Δ.edge.symm ⟨(some i, k), k.isLt⟩,
        fun j hj => h.2 (Δ.edge.symm ⟨(some i, k), k.isLt⟩) j hj (by simp), by simp [ht]⟩
    | .inr s => ⟨s.val, s.property.1,
        fun j hj hj' => s.property.2 j hj (Finset.mem_insert_of_mem hj')⟩
  invFun s :=
    if hs : (Δ.edge s.val).val.1 = some i then
      .inl ⟨(Δ.edge s.val).val.2, by
        have hk := (Δ.edge s.val).property
        rw [hs] at hk
        exact hk⟩
    else
      .inr ⟨s.val, s.property.1, by
        intro j hj hj'
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact hs hj
        · exact s.property.2 j hj hj'⟩
  left_inv p := by
    cases p with
    | inl k => simp
    | inr s =>
      have hn : (Δ.edge s.val).val.1 ≠ some i := fun hi =>
        s.property.2 i hi (Finset.mem_insert_self _ _)
      simp [hn]
  right_inv s := by
    dsimp only
    by_cases hs : (Δ.edge s.val).val.1 = some i
    · rw [dite_eq_left hs]
      apply Subtype.ext
      apply Δ.edge.symm_apply_eq.mpr
      exact Subtype.ext (Prod.ext hs.symm rfl)
    · rw [dite_eq_right hs]

theorem IsCut.target_notMem (ht : Δ.IsCut T) (hi : i ∉ T)
    (s : Site (P.sourceWord a Δ.rule)) (hs : s.val.1 = some i) :
    ∀ j, (Δ.edge s).val.1 = some j → j ∉ T :=
  fun j hj hj' => hi (ht s i j hs hj hj')

def outgoing (hi : i ∉ S) (ht : Δ.IsCut (T.erase i)) :
    Fin (P.output (Δ.rule i)).length ⊕ Δ.Crossing S T ≃ Δ.Crossing (insert i S) T where
  toFun
    | .inl k => ⟨⟨(some i, k), k.isLt⟩, by simp, by
        intro j hj hj'
        have hne : j ≠ i := by
          intro heq
          subst j
          obtain ⟨d, hd⟩ := Δ.acyclic
          exact (lt_irrefl _ (hd ⟨(some i, k), k.isLt⟩ i i rfl hj))
        exact ht.target_notMem (Finset.notMem_erase i T) ⟨(some i, k), k.isLt⟩ rfl j hj
          (Finset.mem_erase.mpr ⟨hne, hj'⟩)⟩
    | .inr s => ⟨s.val, fun j hj => Finset.mem_insert_of_mem (s.property.1 j hj), s.property.2⟩
  invFun s :=
    if hs : s.val.val.1 = some i then
      .inl ⟨s.val.val.2, by
        have hk := s.val.property
        rw [hs] at hk
        exact hk⟩
    else
      .inr ⟨s.val, by
        intro j hj
        rcases Finset.mem_insert.mp (s.property.1 j hj) with rfl | hj'
        · exact (hs hj).elim
        · exact hj', s.property.2⟩
  left_inv p := by
    cases p with
    | inl k => simp
    | inr s =>
      have hn : s.val.val.1 ≠ some i := fun hi' => hi (s.property.1 i hi')
      simp [hn]
  right_inv s := by
    dsimp only
    by_cases hs : s.val.val.1 = some i
    · rw [dite_eq_left hs]
      exact Subtype.ext (Subtype.ext (Prod.ext hs.symm rfl))
    · rw [dite_eq_right hs]

end

end B0190.Statements.Diagram
