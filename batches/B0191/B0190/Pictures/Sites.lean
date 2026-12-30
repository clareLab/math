module

public import B0190.Statements.Pictures
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0190.Statements

noncomputable section

variable {α : Type*} {m n l : ℕ}
  {f : Option (Fin m) → List α} {g : Option (Fin n) → List α}
  {F : Option (Fin l) → List α}

abbrev CellSite (f : Option (Fin m) → List α) :=
  (i : Fin m) × Fin (f (some i)).length

def Site.boundary (f : Option (Fin m) → List α) (i : Fin (f none).length) : Site f :=
  ⟨(none, i), i.isLt⟩

def Site.cell (p : CellSite f) : Site f :=
  ⟨(some p.1, p.2), p.2.isLt⟩

theorem Site.cases_boundary_cell (p : Site f) :
    (∃ i, p = Site.boundary f i) ∨ ∃ i, p = Site.cell i := by
  obtain ⟨⟨_ | i, j⟩, hj⟩ := p
  · exact .inl ⟨⟨j, hj⟩, rfl⟩
  · exact .inr ⟨⟨i, j, hj⟩, rfl⟩

def Site.decomposition (f : Option (Fin m) → List α) :
    CellSite f ⊕ Fin (f none).length ≃ Site f where
  toFun := Sum.elim Site.cell (Site.boundary f)
  invFun
    | ⟨(none, i), h⟩ => .inr ⟨i, h⟩
    | ⟨(some c, i), h⟩ => .inl ⟨c, i, h⟩
  left_inv := by rintro (⟨c, i⟩ | i) <;> rfl
  right_inv := by rintro ⟨⟨_ | c, i⟩, h⟩ <;> rfl

def Site.map (e : Fin m → Fin l) (h : ∀ i, F (i.map e) = f i) (s : Site f) : Site F :=
  ⟨(s.val.1.map e, s.val.2), by change s.val.2 < (F _).length; rw [h]; exact s.property⟩

def Site.mapCell (e : Fin n → Fin l) (h : ∀ i, F (some (e i)) = g (some i))
    (t : CellSite g) : Site F :=
  ⟨(some (e t.1), t.2), by change t.2.val < (F _).length; rw [h]; exact t.2.isLt⟩

theorem Site.letter_map (e : Fin m → Fin l) (h : ∀ i, F (i.map e) = f i) (s : Site f) :
    (Site.map e h s).letter = s.letter := by
  simp [Site.letter, Site.map, h]

theorem Site.letter_mapCell (e : Fin n → Fin l) (h : ∀ i, F (some (e i)) = g (some i))
    (t : CellSite g) : (Site.mapCell e h t).letter = (Site.cell t).letter := by
  simp [Site.letter, Site.mapCell, Site.cell, h]

def Site.sumEquiv (e : Fin m ⊕ Fin n ≃ Fin l)
    (h : ∀ i, F (i.map (e ∘ .inl)) = f i) (k : ∀ i, F (some (e (.inr i))) = g (some i)) :
    Site f ⊕ CellSite g ≃ Site F :=
  Equiv.ofBijective (Sum.elim (Site.map (e ∘ .inl) h) (Site.mapCell (e ∘ .inr) k)) (by
    constructor
    · rintro (⟨⟨_ | i, a⟩, ha⟩ | ⟨i, a, ha⟩) (⟨⟨_ | j, b⟩, hb⟩ | ⟨j, b, hb⟩) he <;>
        simp [Site.map, Site.mapCell, Subtype.ext_iff] at he
      · obtain rfl := he
        rfl
      · obtain ⟨rfl, rfl⟩ := he
        rfl
      · obtain ⟨rfl, rfl⟩ := he
        rfl
    · rintro ⟨⟨_ | i, a⟩, ha⟩
      · refine ⟨.inl ⟨(none, a), ?_⟩, rfl⟩
        rw [← h]
        exact ha
      · obtain ⟨j | j, rfl⟩ := e.surjective i
        · refine ⟨.inl ⟨(some j, a), ?_⟩, rfl⟩
          rw [← h]
          exact ha
        · refine ⟨.inr ⟨j, a, ?_⟩, rfl⟩
          rw [← k]
          exact ha)

def Site.seamEquiv (f : Option (Fin m) → List α) (g : Option (Fin n) → List α)
    (h : f none = g none) : Site f ⊕ CellSite g ≃ Site g ⊕ CellSite f :=
  (Equiv.sumCongr (Site.decomposition f).symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr ((Equiv.sumComm _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) (finCongr (congrArg List.length h))).trans
          (Site.decomposition g))) (Equiv.refl _))))

end

end B0190.Statements
