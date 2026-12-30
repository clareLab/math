module

public import B0190.Pictures.Frontiers
public import B0190.Pictures.Coordinates

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α V : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {Δ : Diagram P G a b} {i j : Fin Δ.cells} {S T U W : Finset (Fin Δ.cells)}

def crossingCongr (Δ : Diagram P G a b) {S T U W : Finset (Fin Δ.cells)}
    (h : S = U) (k : T = W) :
    Δ.Crossing S T ≃ Δ.Crossing U W where
  toFun s := ⟨s.val, by rw [← h, ← k]; exact s.property⟩
  invFun s := ⟨s.val, by rw [h, k]; exact s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure CutStep (Δ : Diagram P G a b) (S : Finset (Fin Δ.cells)) (i : Fin Δ.cells)
    (T : Finset (Fin Δ.cells)) : Prop where
  cut : Δ.IsCut S
  ready : Δ.Ready S i
  eq : T = insert i S

namespace CutStep

theorem next (h : Δ.CutStep S i T) : Δ.IsCut T := by
  rw [h.eq]
  exact h.cut.insert h.ready

theorem independent (h : Δ.CutStep S i T) (hj : Δ.Ready S j) (hn : j ≠ i) :
    Δ.CutStep T j (insert j T) := by
  refine ⟨h.next, ?_, rfl⟩
  rw [h.eq]
  exact hj.insert_of_ne hn

def inputs (h : Δ.CutStep T i W) (hs : Δ.Ready S i) :
    Fin (P.input (Δ.rule i)).length ⊕ Δ.Crossing S W ≃ Δ.Crossing S T :=
  (Equiv.sumCongr (Equiv.refl _) (crossingCongr Δ rfl h.eq)).trans (hs.incoming h.ready.1)

def outputs (h : Δ.CutStep S i U) (ht : Δ.CutStep T i W) :
    Fin (P.output (Δ.rule i)).length ⊕ Δ.Crossing S W ≃ Δ.Crossing U W :=
  (outgoing h.ready.1 (show Δ.IsCut (W.erase i) by
    rw [ht.eq, Finset.erase_insert ht.ready.1]
    exact ht.cut)).trans (crossingCongr Δ h.eq.symm rfl)

abbrev Assignments (Δ : Diagram P G a b) (V : Type*) (S : Finset (Fin Δ.cells)) :=
  Δ.Frontier S → V

variable {X Y I : Type*} [Fintype I] [Fintype V] {M D N : ℕ}
  {d : I → Fin (M + 1) → ℕ} {L : Fin N → Type*}

def Realizes (h : Δ.CutStep S i T) (f : Fin N → I)
    (x : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V))
    (y : Fin N × Y ≃ (Fin (P.output (Δ.rule i)).length → V))
    (u : ∀ t, L t → X × LevelPoint d (f t)) (v : ∀ t, L t → Y × LevelPoint d (f t))
    (F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D) :
    Prop :=
  RespectsFactors f u v (splitCoordinates (h.inputs h.ready) x)
    (splitCoordinates (h.outputs h) y) F

theorem exists_realization [Fintype X] [Fintype Y] [Nonempty V] (h : Δ.CutStep S i T)
    (f : Fin N → I)
    (x : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V))
    (y : Fin N × Y ≃ (Fin (P.output (Δ.rule i)).length → V))
    (e : ∀ t (j : Fin M), X × Fin (d (f t) j.castSucc) ≃ Y × Fin (d (f t) j.succ))
    (ha : IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
    (hb : IsCommonMultiple (Assignments Δ V T) (LevelFibre d) D) :
    ∃ F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D,
      h.Realizes f x y (levelSource d f) (levelTarget d f e) F := by
  obtain ⟨F, hf, _⟩ := exists_equiv_of_levels d f e (splitCoordinates (h.inputs h.ready) x)
    (splitCoordinates (h.outputs h) y) ha hb
  exact ⟨F, hf⟩

theorem exists_reverse_realization [Fintype X] [Fintype Y] [Nonempty V]
    (h : Δ.CutStep S i T) (f : Fin N → I)
    (x : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V))
    (y : Fin N × Y ≃ (Fin (P.output (Δ.rule i)).length → V))
    (e : ∀ t (j : Fin M), Y × Fin (d (f t) j.castSucc) ≃ X × Fin (d (f t) j.succ))
    (ha : IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
    (hb : IsCommonMultiple (Assignments Δ V T) (LevelFibre d) D) :
    ∃ F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D,
      h.Realizes f x y (levelTarget d f e) (levelSource d f) F := by
  obtain ⟨F, _, hf⟩ := exists_equiv_of_levels d f e (splitCoordinates (h.outputs h) y)
    (splitCoordinates (h.inputs h.ready) x) hb ha
  exact ⟨F.symm, hf⟩

end CutStep

end

end B0190.Statements.Diagram
