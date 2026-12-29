module

public import B0190.Pictures.CutInterchange

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {M D N : ℕ} {Δ : Diagram P G a b} {i : Fin Δ.cells}
  {S T : Finset (Fin Δ.cells)} {V : Type} {d : I → Fin (M + 1) → ℕ}

structure CellTable (Δ : Diagram P G a b) (V : Type) (d : I → Fin (M + 1) → ℕ)
    (N : ℕ) (i : Fin Δ.cells) where
  X : Type
  Y : Type
  instX : Fintype X
  instY : Fintype Y
  L : Fin N → Type
  factor : Fin N → I
  input : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V)
  output : Fin N × Y ≃ (Fin (P.output (Δ.rule i)).length → V)
  source : ∀ t, L t → X × LevelPoint d (factor t)
  target : ∀ t, L t → Y × LevelPoint d (factor t)
  source_injective : ∀ t, Function.Injective (source t)
  target_injective : ∀ t, Function.Injective (target t)
  balance : ∀ t l, @Fintype.card X instX * d (factor t) (source t l).2.1 =
    @Fintype.card Y instY * d (factor t) (target t l).2.1
  excluded : Fin (M + 1)
  covers : CoversLevels factor source excluded

attribute [instance] CellTable.instX CellTable.instY

namespace CellTable

variable {X Y : Type} [Fintype X] [Fintype Y] (f : Fin N → I)
  (x : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V))
  (y : Fin N × Y ≃ (Fin (P.output (Δ.rule i)).length → V))

def forward (e : ∀ t (j : Fin M), X × Fin (d (f t) j.castSucc) ≃ Y × Fin (d (f t) j.succ)) :
    Δ.CellTable V d N i where
  X := X
  Y := Y
  instX := inferInstance
  instY := inferInstance
  L := InputLevels d f X
  factor := f
  input := x
  output := y
  source := levelSource d f
  target := levelTarget d f e
  source_injective := levelSource_injective d f
  target_injective := levelTarget_injective d f e
  balance := by
    rintro t ⟨j, p⟩
    simpa only [Fintype.card_prod, Fintype.card_fin, levelSource, levelTarget] using
      Fintype.card_congr (e t j)
  excluded := Fin.last M
  covers := coversLevels_source d f

def backward (e : ∀ t (j : Fin M), Y × Fin (d (f t) j.castSucc) ≃ X × Fin (d (f t) j.succ)) :
    Δ.CellTable V d N i where
  X := X
  Y := Y
  instX := inferInstance
  instY := inferInstance
  L := InputLevels d f Y
  factor := f
  input := x
  output := y
  source := levelTarget d f e
  target := levelSource d f
  source_injective := levelTarget_injective d f e
  target_injective := levelSource_injective d f
  balance := by
    rintro t ⟨j, p⟩
    simpa only [Fintype.card_prod, Fintype.card_fin, levelSource, levelTarget] using
      (Fintype.card_congr (e t j)).symm
  excluded := 0
  covers := coversLevels_target d f e

variable [Fintype I] [Fintype V] [Nonempty V] (A : Δ.CellTable V d N i)

theorem exists_equiv (h : Δ.CutStep S i T)
    (ha : IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
    (hb : IsCommonMultiple (Assignments Δ V T) (LevelFibre d) D) :
    ∃ F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D,
      h.Realizes A.factor A.input A.output A.source A.target F := by
  let e := splitCoordinates (h.inputs h.ready) A.input
  let g := splitCoordinates (h.outputs h) A.output
  have hw (t l) :
      Fintype.card (Assignments Δ V S) * d (A.factor t) (A.source t l).2.1 =
      Fintype.card (Assignments Δ V T) * d (A.factor t) (A.target t l).2.1 := by
    rw [← Fintype.card_congr e, ← Fintype.card_congr g]
    simp only [Fintype.card_prod]
    have he := A.balance t l
    simp only [mul_assoc]
    rw [mul_left_comm (Fintype.card A.X), he, mul_left_comm (Fintype.card A.Y)]
  obtain ⟨F, hf, _⟩ := exists_equiv_in_context A.factor A.source A.target e g ha hb
    A.source_injective A.target_injective hw
  exact ⟨F, hf⟩

end CellTable

end

end B0190.Statements.Diagram
