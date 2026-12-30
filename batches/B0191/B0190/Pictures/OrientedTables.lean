module

public import B0190.Pictures.BoundaryBlocks

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {V X Y : Type} [Fintype X] [Fintype Y] {N M : ℕ}

structure LevelTable (X Y : Type) [Fintype X] [Fintype Y] (d : Fin (M + 1) → ℕ) where
  domain : Type
  left : domain → X × (Σ j, Fin (d j))
  right : domain → Y × (Σ j, Fin (d j))
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  balance : ∀ l, Fintype.card X * d (left l).2.1 = Fintype.card Y * d (right l).2.1
  first : Fin (M + 1)
  last : Fin (M + 1)
  covers_left : ∀ x (p : Σ j, Fin (d j)), p.1 ≠ last → (x, p) ∈ Set.range left
  covers_right : ∀ y (p : Σ j, Fin (d j)), p.1 ≠ first → (y, p) ∈ Set.range right

namespace LevelTable

variable {d : Fin (M + 1) → ℕ}

def symm (A : LevelTable X Y d) : LevelTable Y X d where
  domain := A.domain
  left := A.right
  right := A.left
  left_injective := A.right_injective
  right_injective := A.left_injective
  balance l := (A.balance l).symm
  first := A.last
  last := A.first
  covers_left := A.covers_right
  covers_right := A.covers_left

def ofEquiv (e : ∀ j : Fin M, X × Fin (d j.castSucc) ≃ Y × Fin (d j.succ)) :
    LevelTable X Y d where
  domain := InputLevels (fun _ : Unit => d) id X ()
  left := levelSource (fun _ : Unit => d) id ()
  right := levelTarget (fun _ : Unit => d) id (fun _ => e) ()
  left_injective := levelSource_injective (fun _ : Unit => d) id ()
  right_injective := levelTarget_injective (fun _ : Unit => d) id (fun _ => e) ()
  balance := by
    rintro ⟨j, p⟩
    simpa only [Fintype.card_prod, Fintype.card_fin, levelSource, levelTarget] using
      Fintype.card_congr (e j)
  first := 0
  last := Fin.last M
  covers_left := fun x p => (mem_range_levelSource (fun _ : Unit => d) id () x p).mpr
  covers_right := fun y p =>
    (mem_range_levelTarget (fun _ : Unit => d) id (fun _ => e) () y p).mpr

def changeDimension {r : Fin (M + 1) → ℕ} (h : r = d) :
    (Σ j, Fin (d j)) ≃ (Σ j, Fin (r j)) :=
  Equiv.sigmaCongrRight fun j => finCongr (congrFun h.symm j)

theorem covers_change {r : Fin (M + 1) → ℕ} (h : r = d) (A : LevelTable X Y d) :
    ∀ x (p : Σ j, Fin (r j)), p.1 ≠ A.last →
      (x, p) ∈ Set.range (fun l => ((A.left l).1, changeDimension h (A.left l).2)) := by
  subst r
  exact A.covers_left

def toCellTable {Δ : Diagram P G a b} {i : Fin Δ.cells} {r : I → Fin (M + 1) → ℕ}
    (A : LevelTable X Y d) (f : Fin N → I) (hf : ∀ t, r (f t) = d)
    (x : Fin N × X ≃ (Fin (P.input (Δ.rule i)).length → V))
    (y : Fin N × Y ≃ (Fin (P.output (Δ.rule i)).length → V)) :
    Δ.CellTable V r N i where
  X := X
  Y := Y
  instX := inferInstance
  instY := inferInstance
  factor := f
  L := fun _ => A.domain
  input := x
  output := y
  source t l := ((A.left l).1, changeDimension (hf t) (A.left l).2)
  target t l := ((A.right l).1, changeDimension (hf t) (A.right l).2)
  source_injective t := (Equiv.prodCongr (Equiv.refl X) (changeDimension (hf t))).injective.comp
    A.left_injective
  target_injective t := (Equiv.prodCongr (Equiv.refl Y) (changeDimension (hf t))).injective.comp
    A.right_injective
  balance t l := by
    change Fintype.card X * r (f t) (A.left l).2.1 = Fintype.card Y * r (f t) (A.right l).2.1
    rw [hf t]
    exact A.balance l
  excluded := A.last
  covers t := covers_change (hf t) A

end LevelTable

end

end B0190.Statements.Diagram
