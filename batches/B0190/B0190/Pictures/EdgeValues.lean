module

public import B0190.Pictures.CutRectangles

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {V : Type} {M D N : ℕ} {d : I → Fin (M + 1) → ℕ} {Δ : Diagram P G a b}
  {S T : Finset (Fin Δ.cells)} {i : Fin Δ.cells}

abbrev EdgeValues (Δ : Diagram P G a b) (V : Type) := Site (P.sourceWord a Δ.rule) → V

def inputValues (Δ : Diagram P G a b) (i : Fin Δ.cells) (u : Δ.EdgeValues V) :
    Fin (P.input (Δ.rule i)).length → V :=
  fun k => u (Δ.edge.symm ⟨(some i, k), k.isLt⟩)

def outputValues (Δ : Diagram P G a b) (i : Fin Δ.cells) (u : Δ.EdgeValues V) :
    Fin (P.output (Δ.rule i)).length → V :=
  fun k => u ⟨(some i, k), k.isLt⟩

def CellTable.Applies (A : Δ.CellTable V d N i) (u : Δ.EdgeValues V)
    (p q : Auxiliary d) : Prop :=
  ∃ t l, Δ.inputValues i u = A.input (t, (A.source t l).1) ∧
    Δ.outputValues i u = A.output (t, (A.target t l).1) ∧
    p (A.factor t) = (A.source t l).2 ∧ q = Function.update p (A.factor t) (A.target t l).2

def restrictValues (Δ : Diagram P G a b) (u : Δ.EdgeValues V) (S : Finset (Fin Δ.cells)) :
    Assignments Δ V S := fun s => u s.val

theorem CutStep.input_eq (h : Δ.CutStep S i T) (u : Δ.EdgeValues V) (A : Δ.CellTable V d N i)
    (t : Fin N) (x : A.X) (hx : Δ.inputValues i u = A.input (t, x)) :
    Δ.restrictValues u S = splitCoordinates (h.inputs h.ready) A.input
      (t, x, fun j => u j.val) := by
  funext s
  obtain ⟨k | j, rfl⟩ := (h.inputs h.ready).surjective s
  · rw [splitCoordinates_left]
    exact congrFun hx k
  · rw [splitCoordinates_right]
    rfl

theorem CutStep.output_eq (h : Δ.CutStep S i T) (u : Δ.EdgeValues V) (A : Δ.CellTable V d N i)
    (t : Fin N) (y : A.Y) (hy : Δ.outputValues i u = A.output (t, y)) :
    Δ.restrictValues u T = splitCoordinates (h.outputs h) A.output
      (t, y, fun j => u j.val) := by
  funext s
  obtain ⟨k | j, rfl⟩ := (h.outputs h).surjective s
  · rw [splitCoordinates_left]
    exact congrFun hy k
  · rw [splitCoordinates_right]
    rfl

variable [Fintype I] [Fintype V] {A : Δ.CellTable V d N i}
  {F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D}

theorem CellTable.Applies.step {u : Δ.EdgeValues V} (h : Δ.CutStep S i T)
    (hf : h.Realizes A.factor A.input A.output A.source A.target F)
    (p : Configurations d (Assignments Δ V S) D) (hp : p.1.1 = Δ.restrictValues u S)
    {q : Auxiliary d} (ha : A.Applies u p.1.2 q) :
    (F p).1.1 = Δ.restrictValues u T ∧ (F p).1.2 = q ∧ (F p).2.val = p.2.val := by
  obtain ⟨t, l, hx, hy, he, rfl⟩ := ha
  rw [h.output_eq u A _ _ hy]
  exact hf t l _ p (hp.trans (h.input_eq u A _ _ hx)) he

omit [Fintype I] [Fintype V] in
theorem CutStep.extend_values (h : Δ.CutStep S i T) (A : Δ.CellTable V d N i)
    (t : Fin N) (l : A.L t) (s : Δ.Crossing S T → V) (v : Δ.EdgeValues V)
    (hv : Δ.restrictValues v T = splitCoordinates (h.outputs h) A.output
      (t, (A.target t l).1, s)) :
    ∃ u : Δ.EdgeValues V, Δ.inputValues i u = A.input (t, (A.source t l).1) ∧
      Δ.outputValues i u = A.output (t, (A.target t l).1) ∧
      Δ.restrictValues u S = splitCoordinates (h.inputs h.ready) A.input
        (t, (A.source t l).1, s) ∧
      ∀ w, (Δ.edge w).val.1 ≠ some i → u w = v w := by
  let u : Δ.EdgeValues V := fun w =>
    if he : (Δ.edge w).val.1 = some i then
      A.input (t, (A.source t l).1) ⟨(Δ.edge w).val.2, by
        have hk := (Δ.edge w).property
        rw [he] at hk
        exact hk⟩
    else v w
  have hx : Δ.inputValues i u = A.input (t, (A.source t l).1) := by
    funext j
    simp [inputValues, u]
  have he (w) (hw : (Δ.edge w).val.1 ≠ some i) : u w = v w := by simp [u, hw]
  have ht : Δ.restrictValues u T = Δ.restrictValues v T := by
    funext w
    exact he w.val fun hi => w.property.2 i hi (by rw [h.eq]; simp)
  refine ⟨u, hx, ?_, ?_, he⟩
  · funext j
    have hh := congrFun (ht.trans hv) (h.outputs h (.inl j))
    rw [splitCoordinates_left] at hh
    exact hh
  · rw [h.input_eq u A _ _ hx]
    have hs : (fun w : Δ.Crossing S T => u w.val) = s := by
      funext w
      have hh := congrFun (ht.trans hv) (h.outputs h (.inr w))
      rw [splitCoordinates_right] at hh
      exact hh
    rw [hs]

end

end B0190.Statements.Diagram
