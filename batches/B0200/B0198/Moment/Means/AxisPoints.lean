module

public import B0198.Moment.Means.CubeVertices
public import B0198.Moment.Cube.Defs

@[expose] public section

namespace B0198.Moment.Means

open B0198.Sums B0198.Moment.Cube

theorem vertex_false (l : List Axis) (x y : Points l) : vertex l (fun _ => false) x y = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (if false = true then b else a, vertex l (fun _ => false) x y) = (a, x)
    rw [ih]
    rfl

theorem vertex_true (l : List Axis) (x y : Points l) : vertex l (fun _ => true) x y = y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (if true = true then b else a, vertex l (fun _ => true) x y) = (b, y)
    rw [ih]
    rfl

theorem length_axisList (n : ℕ) (ax : Fin n → Axis) : (axisList n ax).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (axisList n fun i => ax i.succ).length + 1 = n + 1
    rw [ih]

theorem pointValue_vertex (n : ℕ) (ax : Fin n → Axis) (ε : Fin (axisList n ax).length → Bool)
    (x y : Points (axisList n ax)) (i : Fin n) :
    pointValue n ax (vertex (axisList n ax) ε x y) i =
      if ε (Fin.cast (length_axisList n ax).symm i) then pointValue n ax y i
      else pointValue n ax x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    refine Fin.cases ?_ (fun j => ?_) i
    · change (if ε ⟨0, Nat.succ_pos _⟩ then b else a) =
        if ε (Fin.cast (length_axisList (n + 1) ax).symm 0) then b else a
      rfl
    · change pointValue n (fun i => ax i.succ)
          (vertex (axisList n fun i => ax i.succ) (fun i => ε i.succ) x y) j =
        if ε (Fin.cast (length_axisList (n + 1) ax).symm j.succ) then
          pointValue n (fun i => ax i.succ) y j else pointValue n (fun i => ax i.succ) x j
      rw [ih]
      rfl

theorem apart_axisList_iff (n : ℕ) (ax : Fin n → Axis) (x y : Points (axisList n ax)) :
    apart (axisList n ax) x y ↔ ∀ i, pointValue n ax x i ≠ pointValue n ax y i := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ n ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change a ≠ b ∧ apart (axisList n fun i => ax i.succ) x y ↔ _
    rw [ih, Fin.forall_fin_succ]
    exact Iff.rfl

end B0198.Moment.Means
