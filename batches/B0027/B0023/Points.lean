module

public import B0023.Statements.Basic

@[expose] public section

namespace B0023
open Statements

variable {X Z H : Type}

structure Hollow (test : Z → H → Prop) (e : X → Z) : Prop where
  miss : ∀ h, ∃ x, ¬ test (e x) h
  repair : ∀ x, ∃ h, ∀ y, y ≠ x → test (e y) h

theorem point_hollow [DecidableEq X] : Hollow (point (X := X)) (fun x => (x, false)) := by
  constructor
  · exact fun h => ⟨h, by simp [point]⟩
  exact fun x => ⟨x, fun y ne => by simp [point, ne]⟩

end B0023
