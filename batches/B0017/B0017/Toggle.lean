module

public import B0017.ProjImages
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {E : Type} [AddCommGroup E]

def lift (E : Type) [AddCommGroup E] : V →+ W × E where
  toFun t := (up t, 0)
  map_zero' := rfl
  map_add' x y := Prod.ext ((show ∀ x y, up (x+y) = up x + up y by decide +kernel) x y)
    (zero_add _).symm

def bump (w t u : V) := if u = w then t else 0

def shift (w t : V) (x : W × E) := x + lift E (bump w t (proj x))

theorem proj_lift (v : V) : proj (lift E v) = 0 := low_up _

theorem proj_shift (w t : V) (x : W × E) : proj (shift w t x) = proj x := by
  rw [shift, map_add, proj_lift, add_zero]

theorem shift_twice (w t : V) (x : W × E) : shift w t (shift w t x) = x := by
  rw [shift, proj_shift, shift, add_assoc, ← map_add, twice, map_zero, add_zero]

def toggle (E : Type) [AddCommGroup E] (w t : V) : Equiv.Perm (W × E) :=
  ⟨shift w t, shift w t, shift_twice _ _, shift_twice _ _⟩

theorem shift_mem (exp : ∀ t : E, t + t = 0) {w t : V}
    {H : AddSubgroup (W × E)} (x : W × E)
    (h : w ∉ projImage H ∨ t ∈ projImage H) : shift w t x ∈ H ↔ x ∈ H := by
  have f (y : W × E) (hy : y ∈ H) : shift w t y ∈ H := by
    unfold shift bump
    split
    · next eq =>
      have hw : w ∈ projImage H := ⟨y, hy, eq⟩
      exact H.add_mem hy (double_mem exp (h.resolve_left (fun off => off hw)))
    rwa [map_zero, add_zero]
  exact ⟨fun h => (shift_twice w t x) ▸ f (shift w t x) h, f _⟩

theorem shift_swap (exp : ∀ t : E, t + t = 0) {H : AddSubgroup (W × E)}
    (w t r : V) (same : t+r ∈ projImage H) (x : W × E) :
    shift w t (shift w r x) ∈ H ↔ x ∈ H := by
  have eq : shift w t (shift w r x) = shift w (t+r) x := by
    rw [shift, proj_shift, shift, shift, add_assoc, ← map_add]
    unfold bump
    split <;> simp [add_comm]
  rw [eq, shift_mem exp x (Or.inr same)]

def errorAt (i : Label) (w t u v : V) :=
  bump w t u + bump w t v + defect i u v + bump w t (u+v)

set_option synthInstance.maxSize 512 in
theorem corrected : ∀ i w t, w ≠ 0 → ortho i w → ¬ ortho i t →
    ∀ u v, ortho i u → ortho i v → ortho i (errorAt i w t u v) := by
  decide +kernel

theorem shift_add (i : Label) (w t : V) (x y : W × E) :
    let z := shift w t x + shift w t y + lift E (defect i (proj x) (proj y))
    shift w t z = x + y + lift E (errorAt i w t (proj x) (proj y)) := by
  dsimp only
  rw [shift, map_add, map_add, proj_lift, add_zero, proj_shift, proj_shift]
  simp only [shift, errorAt, map_add]
  abel

end
end B0017.Z4Cube
