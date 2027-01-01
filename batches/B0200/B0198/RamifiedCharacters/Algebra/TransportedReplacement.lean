module

public import B0198.RamifiedCharacters.Algebra.LocalReplacement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] {L : AddSubgroup V}

theorem Defect.map_diagonal {x : Coefficients V} (hx : Defect L x)
    (f : V →+ V) (hf : ∀ v ∈ L, f v ∈ L) : Defect L (diagonalAction f x) := by
  obtain ⟨a, b, c, d, e, i, j⟩ := hx
  have dbl {v : V} (h : v + v = 0) : f v + f v = 0 := by rw [← map_add, h, map_zero]
  exact ⟨hf _ a, hf _ b, hf _ c, hf _ d, dbl e, dbl i, dbl j⟩

theorem pair_diagonal (q : Refinement V) (f : V →+ V)
    (hf : ∀ x y, q.B (f x) (f y) = q.B x y) (x y : Coefficients V) :
    pair q (diagonalAction f x) (diagonalAction f y) = pair q x y :=
  congrArg₂ (· + ·) (hf x.2.2.2 y.1) (hf x.2.2.1 y.2.1)

theorem transported_replacement : Statements.TransportedReplacement := by
  intro V G _ _ q L hL T hT hB i X c E α hx hd he g h
  let f := diagonalAction (T g)
  let y := translate (i g) (f (X h))
  let p := X g + y - X (g * h)
  have hh := (he h).map_diagonal (T g) (hT g)
  have ht := (hh.translate_mem (i g)).coefficients
  have hl := change_of_lifts q L hL (i g) (i h) (X g) (f (X h))
    p (E g) (f (E h)) (E (g * h)) (α g) (hd g h) (he g) hh (he _)
  have hm : X g + y - p = X (g * h) := sub_sub_cancel _ _
  have hn : p - E g - translate (i g) (f (E h)) + E (g * h) =
      X g - E g + translate (i g) (f (X h - E h)) - (X (g * h) - E (g * h)) := by
    rw [map_sub, translate_sub]
    unfold p y
    abel
  dsimp only [p, y, f] at hm hn hl
  rw [hm, hn, pair_diagonal q _ (hB g), map_sub, translate_sub] at hl
  dsimp only [transportedCochain, Pi.sub_apply]
  rw [map_sub, translate_sub, sub_right_comm (X g) (E g), top_sub_left q _ (E g),
    top_sub_right, top_sub_right, top_orthogonal q hL (hx g) ht,
    top_orthogonal q hL (he g).coefficients ht]
  linear_combination -hl

end B0198.RamifiedCharacters
