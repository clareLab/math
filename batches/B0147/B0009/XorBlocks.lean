module

public import B0009.XorProjection
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open B0009.Statements

namespace B0009.XorBlocks
open Finset

def row (m i : Nat) : Finset Nat := (range m).image (Nat.pair i)
def bits (k : Nat) : Blocks := row (k+1)

theorem row_card (m i : Nat) : (row m i).card = m := by
  rw [row, card_image_of_injective, card_range]
  intro a b h
  exact (Nat.pair_eq_pair.mp h).2

theorem rows_apart {i j : Nat} (ne : i ≠ j) (m n : Nat) : Disjoint (row m i) (row n j) := by
  refine disjoint_left.mpr ?_
  intro b hi hj
  obtain ⟨x, _, rfl⟩ := mem_image.mp hi
  obtain ⟨y, _, h⟩ := mem_image.mp hj
  exact ne (Nat.pair_eq_pair.mp h.symm).1

theorem apart (k : Nat) (J : Finset Nat) : (J : Set Nat).PairwiseDisjoint (bits k) :=
  fun _ _ _ _ h => rows_apart h _ _

end B0009.XorBlocks
