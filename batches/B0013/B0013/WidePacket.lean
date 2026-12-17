module

public import B0013.Raw
public import B0013.WideReduction

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

variable {h m n : Nat}

def colour : Wire h m n → Raw.Colour
  | .inl (.inl _) => (false, false)
  | .inl (.inr _) => (false, true)
  | .inr (.inl _) => (true, false)
  | .inr (.inr _) => (true, true)

def labels (h m n : Nat) := (entries (Wire h m n)).map colour

def packet (F : Payload h m n) : Raw.Packet := (labels h m n, matrix F)

theorem label_count (h m n : Nat) : (labels h m n).length = nvars h m n := by
  rw [labels, List.length_map, length_entries, nvars]

theorem lookup (w : Wire h m n) : (labels h m n)[tag w]? = some (colour w) := by
  have lt : tag w < (labels h m n).length := by rw [label_count]; exact (key w).isLt
  rw [List.getElem?_eq_getElem lt]
  simp [labels, entries, tag]

theorem region_mark {J : Type} [Numbered J] (f : J → Wire h m n) (c : Raw.Colour)
    (test : ∀ w, colour w = c ↔ ∃ j, f j = w) :
    Raw.mark (labels h m n) c = region f := by
  ext i
  by_cases small : i < nvars h m n
  · let w : Wire h m n := key.symm ⟨i, small⟩
    have eq : tag w = i := by simp [w, tag]
    rw [← eq, Raw.member, lookup, Option.some.injEq, region_mem, test]
  refine iff_of_false (fun mem => small ?_) (fun mem => small ?_)
  · rw [← label_count]
    exact mem_range.mp (mem_filter.mp mem).1
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact (key (f j)).isLt

theorem heads (h m n : Nat) : Raw.headPair (labels h m n) = initial h m n := by
  apply Prod.ext
  · apply region_mark
    rintro ((w|w)|(w|w)) <;> simp [colour, outside]
  · apply region_mark
    rintro ((w|w)|(w|w)) <;> simp [colour, ask]

theorem tails (h m n : Nat) : Raw.tailPair (labels h m n) = later h m n := by
  apply Prod.ext
  · apply region_mark
    rintro ((w|w)|(w|w)) <;> simp [colour, cell]
  · apply region_mark
    rintro ((w|w)|(w|w)) <;> simp [colour, answer]

theorem packet_budget (F : Payload h m n) : Raw.budget (packet F) = cost h m := by
  rw [Raw.budget, packet, heads, tails, ← charged, card_union_of_disjoint
    ((ordered h m n).2.1.mono_right subset_union_right)]
  rfl

theorem valid (pos : 0 < h) (F : Payload h m n) : Raw.legal (h+2) (packet F) = true := by
  obtain ⟨w, _, idx⟩ := within (emit_cost pos F)
  apply Raw.well_formed.mpr
  rw [packet]
  simp only [label_count]
  exact ⟨w, idx⟩

end B0013.Wide
