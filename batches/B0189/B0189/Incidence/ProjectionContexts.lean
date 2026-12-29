module

public import B0189.Incidence.ConditionalRows
public import B0189.MagicSquare.Projections

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix MagicSquare SignMeasurements
open scoped ComplexOrder

structure Projection where
  val : Effect
  positive : val.PosSemidef
  square : val * val = val

namespace Projection

variable {p : Outcome → Effect} {L : Effect}

def component (h : IsContext p L) (hp : ∀ i, (p i).PosSemidef) (f : Outcome → Bool) :
    Projection where
  val := part p f
  positive := by
    refine posSemidef_sum _ fun i _ => ?_
    split
    · exact hp _
    · exact PosSemidef.zero
  square := by
    rw [h.part_mul_part]
    simp

theorem commute (h : IsContext p L) (f g : Outcome → Bool) :
    part p f * part p g = part p g * part p f := by
  rw [h.part_mul_part, h.part_mul_part]
  simp only [Bool.and_comm]

theorem support (h : IsContext p L) (f : Outcome → Bool) :
    part p f * L = L * part p f := by
  rw [h.part_mul_total, h.total_mul_part]

theorem context (h : IsContext p L) :
    Context (part p Prod.fst) (part p Prod.snd) (part p parity) 0 := by
  refine ⟨commute h _ _, commute h _ _, commute h _ _, ?_⟩
  change MagicSquare.sign p Prod.fst * MagicSquare.sign p Prod.snd *
    MagicSquare.sign p parity = _
  rw [← h.sign_product, h.sign_sq, mul_zero, sub_zero]

theorem negative_context (h : IsContext p L) :
    Context (part p Prod.fst) (part p Prod.snd) (part p (fun x => !(parity x))) L := by
  refine ⟨commute h _ _, commute h _ _, commute h _ _, ?_⟩
  change MagicSquare.sign p Prod.fst * MagicSquare.sign p Prod.snd *
    MagicSquare.sign p (fun x => !(parity x)) = _
  have he : (fun x => xor (parity x) (!(parity x))) = fun _ => true := by
    funext x
    cases parity x <;> rfl
  rw [← h.sign_product, h.sign_mul, he]
  simp [MagicSquare.sign, part, h.total]

variable {r c : Fin 3 → Outcome → Effect}

theorem square_of_contexts (h : IsSquare r c L) {P : Effect}
    (hp : P * part (r 0) Prod.fst = 0) (ha : part (r 0) Prod.fst * P = 0)
    (hs : P + part (r 0) Prod.fst = L) :
    Square P (part (r 0) Prod.fst) (part (r 0) Prod.snd) (part (r 0) parity)
      (part (r 1) Prod.fst) (part (r 1) Prod.snd) (part (r 1) parity)
      (part (r 2) Prod.fst) (part (r 2) Prod.snd) (part (r 2) parity) L := by
  have he (i j) : part (r i) (rowBit j) = part (c j) (columnBit i j) :=
    (h.row i).part_eq (h.col j) (h.conflict i j)
  refine ⟨hp, ha, hs, context (h.row _), context (h.row _), context (h.row _),
    ?_, ?_, ?_, support (h.row _) _, (support (h.row _) _).symm,
    (support (h.row _) _).symm, support (h.row _) _, support (h.row _) _,
    (h.row _).total_mul_part _⟩
  · have e := context (h.col 0)
    change Context (part (c 0) (columnBit 0 0)) (part (c 0) (columnBit 1 0))
      (part (c 0) (columnBit 2 0)) 0 at e
    rw [← he, ← he, ← he] at e
    exact e
  · have e := context (h.col 1)
    change Context (part (c 1) (columnBit 0 1)) (part (c 1) (columnBit 1 1))
      (part (c 1) (columnBit 2 1)) 0 at e
    rw [← he, ← he, ← he] at e
    exact e
  · have e := negative_context (h.col 2)
    change Context (part (c 2) (columnBit 0 2)) (part (c 2) (columnBit 1 2))
      (part (c 2) (columnBit 2 2)) L at e
    rw [← he, ← he, ← he] at e
    exact e

end Projection

end B0189.Incidence.MeasurementRow

end
