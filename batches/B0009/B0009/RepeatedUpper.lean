module

public import B0009.PebbleUpper

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Shape

open Finset Resolution XorPebbling

variable (p : Shape) {k : Nat} {U : Finset Nat}

theorem parent_width (A : Clause) (h : A ∈ formula p.graph) : A.card ≤ 3 := by
  rcases mem_insert.mp h with rfl | old
  · simp
  obtain ⟨v, hv, rfl⟩ := mem_image.mp old
  exact (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans (p.edges v hv).1))

theorem input_size (k : Nat) :
    (problem p.graph k).card ≤ (p.vertices.card + 1)*expansionSize k ∧
    ∀ A ∈ problem p.graph k, ProperClause A ∧ A.card ≤ 3*(k+1) := by
  have sizes (A : Clause) (ha : A ∈ formula p.graph) :=
    expansion_size (read := xorSubst (bits k)) (B := bits k) (r := k+1)
      (p.parent_width A ha) (fun _ _ => (XorBlocks.row_card ..).le)
  constructor
  · have step : (formula p.graph).card ≤ p.vertices.card + 1 :=
      (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
    exact (card_biUnion_le_card_mul (formula p.graph) _ (expansionSize k)
      (fun A ha => (sizes A ha).1)).trans (Nat.mul_le_mul_right _ step)
  · intro U hu
    obtain ⟨A, ha, hU⟩ := mem_biUnion.mp hu
    exact (sizes A ha).2 U hU

end B0009.Pebbling.Repeated.Shape
