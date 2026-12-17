module

public import B0006.Replay
public import B0006.Chains

@[expose] public section

namespace B0006
open Finset Statements

namespace Shape

variable (p : Shape) {k s l i j : Nat} {U : Finset Nat}

theorem leg {bound : Nat} (hk : 0 < k) (room : roomFor k (bound+1) ≤ s) (hi : i < p.r)
    (hj : j < p.b)
    (cap : U.card ≤ bound) (keep : Stored p.graph k s U l) :
    Stored p.graph k s (insert (low i j) U) (l + (j+1)*cost k) := by
  induction j with
  | zero =>
    have step := place hk room keep (by omega) (p.mem_low hi hj)
      (p.edges _ (p.mem_low hi hj)).1
      (by change p.parents (low i 0) ⊆ U; simp [parents_low]) (Subset.refl _)
    rwa [zero_add, one_mul]
  | succ j ih =>
    have old := ih (by omega)
    have cap' := (card_insert_le (low i j) U).trans (show U.card + 1 ≤ bound+1 by omega)
    have step := place hk room old cap' (p.mem_low hi hj) (p.edges _ (p.mem_low hi hj)).1
      (by change p.parents (low i (j+1)) ⊆ _; simp [parents_low]) (subset_insert _ _)
    rw [Nat.succ_mul (j+1), ← Nat.add_assoc]
    exact step

def rowCost (p : Shape) (k : Nat) := p.r * ((p.b+1) * cost k)

theorem one_row (hk : 0 < k) (room : space k ≤ s) (hj : j < p.h)
    (old : Stored p.graph k s (p.prior j 0) l) :
    Stored p.graph k s {p.last j} (l + p.rowCost k) := by
  have upto (i : Nat) (hi : i ≤ p.r) :
      Stored p.graph k s (p.prior j i) (l + i*((p.b+1)*cost k)) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have cap : (p.prior j i).card ≤ 1 := by unfold prior; split_ifs <;> simp
      have lowDone := p.leg (bound := 1) hk room (i := i) hi
        (Nat.sub_lt p.depth (by decide : 0 < 1)) cap
        (ih (by omega))
      have sz : (insert (p.anchor i) (p.prior j i)).card ≤ 2 :=
        (card_insert_le ..).trans (by omega)
      have top := place hk room lowDone sz (p.mem_high hj hi)
        (p.edges _ (p.mem_high hj hi)).1 (by
          change p.parents (high j i) ⊆ _
          rw [parents_high]; exact Subset.refl _) (empty_subset _)
      have e : p.prior j (i+1) = {high j i} := by simp [prior]
      rw [e, Nat.succ_mul i, Nat.succ_mul p.b, ← Nat.add_assoc, ← Nat.add_assoc]
      rw [Nat.sub_add_cancel p.depth, Nat.succ_mul p.b] at top
      exact top
  have e : p.prior j p.r = {p.last j} := by
    simp [prior, show p.r ≠ 0 from Nat.ne_of_gt p.cols, last]
  rw [← e]
  exact upto p.r le_rfl

theorem upper_clausal (hk : 0 < k) (room : space k ≤ s) :
    ∃ d l, Refutes (problem p.graph k) k s (Clausal (lineWidth k)) d l ∧
      l ≤ p.h * p.rowCost k + cost k := by
  have rows (j : Nat) (hj : j ≤ p.h) :
      Stored p.graph k s (p.prior j 0) (j * p.rowCost k) := by
    induction j with
    | zero => simpa [prior] using start p.graph k s
    | succ j ih =>
      have last := p.one_row hk room (j := j) hj (ih (by omega))
      simpa [prior, Nat.succ_mul] using last
  have done := rows p.h le_rfl
  have e : p.prior p.h 0 = {p.graph.target} := by
    simp [prior, show p.h ≠ 0 from Nat.ne_of_gt p.rows, graph]
  rw [e] at done
  exact finish_clausal hk room done

theorem parent_width (A : Clause) (h : A ∈ formula p.graph) : A.card ≤ 3 := by
  rcases mem_insert.mp h with rfl | old
  · simp
  obtain ⟨v, hv, rfl⟩ := mem_image.mp old
  exact (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans (p.edges v hv).1))

theorem input_size (k : Nat) :
    (problem p.graph k).card ≤ (p.vertices.card + 1)*axiomCost k ∧
    ∀ A ∈ problem p.graph k, ProperClause A ∧ A.card ≤ 3*(k+1) := by
  have sizes (A : Clause) (ha : A ∈ formula p.graph) :=
    expansion_size (read := xorRead (bits k)) (B := bits k) (r := k+1)
      (p.parent_width A ha) (fun _ _ => (row_card ..).le)
  constructor
  · have step : (formula p.graph).card ≤ p.vertices.card + 1 :=
      (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
    exact (card_biUnion_le_card_mul (formula p.graph) _ (axiomCost k)
      (fun A ha => (sizes A ha).1)).trans (Nat.mul_le_mul_right _ step)
  · intro U hu
    obtain ⟨A, ha, hU⟩ := mem_biUnion.mp hu
    exact (sizes A ha).2 U hU

end Shape

end B0006
