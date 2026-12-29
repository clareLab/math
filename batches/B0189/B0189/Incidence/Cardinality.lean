module

public import B0189.Incidence.FiniteRows

@[expose] public section

namespace B0189.Incidence.MeasurementRow

open scoped Classical

structure Bounds (s : Finset MeasurementRow) (n m : ℕ) : Prop where
  rows : s.card ≤ n
  extra : excess s ≤ m

namespace Bounds

variable {s u : Finset MeasurementRow} {n m k l : ℕ}

theorem union (a : Bounds s n m) (b : Bounds u k l) : Bounds (s ∪ u) (n + k) (m + l) :=
  ⟨(Finset.card_union_le s u).trans (Nat.add_le_add a.rows b.rows),
    (excess_union_le s u).trans (Nat.add_le_add a.extra b.extra)⟩

theorem mono (a : Bounds s n m) (hn : n ≤ k) (hm : m ≤ l) : Bounds s k l :=
  ⟨a.rows.trans hn, a.extra.trans hm⟩

theorem image {I : Type} (t : Finset I) (r : I → MeasurementRow)
    (ht : t.card ≤ n) (hr : ∀ i ∈ t, (r i).n ≤ m + 1) :
    Bounds (t.image r) n (n * m) :=
  ⟨Finset.card_image_le.trans ht, (excess_image_le t r hr).trans (Nat.mul_le_mul_right _ ht)⟩

theorem biUnion {I : Type} (t : Finset I) (r : I → Finset MeasurementRow)
    (hr : ∀ i ∈ t, Bounds (r i) n m) : Bounds (t.biUnion r) (t.card * n) (t.card * m) := by
  induction t using Finset.induction_on with
  | empty =>
    constructor
    · simp
    · simp [excess]
  | @insert i t hi ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.succ_mul,
      Nat.add_comm _ n, Nat.add_comm _ m]
    exact (hr i (Finset.mem_insert_self _ _)).union (ih fun j hj =>
      hr j (Finset.mem_insert_of_mem hj))

theorem configuration {a b c d e f g : Finset MeasurementRow}
    (axes : Bounds a 1387 1260) (signs : Bounds b 441 441)
    (triples : Bounds c 468 (468 * 15)) (sums : Bounds d 437 (437 * 7))
    (pairs : Bounds e 1374 (1374 * 3)) (quadratic : Bounds f 55 0)
    (neighbors : Bounds g 300 (300 * 5)) :
    Bounds (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ g) 9630 17864 := by
  have h := (((((axes.union signs).union triples).union sums).union pairs).union quadratic).union
    neighbors
  exact h.mono (by decide) (by decide)

end Bounds

end B0189.Incidence.MeasurementRow
