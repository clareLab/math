module

public import B0009.ConditionalRow

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Batch
open Finset Resolution XorPebbling

def rows (p : Shape) (j w i : Nat) := (range w).biUnion fun a => line p (j+a) i
def bandSpace (w : Nat) := 2*w+2
def bandLength (p : Shape) (w : Nat) := p.r * (p.b+w) + w

variable {p : Shape} {k m l j i w q : Nat}

theorem rows_succ (p : Shape) (j w i : Nat) :
    rows p j (w+1) i = line p (j+w) i ∪ rows p j w i := by
  ext X
  simp [rows, range_add_one]

theorem rows_card (p : Shape) (j w i : Nat) : (rows p j w i).card ≤ w := by
  simpa only [rows, card_range, Nat.mul_one] using card_biUnion_le_card_mul (range w)
    (fun a => line p (j+a) i) 1 (fun _ _ => line_card ..)

theorem rows_at {a : Nat} (ha : a < w) : line p (j+a) i ⊆ rows p j w i :=
  fun _ hx => mem_biUnion.mpr ⟨a, mem_range.mpr ha, hx⟩

theorem column (fits : bandSpace w ≤ m) (hj : j+w ≤ p.h) (hi : i < p.r)
    (h : Run p k m (rows p j w i ∪ incoming p j) l) :
    Run p k m (rows p j w (i+1) ∪ incoming p j) (l + (p.b+w)) := by
  let D := rows p j w i ∪ incoming p j
  let F := insert (fact (p.anchor i)) D
  have cap : D.card ≤ w+1 :=
    (card_union_le ..).trans (Nat.add_le_add (rows_card ..) (incoming_card ..))
  unfold bandSpace at fits
  have tip : Run p k m F (l+p.b) := h.anchor (by change D.card + 1 ≤ m; omega) hi
  have top : F.card ≤ w+2 := (card_insert_le ..).trans (by omega)
  have process (a : Nat) (ha : a ≤ w) :
      Run p k m (rows p j a (i+1) ∪ F) (l+p.b+a) := by
    induction a with
    | zero => simpa [rows] using tip
    | succ a ih =>
      have enough := (card_union_le ..).trans (Nat.add_le_add (rows_card p j a (i+1)) top)
      have old : line p (j+a) i ⊆ rows p j a (i+1) ∪ F :=
        ((rows_at ha).trans subset_union_left).trans ((subset_insert ..).trans subset_union_right)
      have step := (ih (by omega)).advance (enough.trans (by omega)) hi (by omega)
        (mem_union_right _ (mem_insert_self ..)) old
      rw [rows_succ, union_assoc]
      exact step
  rw [← Nat.add_assoc]
  exact (process w le_rfl).erase (union_subset subset_union_left
    (subset_union_right.trans ((subset_insert ..).trans subset_union_right)))

theorem link_rows (fits : bandSpace w ≤ m)
    (h : Run p k m (rows p j w p.r ∪ incoming p j) l) :
    Run p k m (incoming p (j+w)) (l+w) := by
  have process (a : Nat) (ha : a ≤ w) :
      Run p k m (rows p j w p.r ∪ incoming p (j+a)) (l+a) := by
    induction a with
    | zero => exact h
    | succ a ih =>
      have enough := (card_union_le ..).trans
        (Nat.add_le_add (rows_card p j w p.r) (incoming_card p (j+a)))
      have step := (ih (by omega)).link (enough.trans (by unfold bandSpace at fits; omega))
        subset_union_right ((rows_at ha).trans subset_union_left)
      exact step.erase (union_subset (subset_union_left.trans subset_union_right) subset_union_left)
  exact (process w le_rfl).erase subset_union_right

theorem derive_band (fits : bandSpace w ≤ m) (hj : j+w ≤ p.h)
    (h : Run p k m (incoming p j) l) :
    Run p k m (incoming p (j+w)) (l + bandLength p w) := by
  have process (i : Nat) (hi : i ≤ p.r) :
      Run p k m (rows p j w i ∪ incoming p j) (l + i*(p.b+w)) := by
    induction i with
    | zero => simpa [rows, line] using h
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact column fits hj hi (ih (by omega))
  rw [bandLength, ← Nat.add_assoc]
  exact link_rows fits (process p.r le_rfl)

theorem derive_bands (p : Shape) (k w q : Nat) (cover : p.h ≤ q*w) :
    Run p k (bandSpace w) (incoming p p.h) (q * bandLength p w) := by
  have upto (a n : Nat) (hn : n ≤ p.h) (ha : n ≤ a*w) :
      Run p k (bandSpace w) (incoming p n) (a * bandLength p w) := by
    induction a generalizing n with
    | zero =>
      have : n = 0 := by omega
      subst n
      simpa [incoming, Shape.prior, facts] using (Run.empty (p := p) (k := k) (m := bandSpace w))
    | succ a ih =>
      rw [Nat.succ_mul] at ha ⊢
      let d := min n w
      have prior := ih (n-d) (by omega) (by omega)
      have add : n-d+d = n := by omega
      have step := derive_band (w := d) (by unfold bandSpace; omega) (by omega) prior
      rw [add] at step
      apply step.mono
      have le : d ≤ w := min_le_right _ _
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.add_le_add_left le _)) le) _
  exact upto q p.h le_rfl cover

theorem refute (p : Shape) (k w q : Nat) (cover : p.h ≤ q*w) :
    ∃ d l, Refutes (problem p.graph k) 1 (capacity k (bandSpace w)) Syntax d l ∧
      l ≤ (q * bandLength p w + 1) * stepLength k := by
  have h := derive_bands p k w q cover
  exact h.finish ((incoming_card ..).trans (by unfold bandSpace; omega))
    (by simp [incoming, Shape.prior, Nat.ne_of_gt p.rows, facts, Shape.graph])

end B0009.Pebbling.Repeated.Batch
